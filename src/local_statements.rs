use super::*;

impl Book<'_> {
    pub(super) fn line(&mut self, line: &str, program: &[u8]) -> Result<(), Refusal> {
        if !self.next.is_finished() {
            return no(Code::Unfinished, "claims have to be settled first, or free tokens ended");
        }
        if line.contains('\n') {
            return no(Code::Rule, "one statement is one line");
        }
        if line.len() > LINE_BYTES {
            return no(Code::NotCovered, format!("a line of more than {LINE_BYTES} bytes"));
        }
        let (statement, signature) = split_signature(line);
        self.signed(statement, signature)?;
        let at = self.next.length;
        if at == 0 {
            self.next.first = Sha256::digest(line).into();
        }
        self.next.text.update(line);
        self.next.text.update("\n");
        self.next.length += line.len() as u64 + 1;
        if is_key(statement) { Ok(()) } else { self.statement(at, statement, program) }
    }

    /// As `lines` does it: the first statement decides whether there are keys, and each signature is about all above it.
    fn signed(&mut self, statement: &str, signature: Option<&str>) -> Result<(), Refusal> {
        let unsigned = |signature: Option<&str>| match signature {
            None => Ok(()),
            Some(_) => no(Code::Signature, "this line has a signature, but needs none"),
        };
        if statement.trim_start().is_empty() || statement.trim_start().starts_with('#') {
            return unsigned(signature);
        }
        let new = is_key(statement).then(|| new_key(statement)).transpose()?;
        let (name, key) = match (&self.next.keys, &new) {
            (Keys::Open, Some((name, key))) => {
                let first = (name.clone(), *key);
                self.next.keys = Keys::Admin(name.clone());
                first
            }
            (Keys::Open, None) => {
                self.next.keys = Keys::Nobody;
                return unsigned(signature);
            }
            (Keys::Nobody, None) => return unsigned(signature),
            (Keys::Nobody, Some(_)) => return no(Code::Signature, "a key has to be the first statement"),
            (Keys::Admin(admin), _) => {
                let name = match if new.is_some() { Signer::Admin } else { events::signer(&EVENTS, statement) } {
                    Signer::Nobody => return unsigned(signature),
                    Signer::Admin => admin.clone(),
                    Signer::Name(name) => name.into(),
                };
                match self.person(&name)?.key {
                    Some(key) => (name, key),
                    None => return no(Code::Signature, format!("{name} has no key here")),
                }
            }
        };
        let Some(signature) = signature else { return no(Code::Signature, format!("{name} has to sign this")) };
        if !is_signed(&key, &self.next.text, statement, signature) {
            return no(Code::Signature, format!("{name} didn't sign this here"));
        }
        if let Some((name, key)) = new {
            let person = self.person(&name)?;
            self.put_person(&name, Person { key: Some(key), ..person })?;
        }
        Ok(())
    }

    fn statement(&mut self, at: u64, line: &str, program: &[u8]) -> Result<(), Refusal> {
        let rule = |why: String| Refusal { code: Code::Rule, why };
        let day = self.next.day;
        let mut fields = [""; 8];
        let words = events::words_in(&EVENTS, line, &mut fields).map_err(rule)?;
        let number = |digits: &str| amount(digits).map_err(rule);
        let more_than_fee = |digits: &str| {
            let n = number(digits)?;
            if n > fee(n) { Ok(n) } else { no(Code::Rule, format!("all of {n} would go to the fee")) }
        };
        let new = |payer: &str, by: &str, amount: u64| {
            let (payer, by) = (payer.into(), by.into());
            Claim { payer, by, amount, offered: day, since: day, ..Claim::default() }
        };
        match words[..] {
            [] => {}
            ["grant", who, n] => {
                let part = Purse { free: number(n)?, earned: 0 };
                add(&mut self.next.issued, part)?;
                self.give(who, part)?;
            }
            ["deposit", who, n, ref name @ ..] => {
                let part = Purse { free: 0, earned: number(n)? };
                self.once(name, new("", who, part.earned))?;
                add(&mut self.next.issued, part)?;
                self.give(who, part)?;
            }
            ["pay", from, to, n, ref name @ ..] => {
                let n = more_than_fee(n)?;
                if from == to {
                    return no(Code::Rule, format!("{from} can't pay themself"));
                }
                self.once(name, new(from, to, n))?;
                let paid = self.take(from, n)?;
                self.hand_over(to, paid)?;
            }
            ["withdraw", who, n, ref name @ ..] => {
                let part = Purse { free: 0, earned: number(n)? };
                self.once(name, new(who, "", part.earned))?;
                let mut person = self.person(who)?;
                if part.earned > person.purse.earned {
                    return no(Code::Rule, format!("{who} can withdraw only {}", person.purse.earned));
                }
                person.purse.earned -= part.earned;
                self.put_person(who, person)?;
                add(&mut self.next.withdrawn, part)?;
            }
            ["offer", id, payer, n, ref rest @ ..] => {
                let (proof, by) = match rest.split_last() {
                    Some((last, by)) if is_proof(last) => (*last, by),
                    _ => ("", rest),
                };
                if by.len() > 1 {
                    return no(Code::Rule, format!("{} isn't a hash", by[1]));
                }
                let by = by.first().copied().unwrap_or_default();
                if by == payer {
                    return no(Code::Rule, format!("{payer} can't work for themself"));
                }
                let n = more_than_fee(n)?;
                self.can_prove(proof)?;
                if self.find(id)?.is_some() {
                    return no(Code::Rule, format!("there is a claim {id} already"));
                }
                let reward = self.take(payer, n)?;
                let claim = Claim { reward, proof: proof.into(), ..new(payer, by, n) };
                self.put_order(id, Order::of(claim))?;
            }
            ["cancel", id, who] => self.cancel(id, who)?,
            ["claim", id, who, ref content @ ..] => {
                let mut order = self.order_in(id, Phase::Offered)?;
                let claim = &mut order.claim;
                if who == claim.payer || !claim.by.is_empty() && claim.by != who || !claim.proof.is_empty() {
                    return no(Code::Rule, format!("{id} isn't for {who} to claim"));
                }
                for content in content {
                    check::bytes(content).map_err(rule)?;
                    claim.content = Some(at);
                }
                claim.bond = self.take(who, bond(claim.amount))?;
                (claim.by, claim.phase, claim.since) = (who.into(), Phase::Open, day);
                self.put_order(id, order)?;
            }
            [event @ ("prove" | "reuse"), id, who, content] => {
                let mut order = self.order_in(id, Phase::Offered)?;
                let claim = &mut order.claim;
                if claim.proof.is_empty() || who == claim.payer || !claim.by.is_empty() && claim.by != who {
                    return no(Code::Rule, format!("{id} isn't for {who} to prove"));
                }
                claim.content = if event == "reuse" {
                    let source = self.order_in(content, Phase::Paid)?.claim;
                    if source.by != who || source.proof != claim.proof || source.content.is_none() {
                        return no(Code::Rule, format!("{content} needs a paid proof by {who} as {id} wants it"));
                    }
                    source.content
                } else {
                    let content = check::bytes(content).map_err(rule)?;
                    if !is_right(&claim.proof, &content, program)? {
                        return no(Code::Rule, format!("this isn't what {id} wants"));
                    }
                    Some(at)
                };
                (claim.by, claim.since) = (who.into(), day);
                self.pay(id, order)?;
            }
            ["check", program] => {
                let bytes = check::bytes(program).map_err(rule)?;
                check::valid(&bytes).map_err(rule)?;
                *self.see(Key::Check(check::hash(&bytes).into()))? = Some(Value::Check);
            }
            ["judge", who] => {
                let person = self.person(who)?;
                self.put_person(who, Person { judges: true, ..person })?;
            }
            [event @ ("dispute" | "clear" | "refute"), id, who] => self.dispute(event, id, who)?,
            ["accept", id, who] => {
                let mut order = self.order(id)?;
                let claim = &mut order.claim;
                let is_objected = claim.phase == Phase::Disputed && claim.disputed_by != who && !claim.is_doubted;
                if who != claim.payer || claim.phase != Phase::Open && !is_objected {
                    return no(Code::Rule, format!("{who} can't accept {id}"));
                }
                self.give(&claim.disputed_by, std::mem::take(&mut claim.stake))?;
                (claim.amount, claim.since) = (claim.reward.sum(), day);
                self.pay(id, order)?;
            }
            ["join", id, who, fund, target, closes, due, earned] => {
                let [target, closes, due] = [number(target)?, number(closes)?, number(due)?];
                self.join(id, who, fund, [target, closes, due], earned)?;
            }
            ["reserve", fund, who, request] => self.reserve(fund, who, request)?,
            ["day"] => self.next.day += 1,
            ["season"] => {
                self.next.seasons += 1;
                self.next.is_season = true;
                let free = std::mem::take(&mut self.next.fees.free);
                add(&mut self.next.expired, Purse { free, earned: 0 })?;
            }
            // For what the language learns later.
            [event, ..] => return no(Code::NotCovered, format!("{event} isn't covered")),
        }
        Ok(())
    }
}

impl Book<'_> {
    /// With a name it happens only once.
    fn once(&mut self, name: &[&str], claim: Claim) -> Result<(), Refusal> {
        let Some(name) = name.first() else { return Ok(()) };
        if self.find(name)?.is_some() {
            return no(Code::Rule, format!("{name} is done already, or something else"));
        }
        self.put_order(name, Order::of(Claim { phase: Phase::Given, ..claim }))
    }

    fn can_prove(&mut self, proof: &str) -> Result<(), Refusal> {
        let is_hex = |c: u8| c.is_ascii_digit() || (b'a'..=b'f').contains(&c);
        let Some((kind, hash)) = proof.split_once('-') else { return Ok(()) };
        if hash.len() != 64 || !hash.bytes().all(is_hex) {
            return no(Code::Rule, format!("{proof} has no hash: 64 of 0-9 and a-f"));
        }
        if kind == "check" && self.see(Key::Check(hash.into()))?.is_none() {
            return no(Code::Rule, format!("the program of {proof} isn't here"));
        }
        Ok(())
    }
}

fn is_right(proof: &str, content: &[u8], program: &[u8]) -> Result<bool, Refusal> {
    let Some(hash) = proof.strip_prefix("check-") else {
        return Ok(proof.strip_prefix("sha256-") == Some(check::hash(content).as_str()));
    };
    if check::hash(program) != hash {
        return no(Code::Missing, format!("the witness brings no program of {proof}"));
    }
    check::accepts(program, content).map_err(|why| Refusal { code: Code::Rule, why })
}

pub(super) fn is_key(statement: &str) -> bool {
    statement.split_whitespace().next() == Some("key")
}

pub(super) fn new_key(statement: &str) -> Result<(Name, Hash), Refusal> {
    let (name, key) = key_of(statement).map_err(|why| Refusal { code: Code::Signature, why })?;
    Ok((name.into(), key))
}
