use super::*;

impl Ledger {
    pub(super) fn change(&self, line: &str, buffer: &mut Name) -> Result<Change, String> {
        let mut fields = [""; 8];
        let words = events::words_in(&EVENTS, line, &mut fields)?;
        let mut existing = |id: &str, wanted: Phase| {
            let claim = self.find_into(id, buffer).ok_or_else(|| format!("there is no claim {id}"))?;
            if matches!(words.first(), Some(&"prove" | &"reuse")) && claim.proof.is_empty() {
                return Err(format!("{id} has no hash, so people have to judge it: claim it"));
            }
            let leaves = claim.phase == Phase::Funding && words.first() == Some(&"cancel");
            if claim.phase == wanted || leaves {
                Ok(claim)
            } else {
                Err(format!("{id} is {:?}, not {wanted:?}", claim.phase))
            }
        };
        let person = |who: &str| Place::Person(who.into());
        let debit = |who: &str, amount: u64| {
            let mut purse = self.people.get(who).unwrap_or_default();
            let has = purse.sum();
            let paid = purse.take(amount).ok_or_else(|| format!("{who} has only {has}"))?;
            Ok::<_, String>((paid, purse))
        };
        let spend = |who: &str, amount| debit(who, amount).map(|(paid, _)| paid);
        let new = |payer: &str, by: &str, amount: u64| {
            let (payer, by, offered, since) = (payer.into(), by.into(), self.day, self.day);
            Claim { payer, by, amount, offered, since, ..Claim::default() }
        };
        let given = |name: &[&str], payer: &str, by: &str, amount: u64| {
            let Some(name) = name.first() else { return Ok(None) };
            let same = |c: &Claim| c.phase == Phase::Given && (&*c.payer, &*c.by, c.amount) == (payer, by, amount);
            match self.find(name) {
                Some(claim) if same(&claim) => Err(format!("{name} is done already, on day {}", claim.since)),
                Some(_) => Err(format!("{name} is something else: nothing was done, so take another name")),
                None => Ok(Some((Name::from(*name), Claim { phase: Phase::Given, ..new(payer, by, amount) }))),
            }
        };
        let mut change = Change::default();
        match words[..] {
            [] => {}
            ["grant", who, n] => {
                change.issued = Some((person(who), Purse { free: amount(n)?, earned: 0 }));
            }
            ["deposit", who, n, ref name @ ..] => {
                let earned = amount(n)?;
                change.claim = given(name, "", who, earned)?;
                change.issued = Some((person(who), Purse { free: 0, earned }));
            }
            ["pay", from, to, n, ref name @ ..] => {
                change.claim = given(name, from, to, amount(n)?)?;
                if from == to {
                    return Err(format!("{from} can't pay themself"));
                }
                let paid = spend(from, more_than_fee(n)?)?;
                change.moves = hand_over(person(from), to, paid).into();
            }
            ["withdraw", who, n, ref name @ ..] => {
                let earned = amount(n)?;
                change.claim = given(name, who, "", earned)?;
                let (has, part) = (self.purse(&person(who)), Purse { free: 0, earned });
                if part.earned > has.earned {
                    return Err(format!("{who} can withdraw only {}; {} are free tokens", has.earned, has.free));
                }
                change.moves = vec![(person(who), Place::Withdrawn, part)];
            }
            ["offer", id, payer, n, ref rest @ ..] if rest.len() < 3 => {
                let (proof, by) = match rest.split_last() {
                    Some((last, by)) if is_proof(last) => (self.proof(last)?, by),
                    _ => ("", rest),
                };
                if by.len() > 1 {
                    return Err(format!("{} isn't a hash: sha256- and 64 of 0-9 and a-f", by[1]));
                }
                let by = by.first().map_or("", |by| *by);
                if by == payer {
                    return Err(format!("{payer} can't work for themself"));
                }
                if self.has(id) {
                    return Err(format!("there is a claim {id} already"));
                }
                let (reward, remaining) = debit(payer, more_than_fee(n)?)?;
                change.remaining = Some((payer.into(), remaining));
                let mut claim = Claim { reward, ..new(payer, by, reward.sum()) };
                if !proof.is_empty() {
                    buffer.clear();
                    buffer.push_str(proof);
                    claim.proof = std::mem::take(buffer);
                }
                change.claim = Some((id.into(), claim));
            }
            ["cancel", id, who] => {
                let mut claim = existing(id, Phase::Offered)?;
                let may_refuse = claim.proof.is_empty()
                    && (spend(&claim.by, bond(claim.amount)).is_err() || self.undecided(&claim.payer) > 0);
                if who != claim.payer && !(who == claim.by && may_refuse) {
                    let payer = claim.payer;
                    return Err(format!("only {payer} can cancel {id}, or whom it is for if they lack the bond"));
                }
                let is_offered = claim.phase == Phase::Offered;
                if let Some(fund) = self.fund_of(id).filter(|_| is_offered) {
                    return Err(format!("order_reserved: {} reserved {id} with {fund}", claim.by));
                }
                let is_late = is_offered && !claim.by.is_empty() && !may_refuse && self.day > claim.since;
                (claim.phase, claim.since) = (if is_late { Phase::Ignored } else { Phase::Cancelled }, self.day);
                change.moves = vec![(Place::Reward(id.into()), person(&claim.payer), claim.reward)];
                change.claim = Some((id.into(), claim));
            }
            ["claim", id, who, ref content @ ..] if content.len() < 2 => {
                let mut claim = existing(id, Phase::Offered)?;
                if who == claim.payer {
                    return Err(format!("{who} can't claim their own offer"));
                }
                if !claim.by.is_empty() && claim.by != who {
                    return Err(format!("{id} is offered to {} only", claim.by));
                }
                if !claim.proof.is_empty() {
                    return Err(format!("{id} needs no claim: prove it"));
                }
                let bond = bond(claim.amount);
                let (bond, remaining) = debit(who, bond).map_err(|e| format!("{e}, and the bond is {bond}"))?;
                change.remaining = Some((who.into(), remaining));
                claim.bond = bond;
                (claim.by, claim.phase, claim.since) = (who.into(), Phase::Open, self.day);
                change.brings = content.first().map(|content| check::bytes(content)).transpose()?.is_some();
                change.claim = Some((id.into(), claim));
            }
            [event @ ("prove" | "reuse"), id, who, content] => {
                let mut claim = existing(id, Phase::Offered)?;
                if who == claim.payer || !claim.by.is_empty() && claim.by != who {
                    return Err(format!("{id} isn't for {who} to prove"));
                }
                if event == "reuse" {
                    let mut recent = self.recent_sources.lock().unwrap();
                    let cached = recent.iter().find(|s| s.id == content && s.maker == who && s.proof == claim.proof);
                    claim.content = Some(if let Some(source) = cached {
                        source.at
                    } else {
                        let source = existing(content, Phase::Paid)?;
                        let Some(at) = source.content.filter(|_| source.by == who && source.proof == claim.proof)
                        else {
                            return Err(format!("{content} needs a paid proof by {who} with the same check as {id}"));
                        };
                        if recent.len() == 4 {
                            recent.remove(0);
                        }
                        recent.push(Origin { id: content.into(), maker: source.by, proof: source.proof, at });
                        at
                    });
                } else {
                    if !self.is_right(&claim.proof, &check::bytes(content)?)? {
                        let wanted = self.rules(&claim.proof).unwrap_or(claim.proof.to_string());
                        return Err(format!("this isn't what {id} wants, which is {wanted}"));
                    }
                    change.brings = true;
                }
                change.proof_target = Some(claim.by);
                (claim.by, claim.phase, claim.since) = (who.into(), Phase::Paid, self.day);
                change.claim = Some((id.into(), claim));
            }
            ["check", program] => {
                let bytes = check::bytes(program)?;
                check::valid(&bytes)?;
                change.check = Some((check::hash(&bytes), program.into()));
            }
            ["judge", who] => change.judge = Some(who.into()),
            [event @ ("dispute" | "clear" | "refute"), id, who] => {
                let wanted = if event == "dispute" { Phase::Open } else { Phase::Disputed };
                let mut claim = existing(id, wanted)?;
                if who == claim.by || event != "dispute" && claim.people().iter().any(|name| **name == *who) {
                    return Err(format!("{who} has a part in {id}, and can't {event} it"));
                }
                let has_lapsed = !claim.disputed_by.is_empty() && claim.judged_by.is_empty();
                if event == "dispute" && has_lapsed && who != claim.payer {
                    return Err(format!(
                        "no judge answered {} about {id}, and now only {} can dispute it",
                        claim.disputed_by, claim.payer
                    ));
                }
                if event != "dispute" && !self.judges.contains(who) {
                    return Err(format!("{who} isn't a judge"));
                }
                let has_others =
                    self.judges.iter().any(|judge| judge != who && claim.people().iter().all(|part| *part != judge));
                if event != "dispute" && claim.judged_by == who && has_others {
                    return Err(format!("{who} has judged {id}, and now it needs another judge"));
                }
                match event {
                    "dispute" => {
                        (claim.phase, claim.since, claim.disputed_by) = (Phase::Disputed, self.day, who.into());
                        change.moves = vec![(person(who), Place::Stake(id.into()), spend(who, claim.amount)?)];
                    }
                    "clear" => {
                        (claim.phase, claim.since) = (Phase::Open, self.day);
                        (claim.judged_by, claim.is_doubted) = (who.into(), false);
                        change.moves = hand_over(Place::Stake(id.into()), &claim.by, claim.stake).into();
                        pay_judge(&mut change.moves, who, claim.amount);
                    }
                    _ if has_others && !claim.is_doubted => {
                        (claim.judged_by, claim.is_doubted, claim.since) = (who.into(), true, self.day);
                    }
                    _ => {
                        (claim.phase, claim.since) = (Phase::Refuted, self.day);
                        change.moves =
                            refute(id, &claim, &[who, &claim.judged_by][..1 + usize::from(claim.is_doubted)]);
                    }
                }
                change.claim = Some((id.into(), claim));
            }
            ["accept", id, who] => {
                let claim = self.find(id).ok_or(format!("there is no claim {id}"))?;
                let is_objected = claim.phase == Phase::Disputed && claim.disputed_by != who && !claim.is_doubted;
                if who != claim.payer || claim.phase != Phase::Open && !is_objected {
                    return Err(format!(
                        "{who} can't accept {id}: only who pays for it can, unless they or a judge object"
                    ));
                }
                let back = (Place::Stake(id.into()), Place::Person(claim.disputed_by.clone()), claim.stake);
                change = Self::end(id, Claim { phase: Phase::Open, ..claim }.ending(self.day));
                change.moves.extend(is_objected.then_some(back));
            }
            ["join", id, who, fund, target, closes, due, earned] => {
                change.fund = Some(self.join(id, who, fund, [target, closes, due, earned])?.into());
            }
            ["reserve", fund, who, request] => change.fund = Some(self.reserve(fund, who, request)?.into()),
            ["day"] => change.day = true,
            ["season"] => {
                if self.issued.free == self.expired.free {
                    return Ok(change);
                }
                let free = self.places().filter(|(place, purse)| *place != Place::Expired && purse.free > 0);
                let ended = free.map(|(place, p)| (place, Place::Expired, Purse { free: p.free, earned: 0 }));
                change.moves = ended.collect();
                change.expires_rewards = change.moves.iter().any(|(from, ..)| matches!(from, Place::Reward(_)));
            }
            _ => return Err(format!("{line}: this means nothing yet")),
        }
        Ok(change)
    }
}

pub const EVENTS: [Event; 19] = [
    Event("grant WHO N", By::Admin, "free tokens, which end with the season"),
    Event("deposit WHO N [NAME]", By::Admin, "tokens from outside"),
    Event(
        "pay WHO WHO N [NAME]",
        By::Word(1),
        "the payer's free tokens go first, and stay free; with a NAME it happens only once, also if you send it again",
    ),
    Event("withdraw WHO N [NAME]", By::Word(1), "only tokens that aren't free can leave"),
    Event(
        "offer NAME WHO N [WHO] [sha256-HASH|check-HASH]",
        By::Word(2),
        "sets a reward aside for some work, which only the second one can claim; or for content that has this hash or \
         that the program with this hash accepts: no bond, no days to wait, and nobody judges",
    ),
    Event(
        "cancel NAME WHO",
        By::Word(2),
        "takes back an offer that nobody has claimed; whom it is for can do so too if they lack the bond, or WHO left disputes undecided",
    ),
    Event(
        "claim NAME WHO [HEX]",
        By::Word(2),
        "says that the work is done, and sets a bond aside; HEX is a text with it, for all to read; on `due_on_day` it is paid, unless somebody disputes it",
    ),
    Event(
        "check HEX",
        By::Nobody,
        "a program that can tell whether content is right: rules in words, or a WebAssembly module",
    ),
    Event("prove NAME WHO HEX", By::Word(2), "gives the content of an offer, for all to read, and is paid at once"),
    Event(
        "reuse NAME WHO NAME",
        By::Word(2),
        "delivers the same maker’s paid content from the last NAME under an identical proof",
    ),
    Event(
        "join NAME WHO NAME N N N N",
        By::Word(2),
        "lets an offer with a hash wait in a fund, the second NAME, for others with the same hash and maker: the fund's target, \
         the day it closes, the day the work is due, and the tokens in this offer that aren't free; until somebody reserves the \
         fund, `cancel` takes the offer back, and if nobody does, it ends when the fund closes",
    ),
    Event(
        "reserve NAME WHO NAME",
        By::Word(2),
        "if what isn't free in a fund, less the fee on each offer, reaches its target, only WHO can prove its offers, until the \
         work is due; what isn't proved then goes back; the last NAME is of this request, which happens only once",
    ),
    Event("judge WHO", By::Admin, "they may decide disputes from now on"),
    Event(
        "dispute NAME WHO",
        By::Word(2),
        "stops the payment of a claim, and sets as much as the reward aside; `next` then asks both sides why",
    ),
    Event(
        "accept NAME WHO",
        By::Word(2),
        "who pays finds it right: it is paid at once, also if somebody else disputes it, who gets the stake back",
    ),
    Event(
        "clear NAME WHO",
        By::Word(2),
        "a judge finds it right: it gets the stake, its window starts again, and the judge gets as much as the fee on the reward",
    ),
    Event(
        "refute NAME WHO",
        By::Word(2),
        "a judge finds it wrong: if another judge agrees, or none says anything for days, the bond is lost, the payer gets the reward back and as much of the bond, and those judges get as much as for the other answer",
    ),
    Event(
        "day",
        By::Admin,
        "a day has passed: claims whose window is over are paid, and of a payer's disputes that no judge has decided in time, \
         everybody gets back what they set aside; those of others are as if they had not been",
    ),
    Event(
        "season",
        By::Admin,
        "all free tokens end, wherever they are, and so do offers that had some of them set aside",
    ),
];

fn hand_over(from: Place, to: &str, part: Purse) -> [(Place, Place, Purse); 2] {
    let (fee, part) = part.split_fee();
    [(from.clone(), Place::Fees, fee), (from, Place::Person(to.into()), part)]
}

fn pay_judge(moves: &mut Vec<(Place, Place, Purse)>, who: &str, reward: u64) {
    let Some((from, _, rest)) = moves.iter_mut().find(|(_, to, _)| *to == Place::Fees) else { return };
    let part = rest.take(fee(reward).min(rest.sum())).unwrap_or_default();
    let paid = (from.clone(), Place::Person(who.into()), part);
    moves.push(paid);
}

pub(super) fn refute(id: &str, claim: &Claim, judges: &[&str]) -> Vec<(Place, Place, Purse)> {
    let [(reward_at, reward), (bond_at, mut bond), (stake_at, stake)] = claim.places(id);
    let part = bond.take(claim.amount.min(bond.sum())).unwrap_or_default();
    let mut moves = Vec::with_capacity(5 + judges.len());
    moves.push((bond_at.clone(), Place::Fees, bond));
    moves.push((reward_at, Place::Person(claim.payer.clone()), reward));
    moves.extend(hand_over(bond_at, &claim.payer, part));
    moves.push((stake_at, Place::Person(claim.disputed_by.clone()), stake));
    judges.iter().for_each(|judge| pay_judge(&mut moves, judge, claim.amount));
    moves
}

fn more_than_fee(digits: &str) -> Result<u64, String> {
    amount(digits).and_then(|n| if n > fee(n) { Ok(n) } else { Err(format!("all of {n} would go to the fee")) })
}

pub(super) fn add(purse: &mut Purse, part: Purse) {
    *purse = Purse { free: purse.free + part.free, earned: purse.earned + part.earned };
}
