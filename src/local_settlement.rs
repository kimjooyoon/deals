use super::*;

impl Book<'_> {
    pub(super) fn join(
        &mut self,
        id: &str,
        who: &str,
        name: &str,
        days: [u64; 3],
        earned: &str,
    ) -> Result<(), Refusal> {
        let mut order = self.order_in(id, Phase::Offered)?;
        let claim = &mut order.claim;
        let [target, closes, due] = days;
        if claim.payer != who || !order.fund.is_empty() || claim.proof.is_empty() {
            return no(Code::Rule, format!("{who} can't let {id} join"));
        }
        if closes <= self.next.day || due <= closes {
            return no(Code::Rule, format!("it is day {}, then it closes, and then the work is due", self.next.day));
        }
        if earned != claim.reward.earned.to_string() || counted(claim.reward) == 0 {
            return no(Code::Rule, format!("{id} holds {} that aren't free", claim.reward.earned));
        }
        let fund = Fund { proof: claim.proof.clone(), by: claim.by.clone(), target, closes, due, right: None };
        match self.pot(name)? {
            Some(there) if there.fund != fund => return no(Code::Rule, format!("{name} is on other terms, or over")),
            Some(_) => {}
            None => {
                *self.see(Key::Fund(name.into()))? = Some(Value::Fund(Box::new(Pot { fund, ..Pot::default() })));
            }
        }
        claim.phase = Phase::Funding;
        (order.fund, order.fund_ends) = (name.into(), closes);
        self.put_order(id, order)
    }

    /// The totals of the fund and of what the maker pays in it are enough. Then each order that waits is a step.
    pub(super) fn reserve(&mut self, name: &str, who: &str, request: &str) -> Result<(), Refusal> {
        let request_key = Key::Request(who.into(), request.into());
        if self.see(request_key.clone())?.is_some() {
            return no(Code::Rule, format!("{request} of {who} is done already"));
        }
        let Some(mut pot) = self.pot(name)? else { return no(Code::Rule, format!("there is no fund {name}")) };
        let day = self.next.day;
        if pot.fund.right.is_some() || day >= pot.fund.closes || !pot.fund.by.is_empty() && pot.fund.by != who {
            return no(Code::Rule, format!("{name} isn't open for {who}"));
        }
        if pot.counted < pot.fund.target || self.waiting(name, who)? > 0 {
            return no(
                Code::Rule,
                format!("{name} counts {} of {}, or {who} pays for it", pot.counted, pot.fund.target),
            );
        }
        let (maker, request) = (who.into(), request.into());
        pot.fund.right = Some(Right { maker, request, day, orders: pot.waiting, counted: pot.counted });
        self.next.reserved = (name.into(), pot.waiting);
        *self.see(Key::Fund(name.into()))? = Some(Value::Fund(Box::new(pot)));
        *self.see(request_key)? = Some(Value::Request(name.into()));
        Ok(())
    }

    pub(super) fn assign(&mut self, id: &str) -> Result<(), Refusal> {
        let mut order = self.order_in(id, Phase::Funding)?;
        let (name, left) = self.next.reserved.clone();
        let right = self.pot(&order.fund)?.and_then(|pot| Some((pot.fund.right?.maker, pot.fund.due)));
        let (Some((maker, due)), 1..) = (right.filter(|_| order.fund == name), left) else {
            return no(Code::Rule, format!("{id} isn't in the fund that was reserved"));
        };
        (order.claim.phase, order.claim.by, order.fund_ends) = (Phase::Offered, maker, due);
        self.next.reserved = if left == 1 { Default::default() } else { (name, left - 1) };
        self.put_order(id, order)
    }
}

impl Book<'_> {
    pub(super) fn hand_over(&mut self, to: &str, mut part: Purse) -> Result<(), Refusal> {
        let charge = part.take(fee(part.sum())).unwrap_or_default();
        add(&mut self.next.fees, charge)?;
        self.give(to, part)
    }

    /// Out of what goes to the fees, a judge gets as much as the fee on the reward.
    fn pay_judge(&mut self, fees: &mut Purse, who: &str, reward: u64) -> Result<(), Refusal> {
        let part = fees.take(fee(reward).min(fees.sum())).unwrap_or_default();
        self.give(who, part)
    }

    pub(super) fn pay(&mut self, id: &str, mut order: Order) -> Result<(), Refusal> {
        let claim = &mut order.claim;
        let (charge, part) = std::mem::take(&mut claim.reward).split_fee();
        claim.paid_free = u32::try_from(part.free).map_err(|_| Fault::TooLarge)?;
        add(&mut self.next.fees, charge)?;
        self.give(&claim.by, part)?;
        self.give(&claim.by, std::mem::take(&mut claim.bond))?;
        claim.phase = Phase::Paid;
        self.put_order(id, order)
    }

    pub(super) fn cancel(&mut self, id: &str, who: &str) -> Result<(), Refusal> {
        let mut order = self.order(id)?;
        let claim = &mut order.claim;
        let is_offered = claim.phase == Phase::Offered;
        if !is_offered && claim.phase != Phase::Funding {
            return no(Code::Rule, format!("{id} is {:?}, not Offered", claim.phase));
        }
        let may_refuse = claim.proof.is_empty()
            && (claim.by.is_empty()
                || sum(self.person(&claim.by)?.purse)? < bond(claim.amount)
                || self.person(&claim.payer)?.undecided > 0);
        if who != claim.payer && !(who == claim.by && may_refuse) {
            return no(Code::Rule, format!("{who} can't cancel {id}"));
        }
        if is_offered && !order.fund.is_empty() {
            return no(Code::Rule, format!("{} reserved {id} with a fund", claim.by));
        }
        let is_late = is_offered && !claim.by.is_empty() && !may_refuse && self.next.day > claim.since;
        (claim.phase, claim.since) = (if is_late { Phase::Ignored } else { Phase::Cancelled }, self.next.day);
        self.give(&claim.payer, std::mem::take(&mut claim.reward))?;
        self.put_order(id, order)
    }

    pub(super) fn dispute(&mut self, event: &str, id: &str, who: &str) -> Result<(), Refusal> {
        let day = self.next.day;
        let mut order = self.order_in(id, if event == "dispute" { Phase::Open } else { Phase::Disputed })?;
        let claim = &mut order.claim;
        if event == "dispute" {
            let has_lapsed = !claim.disputed_by.is_empty() && claim.judged_by.is_empty();
            if who == claim.by || has_lapsed && who != claim.payer {
                return no(Code::Rule, format!("{who} can't dispute {id}"));
            }
            claim.stake = self.take(who, claim.amount)?;
            (claim.phase, claim.since, claim.disputed_by) = (Phase::Disputed, day, who.into());
            return self.put_order(id, order);
        }
        let people = [&claim.payer, &claim.by, &claim.disputed_by].map(Name::clone);
        if people.iter().any(|name| name == who) || !self.person(who)?.judges {
            return no(Code::Rule, format!("{who} can't judge {id}"));
        }
        // Whether there is another judge: all of them, less those who can't be it.
        let mut out = 1;
        for (i, name) in people.iter().enumerate() {
            out += u64::from(!people[..i].contains(name) && self.person(name)?.judges);
        }
        let has_others = self.tree.root().sums.judges > out;
        if claim.judged_by == who && has_others {
            return no(Code::Rule, format!("{who} has judged {id}, and now it needs another judge"));
        }
        if event == "clear" {
            let (mut charge, part) = std::mem::take(&mut claim.stake).split_fee();
            self.give(&claim.by, part)?;
            self.pay_judge(&mut charge, who, claim.amount)?;
            add(&mut self.next.fees, charge)?;
            (claim.phase, claim.since) = (Phase::Open, day);
            (claim.judged_by, claim.is_doubted) = (who.into(), false);
        } else if has_others && !claim.is_doubted {
            (claim.judged_by, claim.is_doubted, claim.since) = (who.into(), true, day);
        } else {
            let judges = [Name::from(who), claim.judged_by.clone()];
            self.refute(claim, &judges[..1 + usize::from(claim.is_doubted)])?;
        }
        self.put_order(id, order)
    }

    fn refute(&mut self, claim: &mut Claim, judges: &[Name]) -> Result<(), Refusal> {
        let mut bond = std::mem::take(&mut claim.bond);
        let part = bond.take(claim.amount.min(bond.sum())).unwrap_or_default();
        self.give(&claim.payer, std::mem::take(&mut claim.reward))?;
        self.hand_over(&claim.payer, part)?;
        self.give(&claim.disputed_by, std::mem::take(&mut claim.stake))?;
        for judge in judges {
            self.pay_judge(&mut bond, judge, claim.amount)?;
        }
        add(&mut self.next.fees, bond)?;
        (claim.phase, claim.since) = (Phase::Refuted, self.next.day);
        Ok(())
    }

    /// Nobody said anything more until this day.
    pub(super) fn settle(&mut self, id: &str) -> Result<(), Refusal> {
        let mut order = self.order(id)?;
        let day = self.next.day;
        if order.ends() != Some(day) {
            return no(Code::Rule, format!("{id} doesn't end on day {day}"));
        }
        let claim = &mut order.claim;
        if matches!(claim.phase, Phase::Funding | Phase::Offered) {
            self.give(&claim.payer, std::mem::take(&mut claim.reward))?;
            claim.phase = if claim.phase == Phase::Funding { Phase::Cancelled } else { Phase::Ignored };
            claim.since = day;
        } else if claim.is_doubted {
            let judge = claim.judged_by.clone();
            self.refute(claim, &[judge])?;
        } else if claim.phase == Phase::Open {
            (claim.amount, claim.since) = (claim.reward.sum(), day);
            return self.pay(id, order);
        } else {
            self.give(&claim.disputed_by, std::mem::take(&mut claim.stake))?;
            if claim.disputed_by == claim.payer {
                self.give(&claim.payer, std::mem::take(&mut claim.reward))?;
                self.give(&claim.by, std::mem::take(&mut claim.bond))?;
                claim.phase = Phase::Lapsed;
            } else {
                claim.judged_by = Name::default();
                claim.phase = Phase::Open;
            }
            claim.since = day;
        }
        self.put_order(id, order)
    }

    pub(super) fn expire(&mut self, key: &Key) -> Result<(), Refusal> {
        if !self.next.is_season {
            return no(Code::Rule, "no season ends");
        }
        let mut free = 0;
        match key {
            Key::Person(who) => {
                let mut person = self.person(who)?;
                free = std::mem::take(&mut person.purse.free);
                self.put_person(who, person)?;
            }
            Key::Order(id) => {
                let mut order = self.order(id)?;
                let claim = &mut order.claim;
                for purse in [&mut claim.reward, &mut claim.bond, &mut claim.stake] {
                    free += std::mem::take(&mut purse.free);
                }
                match claim.phase {
                    // What a fund gave to its maker goes on with less.
                    Phase::Offered if !order.fund.is_empty() => claim.amount = claim.reward.earned,
                    Phase::Offered | Phase::Funding => {
                        self.give(&claim.payer, std::mem::take(&mut claim.reward))?;
                        (claim.phase, claim.since) = (Phase::Cancelled, self.next.day);
                    }
                    _ => {}
                }
                self.put_order(id, order)?;
            }
            _ => {}
        }
        if free == 0 {
            return no(Code::Rule, "nothing here ends");
        }
        add(&mut self.next.expired, Purse { free, earned: 0 })
    }
}

pub(super) fn is_undecided(claim: &Claim) -> bool {
    matches!(claim.phase, Phase::Disputed | Phase::Lapsed) && claim.disputed_by == claim.payer
}

/// What people have, and what adds up over a whole ledger, can come to the most that it can count. The ledger stops there.
pub(super) fn add(purse: &mut Purse, part: Purse) -> Result<(), Refusal> {
    *purse = purse.plus(part).ok_or(Fault::TooLarge)?;
    Ok(())
}

pub(super) fn sum(purse: Purse) -> Result<u64, Refusal> {
    Ok(purse.free.checked_add(purse.earned).ok_or(Fault::TooLarge)?)
}
