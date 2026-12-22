use std::collections::{BTreeMap, HashMap};

use lines::Name;

use crate::ledger::Purse;

/// The offers of one check as one maker can take them. `most` may stay above the dearest one.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct DemandGroup {
    pub orders: usize,
    pub most: u64,
    pub gross: u64,
    pub fee: u64,
    pub earned: u64,
    pub accounts: usize,
    pub paying: usize,
    pub largest: u64,
    pub name_bytes: usize,
    pub assigned_orders: usize,
    pub assigned_earned: u64,
}

#[derive(Clone, Copy, Default)]
struct Part {
    orders: usize,
    gross: u64,
    fee: u64,
    earned: u64,
}

#[derive(Default)]
struct Group {
    total: DemandGroup,
    payers: HashMap<Name, Part>,
}

impl Group {
    fn change(&mut self, payer: &str, reward: Purse, added: bool) {
        let (fee, payout) = reward.split_fee();
        if !self.payers.contains_key(payer) {
            self.payers.insert(payer.into(), Part::default());
            self.total.name_bytes += payer.len();
        }
        let part = self.payers.get_mut(payer).unwrap();
        let before = part.earned;
        let edit = |old: &mut u64, n: u64| *old = if added { *old + n } else { *old - n };
        let count = |old: &mut usize| *old = if added { *old + 1 } else { *old - 1 };
        let total = &mut self.total;
        count(&mut part.orders);
        count(&mut total.orders);
        for (own, all, n) in [
            (&mut part.gross, &mut total.gross, reward.sum()),
            (&mut part.fee, &mut total.fee, fee.sum()),
            (&mut part.earned, &mut total.earned, payout.earned),
        ] {
            edit(own, n);
            edit(all, n);
        }
        let after = *part;
        total.paying = total.paying + usize::from(after.earned > 0) - usize::from(before > 0);
        if after.orders == 0 {
            self.payers.remove(payer);
            total.name_bytes -= payer.len();
        }
        total.accounts = self.payers.len();
        if added {
            total.most = total.most.max(reward.sum());
            total.largest = total.largest.max(after.earned);
        } else if before == total.largest && after.earned < before {
            total.largest = self.payers.values().map(|p| p.earned).max().unwrap_or(0);
        }
    }

    fn without(&self, who: &str) -> DemandGroup {
        let mut total = self.total;
        if let Some(own) = self.payers.get(who) {
            total.orders -= own.orders;
            total.gross -= own.gross;
            total.fee -= own.fee;
            total.earned -= own.earned;
            total.accounts -= 1;
            total.paying -= usize::from(own.earned > 0);
            total.name_bytes -= who.len();
            if own.earned == total.largest {
                let others = self.payers.iter().filter(|(name, _)| *name != who);
                total.largest = others.map(|(_, p)| p.earned).max().unwrap_or(0);
            }
        }
        total
    }

    fn with(&self, assigned: &Self, who: &str) -> DemandGroup {
        let (mut total, own) = (self.without(who), assigned.without(who));
        total.orders += own.orders;
        total.gross += own.gross;
        total.fee += own.fee;
        total.earned += own.earned;
        total.most = total.most.max(own.most);
        total.largest = total.largest.max(own.largest);
        total.assigned_orders = own.orders;
        total.assigned_earned = own.earned;
        for (name, part) in assigned.payers.iter().filter(|(name, _)| *name != who) {
            let public = self.payers.get(name);
            if public.is_none() {
                total.accounts += 1;
                total.name_bytes += name.len();
            }
            let public = public.map_or(0, |p| p.earned);
            total.paying += usize::from(part.earned > 0 && public == 0);
            total.largest = total.largest.max(part.earned + public);
        }
        total
    }
}

#[derive(Default)]
struct Side {
    offers: usize,
    groups: HashMap<Name, Group>,
}

/// Every offer with a proof, counted by the maker it is for ("" is anyone), check and payer.
#[derive(Default)]
pub(crate) struct Pool(HashMap<Name, Side>);

impl Pool {
    pub(crate) fn change(&mut self, by: &str, proof: &str, payer: &str, reward: Purse, added: bool) {
        if !self.0.contains_key(by) {
            self.0.insert(by.into(), Side::default());
        }
        let side = self.0.get_mut(by).unwrap();
        side.offers = if added { side.offers + 1 } else { side.offers - 1 };
        if proof.starts_with("check-") {
            if !side.groups.contains_key(proof) {
                side.groups.insert(proof.into(), Group::default());
            }
            let group = side.groups.get_mut(proof).unwrap();
            group.change(payer, reward, added);
            if group.total.orders == 0 {
                side.groups.remove(proof);
            }
        }
        if side.offers == 0 {
            self.0.remove(by);
        }
    }

    pub(crate) fn groups(&self, who: &str, assigned_only: bool) -> (usize, Vec<(Name, DemandGroup)>) {
        let (nobody, nothing) = (Side::default(), Group::default());
        let side = |by: &str| self.0.get(by).unwrap_or(&nobody);
        let (public, own) = (side(""), side(who));
        let open = if assigned_only { &nobody } else { public };
        let shared =
            open.groups.iter().map(|(proof, g)| (proof, g.with(own.groups.get(proof).unwrap_or(&nothing), who)));
        let rest = own.groups.iter().filter(|(proof, _)| !open.groups.contains_key(*proof));
        let all = shared.chain(rest.map(|(proof, g)| (proof, nothing.with(g, who))));
        let groups = all.filter(|(_, g)| g.orders > 0).map(|(proof, g)| (proof.clone(), g)).collect();
        (public.offers + own.offers, groups)
    }

    pub(crate) fn payers(&self, who: &str, proof: &str, assigned_only: bool) -> BTreeMap<Name, (i64, usize)> {
        let mut all = BTreeMap::<_, (i64, usize)>::new();
        let makers = ["", who];
        for by in &makers[usize::from(assigned_only)..] {
            let group = self.0.get(*by).and_then(|side| side.groups.get(proof));
            for (name, part) in group.iter().flat_map(|g| &g.payers).filter(|(name, _)| *name != who) {
                let (earned, orders) = all.entry(name.clone()).or_default();
                *earned += part.earned as i64;
                *orders += part.orders;
            }
        }
        all
    }
}

#[cfg(test)]
mod tests {

    use lines::Document;
    use lines::dice::{Dice, rounds};

    use super::*;
    use crate::{Ledger, Phase, check};

    const MAKERS: [&str; 4] = ["u0", "u1", "u2", "nobody"];

    /// Every open order is read, and nothing is kept.
    fn walked(ledger: &Ledger, who: &str, assigned_only: bool) -> (usize, BTreeMap<String, DemandGroup>) {
        let (mut offers, mut payers) = (0, BTreeMap::<_, BTreeMap<_, u64>>::new());
        let mut groups = BTreeMap::<_, DemandGroup>::new();
        for c in ledger.claims().into_values() {
            if c.phase != Phase::Offered || c.proof.is_empty() || !(c.by.is_empty() || c.by == who) {
                continue;
            }
            offers += 1;
            let assigned = !c.by.is_empty();
            if c.payer == who || !c.proof.starts_with("check-") || (assigned_only && !assigned) {
                continue;
            }
            let (fee, payout) = c.reward.split_fee();
            let g = groups.entry(c.proof.to_string()).or_default();
            g.orders += 1;
            g.most = g.most.max(c.amount);
            g.gross += c.amount;
            g.fee += fee.sum();
            g.earned += payout.earned;
            g.assigned_orders += usize::from(assigned);
            g.assigned_earned += if assigned { payout.earned } else { 0 };
            *payers.entry(c.proof.to_string()).or_default().entry(c.payer).or_default() += payout.earned;
        }
        for (proof, g) in &mut groups {
            let payers = &payers[proof];
            g.accounts = payers.len();
            g.paying = payers.values().filter(|&&v| v > 0).count();
            g.largest = *payers.values().max().unwrap();
            g.name_bytes = payers.keys().map(|p| p.len()).sum();
        }
        (offers, groups)
    }

    fn agrees(ledger: &Ledger, visits: &mut usize) {
        for who in MAKERS {
            for assigned_only in [false, true] {
                let mut expected = walked(ledger, who, assigned_only);
                let (offers, groups) = ledger.demand_groups(who, assigned_only, || *visits += 1).unwrap();
                let mut groups: BTreeMap<_, _> = groups.into_iter().map(|(p, g)| (p.to_string(), g)).collect();
                for (proof, g) in &mut groups {
                    let payers = ledger.demand_payers(who, proof, assigned_only);
                    assert_eq!((payers.len(), payers.values().map(|p| p.1).sum()), (g.accounts, g.orders));
                    assert_eq!(payers.values().map(|p| p.0 as u64).max(), Some(g.largest));
                    let most = &mut expected.1.get_mut(proof).unwrap().most;
                    assert!(g.most >= *most);
                    *most = g.most;
                }
                assert_eq!((offers, groups), expected, "{who} {assigned_only}");
            }
        }
    }

    fn round(_: u64, dice: &mut Dice) -> [u64; 3] {
        let mut ledger = Ledger::default();
        let mut proofs = vec![String::new(), format!("sha256-{}", check::hash(b"x"))];
        for rule in ["has x", "has y"] {
            ledger.add(0, &format!("check {}", lines::to_hex(rule.as_bytes()))).unwrap();
            proofs.push(format!("check-{}", check::hash(rule.as_bytes())));
        }
        for p in 0..5 {
            ledger.add(0, &format!("deposit u{p} 100000")).unwrap();
            ledger.add(0, &format!("grant u{p} 60")).unwrap();
        }
        let (mut visits, mut built, mut done) = (0, None, [0; 3]);
        for i in 0..160 {
            let old = dice.roll(i + 1);
            let line = match dice.roll(12) {
                0..7 => {
                    let by = ["", "u0", "u1", "u2"][dice.roll(4) as usize];
                    let proof = &proofs[dice.roll(4) as usize];
                    format!("offer j{i} u{} {} {by} {proof}", dice.roll(5), 1 + dice.roll(90))
                }
                7..9 => format!("cancel j{old} u{}", dice.roll(5)),
                9 => format!("prove j{old} u{} 7820", dice.roll(3)),
                10 => "day".into(),
                _ if dice.roll(4) == 0 => "season".into(),
                _ => continue,
            };
            let line = line.split_whitespace().collect::<Vec<_>>().join(" ");
            let kind = usize::from(!line.starts_with("offer")) + usize::from(line == "season");
            if ledger.add(0, &line).is_ok() {
                done[kind] += 1;
                built = built.filter(|_| line != "season");
            }
            if i > 20 && dice.roll(8) == 0 {
                ledger.demand_groups("u0", false, || visits += 1);
                agrees(&ledger, &mut visits);
                assert_eq!(*built.get_or_insert(visits), visits, "orders are read once");
            }
        }
        done
    }

    #[test]
    fn shared_demand_equals_a_walk_for_every_maker_after_any_events() {
        let done = rounds(200, round);
        assert!(done.iter().all(|&n| n > 200), "{done:?}");
    }

    #[test]
    fn makers_share_one_reading_through_bursts_longer_than_any_history() {
        let mut ledger = Ledger::default();
        let proof = format!("check-{}", check::hash(b"has x"));
        ledger.add(0, "check 6861732078").unwrap();
        for i in 0..2000 {
            let maker = ["", "u0 ", "u1 ", "u2 "][i % 4];
            ledger.add(0, &format!("deposit p{i} 100")).unwrap();
            ledger.add(0, &format!("offer j{i} p{i} {} {maker}{proof}", 10 + i % 7)).unwrap();
        }
        ledger.settle();
        let mut visits = 0;
        agrees(&ledger, &mut visits);
        assert_eq!(visits, 2000);
        for i in 0..1000 {
            ledger.add(0, &format!("cancel j{i} p{i}")).unwrap();
        }
        agrees(&ledger, &mut visits);
        assert_eq!(visits, 2000);
        for line in ["grant g 30", &format!("offer gift g 20 {proof}"), "season"] {
            ledger.add(0, line).unwrap();
        }
        agrees(&ledger, &mut visits);
        assert_eq!(visits, 3000, "read again, and the expired gift is gone");
    }

    #[test]
    fn a_first_maker_with_few_orders_leaves_the_others_unread() {
        let mut ledger = Ledger::default();
        let proof = format!("check-{}", check::hash(b"has x"));
        ledger.add(0, "check 6861732078").unwrap();
        ledger.add(0, "deposit p 100000").unwrap();
        for i in 0..1000 {
            ledger.add(0, &format!("offer j{i} p 10 u{} {proof}", 1 + i % 2)).unwrap();
        }
        ledger.settle();
        let mut visits = 0;
        assert!(ledger.demand_groups("u0", false, || visits += 1).is_none());
        assert_eq!(visits, 0);
        agrees(&ledger, &mut visits);
        assert_eq!(visits, 1000);
    }
}
