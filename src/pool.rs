use std::collections::{BTreeMap, HashMap};

use lines::Name;

use crate::ClaimView;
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

/// Some orders of one payer.
#[derive(Clone, Copy, Default)]
struct Part {
    orders: usize,
    most: u64,
    gross: u64,
    fee: u64,
    earned: u64,
}

impl Part {
    fn of(reward: Purse) -> Self {
        let (fee, payout) = reward.split_fee();
        let gross = reward.sum();
        Self { orders: 1, most: gross, gross, fee: fee.sum(), earned: payout.earned }
    }

    fn add(&mut self, n: Self) {
        self.orders += n.orders;
        self.most = self.most.max(n.most);
        self.gross += n.gross;
        self.fee += n.fee;
        self.earned += n.earned;
    }
}

#[derive(Default)]
struct Group {
    total: DemandGroup,
    payers: HashMap<Name, Part>,
}

impl Group {
    fn add(&mut self, payer: &str, n: Part) {
        let total = &mut self.total;
        if !self.payers.contains_key(payer) {
            self.payers.insert(payer.into(), Part::default());
            total.name_bytes += payer.len();
            total.accounts += 1;
        }
        let part = self.payers.get_mut(payer).unwrap();
        total.paying += usize::from(part.earned == 0 && n.earned > 0);
        part.add(n);
        total.orders += n.orders;
        total.most = total.most.max(n.most);
        total.gross += n.gross;
        total.fee += n.fee;
        total.earned += n.earned;
        total.largest = total.largest.max(part.earned);
    }

    fn remove(&mut self, payer: &str, n: Part) {
        let total = &mut self.total;
        let part = self.payers.get_mut(payer).unwrap();
        let before = part.earned;
        part.orders -= n.orders;
        part.gross -= n.gross;
        part.fee -= n.fee;
        part.earned -= n.earned;
        total.orders -= n.orders;
        total.gross -= n.gross;
        total.fee -= n.fee;
        total.earned -= n.earned;
        total.paying -= usize::from(before > 0 && part.earned == 0);
        if part.orders == 0 {
            self.payers.remove(payer);
            total.name_bytes -= payer.len();
            total.accounts -= 1;
        }
        if before == total.largest && n.earned > 0 {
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
pub(crate) struct Pool {
    makers: HashMap<Name, Side>,
    payers: usize,
}

/// No maker can be answered with more payers in all groups, so far above that nothing is kept.
const PAYERS: usize = if cfg!(test) { 3000 } else { 1 << 18 };
const BLOCK: usize = 4096;

/// One count for all makers, from the second question on or when the first maker can take many orders.
#[derive(Default)]
pub(crate) enum Shared {
    #[default]
    Unasked,
    Asked,
    Kept(Box<Pool>),
    TooMany,
}

impl Pool {
    /// None if there are too many payers.
    pub(crate) fn read<'a>(offers: impl Iterator<Item = ClaimView<'a>>) -> Option<Self> {
        let mut pool = Self::default();
        let mut parts = HashMap::with_capacity(2 * BLOCK);
        let mut offers = offers.peekable();
        while let Some(c) = offers.next() {
            // Equal proofs of a ledger are mostly one text, which is quicker to compare by its place.
            let key = (c.by, c.proof.as_ptr().addr(), c.payer);
            parts.entry(key).or_insert((c.proof, Part::default())).1.add(Part::of(c.reward));
            if parts.len() == BLOCK || offers.peek().is_none() {
                for ((by, _, payer), (proof, part)) in parts.drain() {
                    pool.add(by, proof, payer, part);
                }
                if pool.is_large() {
                    return None;
                }
            }
        }
        Some(pool)
    }

    pub(crate) fn is_large(&self) -> bool {
        self.payers > PAYERS
    }

    pub(crate) fn change(&mut self, by: &str, proof: &str, payer: &str, reward: Purse, added: bool) {
        if added {
            self.add(by, proof, payer, Part::of(reward))
        } else {
            self.remove(by, proof, payer, Part::of(reward))
        }
    }

    fn add(&mut self, by: &str, proof: &str, payer: &str, part: Part) {
        if !self.makers.contains_key(by) {
            self.makers.insert(by.into(), Side::default());
        }
        let side = self.makers.get_mut(by).unwrap();
        side.offers += part.orders;
        if proof.starts_with("check-") {
            if !side.groups.contains_key(proof) {
                side.groups.insert(proof.into(), Group::default());
            }
            let group = side.groups.get_mut(proof).unwrap();
            self.payers -= group.total.accounts;
            group.add(payer, part);
            self.payers += group.total.accounts;
        }
    }

    fn remove(&mut self, by: &str, proof: &str, payer: &str, part: Part) {
        let side = self.makers.get_mut(by).unwrap();
        side.offers -= part.orders;
        if proof.starts_with("check-") {
            let group = side.groups.get_mut(proof).unwrap();
            self.payers -= group.total.accounts;
            group.remove(payer, part);
            self.payers += group.total.accounts;
            if group.total.orders == 0 {
                side.groups.remove(proof);
            }
        }
        if side.offers == 0 {
            self.makers.remove(by);
        }
    }

    pub(crate) fn groups(&self, who: &str, assigned_only: bool) -> (usize, Vec<(Name, DemandGroup)>) {
        let (nobody, nothing) = (Side::default(), Group::default());
        let side = |by: &str| self.makers.get(by).unwrap_or(&nobody);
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
            let group = self.makers.get(*by).and_then(|side| side.groups.get(proof));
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

    /// A line that moves an offer into a fund, a fund to its maker, or pays an offer that is reserved.
    fn fund_line(ledger: &Ledger, dice: &mut Dice, i: u64) -> Option<String> {
        let name = format!("f{}", i / 40 * 4 + dice.roll(4));
        let there = ledger.fund(&name);
        let kind = dice.roll(7);
        if kind == 4 {
            return Some(format!("reserve {name} {} r{i}", MAKERS[dice.roll(3) as usize]));
        }
        let fits = |id: &str, c: &crate::Claim| match (kind, &there) {
            (6, _) => c.phase == Phase::Funding,
            _ if c.phase != Phase::Offered || c.proof.is_empty() => false,
            (5, _) => ledger.fund_of(id).is_some(),
            (_, Some(there)) => ledger.fund_of(id).is_none() && c.proof == there.proof && c.by == there.by,
            (_, None) => ledger.fund_of(id).is_none(),
        };
        let mut offers: Vec<_> = ledger.claims().into_iter().filter(|(id, c)| fits(id, c)).collect();
        if offers.is_empty() {
            return None;
        }
        let (id, c) = offers.swap_remove(dice.roll(offers.len() as u64) as usize);
        if kind == 5 {
            return Some(format!("prove {id} {} 7820", c.by));
        }
        if kind == 6 {
            return Some(format!("cancel {id} {}", c.payer));
        }
        let [target, closes, due] = there.map_or_else(
            || [1 + dice.roll(90), ledger.day + 1 + dice.roll(3), ledger.day + 4 + dice.roll(3)],
            |there| [there.target, there.closes, there.due],
        );
        Some(format!("join {id} {} {name} {target} {closes} {due} {}", c.payer, c.reward.earned))
    }

    /// Joined, reserved, left, ended short, reserved and paid, reserved and late, and kept by a season with less.
    fn moved<K: Ord>(before: &BTreeMap<K, crate::Claim>, after: &BTreeMap<K, crate::Claim>, line: &str) -> [u64; 7] {
        let mut n = [0; 7];
        for (id, was) in before {
            let is = &after[id];
            let was_reserved = was.phase == Phase::Offered && !was.by.is_empty();
            let kind = match (was.phase, is.phase) {
                (Phase::Offered, Phase::Funding) => 0,
                (Phase::Funding, Phase::Offered) => 1,
                (Phase::Funding, Phase::Cancelled) if line.starts_with("cancel") => 2,
                (Phase::Funding, Phase::Cancelled) if line == "day" => 3,
                (Phase::Offered, Phase::Paid) if was_reserved => 4,
                (Phase::Offered, Phase::Ignored) if was_reserved => 5,
                (Phase::Offered, Phase::Offered) if was.amount > is.amount => 6,
                _ => continue,
            };
            n[kind] += 1;
        }
        n
    }

    fn round(_: u64, dice: &mut Dice) -> [u64; 10] {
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
        let (mut visits, mut built, mut done) = (0, None, [0; 10]);
        for i in 0..160 {
            let old = dice.roll(i + 1);
            let line = match dice.roll(20) {
                12.. => match fund_line(&ledger, dice, i) {
                    Some(line) => line,
                    None => continue,
                },
                0..7 => {
                    let by = ["", "u0", "u1", "u2"][dice.roll(4) as usize];
                    let proof = &proofs[dice.roll(4) as usize];
                    format!("offer j{i} u{} {} {by} {proof}", dice.roll(5), 1 + dice.roll(90))
                }
                7..9 => format!("cancel j{old} u{}", dice.roll(5)),
                9 => format!("prove j{old} u{} 7820", dice.roll(3)),
                10 => "day".into(),
                _ if dice.roll(4) == 0 => "season".into(),
                _ => format!("grant u{} {}", dice.roll(5), 1 + dice.roll(30)),
            };
            let line = line.split_whitespace().collect::<Vec<_>>().join(" ");
            let kind = usize::from(!line.starts_with("offer")) + usize::from(line == "season");
            let before = ledger.claims();
            if ledger.add(0, &line).is_ok() {
                done[kind] += 1;
                let moves = moved(&before, &ledger.claims(), &line);
                done[3..].iter_mut().zip(moves).for_each(|(n, more)| *n += more);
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
        let done = rounds(1000, round);
        assert!(done[..3].iter().all(|&n| n > 200) && done[3..].iter().all(|&n| n > 30), "{done:?}");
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

    #[test]
    fn too_many_payers_are_neither_kept_nor_read_twice() {
        let proof = format!("check-{}", check::hash(b"has x"));
        for before in [2990, 9000] {
            let mut ledger = Ledger::default();
            ledger.add(0, "check 6861732078").unwrap();
            let offer = |ledger: &mut Ledger, i: usize| {
                ledger.add(0, &format!("deposit p{i} 10")).unwrap();
                ledger.add(0, &format!("offer j{i} p{i} 10 {proof}")).unwrap();
            };
            (0..before).for_each(|i| offer(&mut ledger, i));
            ledger.settle();
            let mut visits = 0;
            let kept = ledger.demand_groups("u0", false, || visits += 1).is_some();
            assert_eq!((kept, visits < before), (before == 2990, before != 2990));
            (before..before + 11).for_each(|i| offer(&mut ledger, i));
            assert!(ledger.demand_groups("u0", false, || visits = 0).is_none());
            assert!(visits > 0 && matches!(*ledger.demand_pool.lock().unwrap(), Shared::TooMany));
        }
    }

    #[test]
    fn nothing_is_counted_before_a_question_nor_above_the_bound() {
        let proof = format!("check-{}", check::hash(b"has x"));
        let mut ledger = Ledger::default();
        ledger.add(0, "check 6861732078").unwrap();
        let state = |ledger: &Ledger| match &*ledger.demand_pool.lock().unwrap() {
            Shared::Unasked => "unasked",
            Shared::Asked => "asked",
            Shared::Kept(_) => "kept",
            Shared::TooMany => "too many",
        };
        let offer = |ledger: &mut Ledger, i: usize| {
            ledger.add(0, &format!("deposit p{i} 10")).unwrap();
            ledger.add(0, &format!("offer j{i} p{i} 10 {proof}")).unwrap();
        };
        (0..2999).for_each(|i| offer(&mut ledger, i));
        for line in ["deposit u0 100", "cancel j0 p0", "offer again p0 10 u0", "claim again u0", "day", "season"] {
            ledger.add(0, line).unwrap();
            assert_eq!(state(&ledger), "unasked", "{line}");
        }
        ledger.settle();
        assert!(ledger.demand_groups("u0", false, || ()).is_some());
        (2999..3001).for_each(|i| offer(&mut ledger, i));
        assert_eq!(state(&ledger), "kept");
        offer(&mut ledger, 3001);
        assert_eq!(state(&ledger), "too many");
    }
}
