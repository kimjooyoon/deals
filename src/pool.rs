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
#[path = "pool_tests.rs"]
mod tests;
