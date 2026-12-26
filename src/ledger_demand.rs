use super::*;

pub(super) const DEMAND_HISTORY: usize = 256;
pub(super) const DEMAND_IDS: usize = 64;

pub(super) struct DemandRun {
    pub(super) first: DemandChange,
    pub(super) second: Option<Box<DemandChange>>,
    pub(super) count: u32,
}

impl DemandRun {
    fn at(&self, index: u32) -> &DemandChange {
        if index % 2 == 1
            && let Some(other) = &self.second
        {
            other
        } else {
            &self.first
        }
    }
}

impl DemandMarker {
    pub fn skipped_since(&self, previous: &Self) -> Option<isize> {
        if self.2 != previous.2 || !std::sync::Arc::ptr_eq(&self.0, &previous.0) {
            return None;
        }
        self.1.checked_sub(previous.1)
    }
}

impl Ledger {
    pub fn demand_marker(&self, who: &str) -> DemandMarker {
        let mut slot = self.demand_marker.lock().unwrap();
        if let Some(current) = slot.as_ref()
            && current.0.as_ref() == who
        {
            return current.clone();
        }
        slot.insert(DemandMarker(who.into(), 0, 0)).clone()
    }

    pub fn demand_changes_since(
        &self,
        previous: &DemandMarker,
        current: &DemandMarker,
    ) -> Option<(isize, impl Iterator<Item = &DemandChange>)> {
        let (delta, runs) = self.demand_runs_since(previous, current)?;
        Some((delta, runs.flat_map(|(change, n)| std::iter::repeat_n(change, n as usize))))
    }

    pub fn demand_edits_since(
        &self,
        previous: &DemandMarker,
        current: &DemandMarker,
    ) -> Option<impl Iterator<Item = (&str, &DemandChange)>> {
        let count = usize::try_from(current.2.checked_sub(previous.2)?).ok()?;
        let start = self.demand_ids.len().checked_sub(count)?;
        let (_, changes) = self.demand_changes_since(previous, current)?;
        Some(self.demand_ids.range(start..).map(Name::as_str).zip(changes))
    }

    pub fn demand_runs_since(
        &self,
        previous: &DemandMarker,
        current: &DemandMarker,
    ) -> Option<(isize, impl Iterator<Item = (&DemandChange, u32)>)> {
        let (delta, blocks) = self.demand_blocks(previous, current)?;
        let runs = blocks.flat_map(|(block, start)| {
            let paired = block.second.is_some();
            let end = if paired { block.count } else { start + 1 };
            (start..end).map(move |i| (block.at(i), if paired { 1 } else { block.count - start }))
        });
        Some((delta, runs))
    }

    pub fn demand_totals_since(
        &self,
        previous: &DemandMarker,
        current: &DemandMarker,
    ) -> Option<(isize, impl Iterator<Item = (&DemandChange, u32)>)> {
        let (delta, blocks) = self.demand_blocks(previous, current)?;
        let totals = blocks.flat_map(|(block, start)| {
            let n = block.count - start;
            let other = if block.second.is_some() { n / 2 } else { 0 };
            std::iter::once((block.at(start), n - other)).chain((other != 0).then(|| (block.at(start + 1), other)))
        });
        Some((delta, totals))
    }

    fn demand_blocks(
        &self,
        previous: &DemandMarker,
        current: &DemandMarker,
    ) -> Option<(isize, impl Iterator<Item = (&DemandRun, u32)>)> {
        let slot = self.demand_marker.lock().unwrap();
        let live = slot.as_ref()?;
        if !std::sync::Arc::ptr_eq(&previous.0, &current.0) || live.skipped_since(current)? != 0 {
            return None;
        }
        let mut remaining = current.2.checked_sub(previous.2)?;
        let mut start = self.demand_changes.len();
        let mut skip = 0;
        while remaining > 0 {
            start = start.checked_sub(1)?;
            let count = self.demand_changes[start].count;
            let take = remaining.min(u64::from(count));
            skip = count - take as u32;
            remaining -= take;
        }
        let runs = self.demand_changes.range(start..).map(move |block| (block, std::mem::take(&mut skip)));
        Some((current.1.checked_sub(previous.1)?, runs))
    }

    /// The offers and groups that `who` can take, from one count kept for all makers.
    /// None if `who` is the first to ask and can take few of the open orders, or there are too many payers.
    pub fn demand_groups(
        &self,
        who: &str,
        assigned_only: bool,
        mut visited: impl FnMut(),
    ) -> Option<(usize, Vec<(Name, DemandGroup)>)> {
        let mut slot = self.demand_pool.lock().unwrap();
        let known = std::mem::replace(&mut *slot, Shared::TooMany);
        *slot = match known {
            Shared::Kept(pool) => Shared::Kept(pool),
            Shared::TooMany => return None,
            Shared::Unasked if !self.dense_market(who, true, true) => {
                *slot = Shared::Asked;
                return None;
            }
            Shared::Unasked | Shared::Asked => {
                let offers = self.open.values().filter(|c| c.phase == Phase::Offered && !c.proof.is_empty());
                Shared::Kept(Box::new(Pool::read(offers.inspect(|_| visited()))?))
            }
        };
        let Shared::Kept(pool) = &*slot else { return None };
        Some(pool.groups(who, assigned_only))
    }

    /// Earnings and orders of each payer in one of the last answer's groups.
    pub fn demand_payers(&self, who: &str, proof: &str, assigned_only: bool) -> BTreeMap<Name, (i64, usize)> {
        let slot = self.demand_pool.lock().unwrap();
        if let Shared::Kept(pool) = &*slot { pool.payers(who, proof, assigned_only) } else { BTreeMap::new() }
    }

    /// Only after a demand reading. The count is dropped once there are too many payers.
    #[cold]
    #[inline(never)]
    fn pool_changed(&mut self, claim: &Claim, added: bool) {
        let slot = self.demand_pool.get_mut().unwrap();
        if let Shared::Kept(pool) = slot
            && !claim.proof.is_empty()
        {
            let proof = self.open.lookup(&claim.proof).unwrap_or(&claim.proof);
            pool.change(&claim.by, proof, &claim.payer, claim.reward, added);
            if pool.is_large() {
                *slot = Shared::TooMany;
            }
        }
    }

    pub(super) fn demand_changed(&mut self, id: &Name, claim: &Claim, added: bool) {
        if matches!(self.demand_pool.get_mut(), Ok(Shared::Kept(_))) {
            self.pool_changed(claim, added);
        }
        let slot = self.demand_marker.get_mut().unwrap();
        let Some(current) = slot else { return };
        let who = current.0.as_ref();
        if claim.proof.is_empty() || (!claim.by.is_empty() && claim.by.as_str() != who) {
            return;
        }
        let proof = self.open.lookup(&claim.proof).unwrap_or(&claim.proof);
        if claim.payer.as_str() == who || !proof.starts_with("check-") {
            if let Some(next) = current.1.checked_add(if added { 1 } else { -1 }) {
                current.1 = next;
            } else {
                *slot = None;
            }
            return;
        }
        if current.2 == u64::MAX {
            *slot = None;
            return;
        }
        current.2 += 1;
        if self.demand_ids.len() == DEMAND_IDS {
            self.demand_ids.pop_front();
        }
        self.demand_ids.push_back(id.clone());
        let assigned = !claim.by.is_empty();
        let matches = |last: &DemandChange| {
            last.added == added
                && last.assigned == assigned
                && last.reward == claim.reward
                && last.payer == claim.payer
                && last.proof == proof
        };
        let history = &mut self.demand_changes;
        if let Some(last) = history.back_mut()
            && last.count < u32::MAX
            && matches(last.at(last.count))
        {
            last.count += 1;
            return;
        }
        let len = history.len();
        if len >= 2
            && history[len - 1].count == 1
            && history[len - 2].count == 1
            && history[len - 1].first.added == added
            && matches(&history[len - 2].first)
        {
            let second = history.pop_back().unwrap().first;
            let first = history.back_mut().unwrap();
            first.second = Some(Box::new(second));
            first.count = 3;
            return;
        }
        if len == DEMAND_HISTORY {
            history.pop_front();
        }
        if history.capacity() == 0 {
            history.reserve_exact(2);
        }
        history.push_back(DemandRun {
            first: DemandChange {
                proof: proof.into(),
                payer: claim.payer.clone(),
                reward: claim.reward,
                assigned,
                added,
            },
            second: None,
            count: 1,
        });
    }
}
