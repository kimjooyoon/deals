use super::*;

impl PhaseDelta {
    pub fn expand(&mut self) {
        if self.copies <= 1 {
            return;
        }
        for positions in self.changes.values_mut() {
            let n = positions.len();
            positions.reserve_exact(n * (self.copies - 1));
            for k in 1..self.copies {
                let start = k * self.width;
                for i in 0..n {
                    positions.push(start + positions[i]);
                }
            }
        }
        self.width *= self.copies;
        self.copies = 1;
    }
}

impl Ledger {
    #[cfg(test)]
    pub fn phase_changes(&self, token: &str, revision: &str) -> Option<(String, BTreeMap<&'static str, Vec<usize>>)> {
        let mut delta = self.phase_delta(token, revision, false)?;
        delta.expand();
        Some((delta.watch, delta.changes))
    }

    pub fn phase_delta(&self, token: &str, revision: &str, with_counts: bool) -> Option<PhaseDelta> {
        self.read_phase_delta(token, revision, with_counts, false)
    }

    pub fn distinct_phase_delta(&self, token: &str, revision: &str, with_counts: bool) -> Option<PhaseDelta> {
        self.read_phase_delta(token, revision, with_counts, true)
    }

    fn read_phase_delta(&self, token: &str, revision: &str, with_counts: bool, distinct: bool) -> Option<PhaseDelta> {
        let mut guard = self.watch.lock().unwrap();
        let watch = guard.as_mut().filter(|watch| watch.token == token)?;
        let mut changes = BTreeMap::<_, Vec<_>>::new();
        watch.advance(revision, |label, order, range, _| {
            let positions = changes.entry(label).or_default();
            if distinct {
                positions.push(match order {
                    WatchOrder::Wide([]) | WatchOrder::Packed([]) => range.start,
                    WatchOrder::Wide(order) => *order[range].iter().min().unwrap(),
                    WatchOrder::Packed(order) => usize::from(*order[range].iter().min().unwrap()),
                });
                return;
            }
            match order {
                WatchOrder::Wide([]) | WatchOrder::Packed([]) => positions.extend(range),
                WatchOrder::Wide(order) => positions.extend_from_slice(&order[range]),
                WatchOrder::Packed(order) => positions.extend(order[range].iter().copied().map(usize::from)),
            }
        });
        for positions in changes.values_mut() {
            positions.sort_unstable();
        }
        Some(PhaseDelta {
            watch: watch.token.clone(),
            changes,
            counts: with_counts.then(|| watch.counts.clone()),
            width: if distinct { watch.width * watch.copies } else { watch.width },
            copies: if distinct { 1 } else { watch.copies },
        })
    }

    pub fn phase_id_delta(&self, token: &str, revision: &str, with_counts: bool) -> Option<PhaseIdDelta> {
        self.collect_phase_ids(token, revision, with_counts, |watch, indices, inverse| {
            watch.sorted_ids(indices, inverse, &watch.prefix)
        })
    }

    pub fn packed_phase_ids(&self, token: &str, revision: &str, with_counts: bool) -> Option<PhaseIdDelta<PhaseIds>> {
        self.collect_phase_ids(token, revision, with_counts, |watch, mut indices, inverse| {
            if let Some(WatchKeys::Decimal(seq)) = watch.range.as_ref().map(|r| &r.keys)
                && seq.suffix.is_empty()
                && seq.step > 0
                && seq.digits <= 9
                && seq.first + seq.step * (watch.width - 1) as i64 <= 999_999_999
            {
                for i in &mut indices {
                    *i = seq.rank(*i, inverse);
                }
                indices.sort_unstable();
                return PhaseIds::Numbers {
                    prefix: [&*watch.prefix, &seq.stem].concat(),
                    first: format!("{:0width$}", seq.first, width = seq.digits),
                    step: seq.step,
                    ranks: indices,
                };
            }
            PhaseIds::Names { prefix: watch.prefix.clone(), tails: watch.sorted_ids(indices, inverse, "") }
        })
    }

    fn collect_phase_ids<T>(
        &self,
        token: &str,
        revision: &str,
        with_counts: bool,
        mut render: impl FnMut(&PhaseWatch, Vec<usize>, &mut Vec<u16>) -> T,
    ) -> Option<PhaseIdDelta<T>> {
        let mut guard = self.watch.lock().unwrap();
        let watch = guard.as_mut().filter(|watch| watch.token == token)?;
        let mut slots = BTreeMap::<_, Vec<_>>::new();
        watch.advance(revision, |label, _, _, i| slots.entry(label).or_default().push(i));
        let mut inverse = Vec::new();
        let changes = slots.into_iter().map(|(label, indices)| (label, render(watch, indices, &mut inverse))).collect();
        Some(PhaseIdDelta { watch: watch.token.clone(), changes, counts: with_counts.then(|| watch.counts.clone()) })
    }

    pub fn phase_alerts(&self) -> [Option<bool>; 256] {
        self.inspect_watches(&self.watch, |w| w.phases.as_deref(), PhaseWatch::has_changes)
    }

    pub fn activity_alerts(&self) -> [Option<bool>; 256] {
        self.inspect_watches(
            &self.activity_watch,
            |w| w.activity.as_deref(),
            |watch| watch.pending.iter().any(|&i| self.activity(watch.payer(i)) != watch.slots[i].last),
        )
    }

    pub fn offer_alerts(&self) -> [Option<(bool, bool)>; 256] {
        self.inspect_watches(
            &self.offers_since,
            |w| w.offers.as_deref(),
            |watch| (!watch.added.is_empty(), !watch.removed.is_empty()),
        )
    }

    fn inspect_watches<W, T: Copy>(
        &self,
        active: &std::sync::Mutex<Option<Box<W>>>,
        parked: fn(&Watches) -> Option<&W>,
        inspect: impl Fn(&W) -> T,
    ) -> [Option<T>; 256] {
        let mut sessions = self.sessions.lock().unwrap();
        if !sessions.edits.is_empty() {
            sessions.flush();
        }
        let mut alerts = [None; 256];
        alerts[sessions.current as usize] = active.lock().unwrap().as_deref().map(&inspect);
        for (&slot, set) in &sessions.others {
            alerts[slot as usize] = parked(set).map(&inspect);
        }
        alerts
    }

    pub fn phase_counts(&self, token: &str, revision: &str) -> Option<(String, BTreeMap<&'static str, usize>)> {
        let mut guard = self.watch.lock().unwrap();
        let watch = guard.as_mut().filter(|watch| watch.token == token)?;
        watch.advance(revision, |_, _, _, _| {});
        Some((watch.token.clone(), watch.counts.clone()))
    }
}
