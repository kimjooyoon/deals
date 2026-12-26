use super::*;

impl ExactMatches {
    pub fn prices(&self) -> impl ExactSizeIterator<Item = (u64, usize)> + '_ {
        self.0
            .as_slice()
            .iter()
            .map(|(std::cmp::Reverse(earned), (_, source, id, _))| (*earned, source.len() + id.len()))
    }
}

impl Iterator for ExactMatches {
    type Item = ExactMatch;

    fn next(&mut self) -> Option<Self::Item> {
        let (std::cmp::Reverse(earned), (scanned, source, id, amount)) = self.0.next()?;
        Some(ExactMatch { source, id, earned, amount, scanned })
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

impl ExactSizeIterator for ExactMatches {}

impl Ledger {
    pub fn ranked_reuse(
        &self,
        who: &str,
        cost: u64,
        limit: usize,
    ) -> (usize, impl ExactSizeIterator<Item = (Name, Name, u64, bool)> + use<>) {
        let (scanned, best) = self
            .select_values(who, cost, limit, false, usize::MAX, |index, source, id, claim| {
                (index, source.clone(), Name::from(id), !claim.by.is_empty())
            })
            .expect("unbounded scan");
        (
            scanned,
            best.into_iter()
                .map(|(std::cmp::Reverse(earned), (_, source, id, assigned))| (source, id, earned, assigned)),
        )
    }

    pub fn exact_matches(&self, who: &str, cost: u64, limit: usize) -> (usize, ExactMatches) {
        let (scanned, best) = self
            .select_values(who, cost, limit, true, usize::MAX, |index, source, id, claim| {
                (index, source.clone(), Name::from(id), claim.amount)
            })
            .expect("unbounded scan");
        (scanned, ExactMatches(best.into_iter()))
    }

    pub fn exact_rewards(&self, who: &str, cost: u64, limit: usize) -> impl ExactSizeIterator<Item = u64> + use<> {
        let probe = (self.open.rows.scan_bound() / 32).max(256);
        let best = match self.select_values(who, cost, limit, true, probe, |_, _, _, _| ()) {
            Some((_, best)) => best,
            None => self.scan_rewards(who, cost, limit),
        };
        best.into_iter().map(|(std::cmp::Reverse(earned), ())| earned)
    }

    pub(super) fn scan_rewards(&self, who: &str, cost: u64, limit: usize) -> Vec<(std::cmp::Reverse<u64>, ())> {
        use std::cmp::Reverse;
        let mut best = std::collections::BinaryHeap::new();
        let mut floor = cost;
        let mut sources = self.paid_sources(who);
        let mut matches = |proof| str::starts_with(proof, "sha256-") && sources.lookup(proof).is_some();
        let slots = self.open.proofs.len();
        let eligible = if self.open.rows.scan_bound() >= 4 * slots {
            let mut eligible = vec![0u8; slots.div_ceil(8)];
            for i in 0..slots {
                if self.open.counts[i] != 0 && matches(self.open.proof_at(i)) {
                    eligible[i / 8] |= 1 << (i % 8);
                }
            }
            eligible
        } else {
            Vec::new()
        };
        for row in self.open.rows.value_views(OpenRow::borrowed) {
            let c = row.expect("same claim layout").0;
            if c.phase != Phase::Offered || c.payer == who || (!c.by.is_empty() && c.by != who) {
                continue;
            }
            let earned = c.reward.split_fee().1.earned;
            if earned <= floor {
                continue;
            }
            let paid = match OpenClaims::code(c.proof) {
                Some(i) if !eligible.is_empty() => eligible[i / 8] & (1 << (i % 8)) != 0,
                Some(i) => matches(self.open.proof_at(i)),
                None => matches(c.proof),
            };
            if !paid {
                continue;
            }
            if best.len() < limit {
                best.push((Reverse(earned), ()));
            } else {
                *best.peek_mut().unwrap() = (Reverse(earned), ());
            }
            if best.len() == limit {
                let (Reverse(minimum), ()) = best.peek().unwrap();
                floor = *minimum;
            }
        }
        best.into_sorted_vec()
    }

    pub(super) fn select_values<T: Ord>(
        &self,
        who: &str,
        cost: u64,
        limit: usize,
        exact: bool,
        probe: usize,
        keep: impl Fn(usize, &Name, &str, crate::ClaimView<'_>) -> T,
    ) -> Option<Selection<T>> {
        use std::cmp::Reverse;
        use std::collections::BinaryHeap;
        let mut range = self
            .skipped
            .lock()
            .unwrap()
            .take()
            .filter(|p| p.count > 0 && p.exact == exact && p.who == who && p.costs.contains(&cost))
            .unwrap_or_else(|| {
                Box::new(Skipped {
                    exact,
                    who: who.into(),
                    first: "".into(),
                    through: "".into(),
                    count: 0,
                    costs: 0..u64::MAX,
                })
            });
        let mut best = Vec::new();
        let mut heap = BinaryHeap::new();
        let mut lowest = u64::MAX;
        let mut floor = cost;
        let mut sources = self.paid_sources(who);
        let mut scanned = 0;
        let mut seek = range.count > 0;
        let mut record = !seek;
        let assigned = format!("verify {who}");
        let keys = |from: &str| merge(self.list_keys(&assigned, from), self.list_keys("proof", from), |a, b| a <= b);
        let mut candidates = keys("");
        let mut claim = self.open.views();
        let mut expanded = String::new();
        let mut through = None;
        while let Some(key) = candidates.next() {
            if limit == 0 {
                break;
            }
            let (price, raw) = key.split_once(' ').unwrap();
            let id = self.ids.expand_into(raw, &mut expanded);
            if seek && (price, id) >= range.first.split_once(' ').unwrap() {
                seek = false;
                if floor < range.costs.end {
                    scanned += range.count;
                    candidates = keys(&name!("{}\0", range.through));
                    continue;
                }
            }
            let Some(c) = claim(id) else { continue };
            scanned += 1;
            let upper = c.amount - fee(c.amount);
            if upper <= floor {
                break;
            }
            if scanned == probe && best.len() <= limit / 5 && heap.is_empty() && range.count < probe {
                return None;
            }
            let earned = c.reward.split_fee().1.earned;
            let source = if c.payer == who || earned <= floor || (exact && !c.proof.starts_with("sha256-")) {
                None
            } else {
                sources.lookup(c.proof)
            };
            let Some(source) = source else {
                if record {
                    if range.count == 0 {
                        range.first = name!("{price} {id}");
                    }
                    through = Some((price, raw));
                    range.count += 1;
                    range.costs.end = upper;
                    if c.payer != who && earned <= floor {
                        range.costs.start = range.costs.start.max(earned);
                    }
                }
                continue;
            };
            if range.count > 0 {
                record = false;
            }
            let order = (Reverse(earned), keep(scanned, source, id, c));
            if heap.is_empty() && best.len() < limit {
                best.push(order);
                lowest = lowest.min(earned);
                if best.len() == limit {
                    floor = lowest;
                }
            } else {
                if heap.is_empty() {
                    heap = BinaryHeap::from(std::mem::take(&mut best));
                }
                *heap.peek_mut().unwrap() = order;
                let (Reverse(minimum), ..) = heap.peek().unwrap();
                floor = *minimum;
            }
        }
        if let Some((price, raw)) = through {
            range.through = name!("{price} {}", self.ids.decode(raw));
        }
        *self.skipped.lock().unwrap() = Some(range);
        if !heap.is_empty() {
            best = heap.into_vec();
        }
        best.sort_unstable();
        Some((scanned, best))
    }
}

type Selection<T> = (usize, Vec<(std::cmp::Reverse<u64>, T)>);

impl<'a> PaidSources<'a> {
    pub fn lookup(&mut self, proof: &'a str) -> Option<&Name> {
        if let Some(index) = self.recent.iter().position(|item| item.as_ref().is_some_and(|(key, _)| *key == proof)) {
            if index > 0 {
                self.recent[..=index].rotate_right(1);
            }
        } else {
            if self.key.is_empty() {
                self.key.reserve(self.maker.len() + 1 + proof.len());
                self.key.push_str(self.maker);
                self.key.push(' ');
            }
            self.key.truncate(self.maker.len() + 1);
            self.key.push_str(proof);
            let source = self.ledger.source_slot(&self.key, self.maker, proof).map(|(_, id)| Name::from(id));
            self.recent.rotate_right(1);
            self.recent[0] = Some((proof, source));
        }
        self.recent[0].as_ref()?.1.as_ref()
    }
}
