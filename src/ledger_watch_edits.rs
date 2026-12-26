use super::*;

pub(super) struct PhaseWatch {
    pub(super) initial_revision_len: Option<usize>,
    pub(super) counts: BTreeMap<&'static str, usize>,
    pub(super) token: String,
    pub(super) prefix: String,
    pub(super) names: String,
    pub(super) slots: Vec<WatchSlot>,
    pub(super) range: Option<Box<WatchPages>>,
    pub(super) order: Vec<usize>,
    pub(super) width: usize,
    pub(super) copies: usize,
    pub(super) pending: Vec<usize>,
}

pub(super) struct WatchSlot {
    pub(super) end: usize,
    pub(super) through: usize,
    pub(super) state: WatchState,
}

#[derive(Clone, Copy)]
pub(super) struct WatchState {
    pub(super) last: Option<(Phase, bool)>,
    pub(super) next: Option<(Phase, bool)>,
}

impl PhaseWatch {
    pub(super) fn id(&self, i: usize) -> &str {
        let start = if i == 0 { 0 } else { self.slots[i - 1].end };
        &self.names[start..self.slots[i].end]
    }

    pub(super) fn record(&mut self, id: &str, phase: Phase, doubted: bool) {
        let Some(id) = id.strip_prefix(&self.prefix) else { return };
        let index = if let Some(range) = &self.range {
            match &range.keys {
                WatchKeys::Decimal(seq) => seq.position(id),
                WatchKeys::Literal(keys) => keys.position(&self.names, range.len, id),
            }
            .filter(|&i| i < range.len)
        } else {
            watch_index(id, self.slots.len(), |i| self.id(i))
        };
        if let Some(i) = index {
            self.record_at(i, phase, doubted);
        }
    }

    pub(super) fn record_run(&mut self, id: &str, count: u16, phase: Phase, doubted: bool) {
        use std::fmt::Write;
        if count == 1 {
            return self.record(id, phase, doubted);
        }
        let (stem, first) = numbered_tail(id).unwrap();
        let digits = id.len() - stem.len();
        if !stem.starts_with(&self.prefix) && !self.prefix.starts_with(stem) {
            return;
        }
        if let Some(range) = &mut self.range
            && let WatchKeys::Decimal(seq) = &range.keys
            && matches!(seq.index, DecimalIndex::Direct)
            && seq.step > 0
            && seq.digits == digits
            && seq.suffix.is_empty()
            && stem.strip_prefix(&self.prefix) == Some(seq.stem.as_str())
        {
            let start = i64::from(first) - seq.first;
            let bound = |delta: i64| (delta.max(0) as u64).div_ceil(seq.step as u64) as usize;
            let mut i = bound(start);
            let end = bound(start + i64::from(count)).min(range.len);
            while i < end {
                range.ensure_page(i, range.len, true);
                let index = i / WATCH_PAGE;
                let page = &mut range.pages[index - range.offset];
                let limit = ((index + 1) * WATCH_PAGE).min(range.len);
                if i.is_multiple_of(WATCH_PAGE)
                    && limit <= end
                    && let WatchPage::Same(last) = *page
                {
                    *page = WatchPage::UniformEdit(WatchState { last, next: Some((phase, doubted)) });
                    self.pending.push(index);
                    i = limit;
                    continue;
                }
                while i < end.min(limit) {
                    if page.record(i % WATCH_PAGE, phase, doubted, range.high.get(index)) {
                        self.pending.push(index);
                    }
                    i += 1;
                }
            }
            return;
        }
        let width = self.range.as_ref().map_or(self.slots.len(), |r| r.len);
        if width < usize::from(count) {
            let mut key = self.prefix.clone();
            let mut inverse = Vec::new();
            for i in 0..width {
                key.truncate(self.prefix.len());
                self.append_id(&mut key, i, &mut inverse);
                if key.len() == id.len()
                    && let Some((prefix, n)) = numbered_tail(&key)
                    && prefix == stem
                    && (first..first + u32::from(count)).contains(&n)
                {
                    self.record_at(i, phase, doubted);
                }
            }
            return;
        }
        let mut key = id.to_owned();
        for n in first..first + u32::from(count) {
            key.truncate(stem.len());
            write!(key, "{n:0digits$}").unwrap();
            self.record(&key, phase, doubted);
        }
    }

    fn record_at(&mut self, i: usize, phase: Phase, doubted: bool) {
        if let Some(range) = &mut self.range {
            range.ensure_page(i, range.len, true);
            let page = &mut range.pages[i / WATCH_PAGE - range.offset];
            if page.record(i % WATCH_PAGE, phase, doubted, range.high.get(i / WATCH_PAGE)) {
                self.pending.push(i / WATCH_PAGE);
            }
            return;
        }
        let slot = &mut self.slots[i].state;
        if slot.next.is_none() {
            self.pending.push(i);
        }
        slot.next = Some((phase, doubted));
    }

    /// What the reader was told of the claim at this place.
    pub(super) fn told(&self, i: usize) -> WatchedPhase {
        let Some(range) = &self.range else { return self.slots[i].state.last };
        let page = (i / WATCH_PAGE).checked_sub(range.offset).and_then(|page| range.pages.get(page));
        page.map_or(range.base, |page| page.get(i % WATCH_PAGE, range.high.get(i / WATCH_PAGE)))
    }

    fn forget_news(&mut self) {
        let Some(range) = &mut self.range else {
            self.pending.drain(..).for_each(|i| self.slots[i].state.next = None);
            return;
        };
        let (pages, offset) = (&mut range.pages, range.offset);
        self.pending.retain(|&i| {
            let page = &mut pages[i - offset];
            match std::mem::replace(page, WatchPage::Same(None)) {
                WatchPage::Few { original, .. } => *page = *original,
                WatchPage::UniformEdit(state) => *page = WatchPage::Same(state.last),
                WatchPage::Dirty(mut rows) => {
                    rows.iter_mut().for_each(|state| state.next = None);
                    *page = WatchPage::Dirty(rows);
                    return true;
                }
                _ => unreachable!("only an edited page is pending"),
            }
            false
        });
    }

    /// The news is what `ledger` says now where it differs from what the reader was told.
    pub(super) fn resume(&mut self, ledger: &Ledger) {
        self.forget_news();
        let mut id = self.prefix.clone();
        let mut inverse = Vec::new();
        let mut read = ledger.phase_views();
        for i in 0..self.range.as_ref().map_or(self.slots.len(), |r| r.len) {
            id.truncate(self.prefix.len());
            self.append_id(&mut id, i, &mut inverse);
            if let Some((phase, doubt)) = read(&id)
                && self.told(i) != Some((phase, doubt))
            {
                self.record_at(i, phase, doubt);
            }
        }
    }
}

pub(super) enum WatchOrder<'a> {
    Wide(&'a [usize]),
    Packed(&'a [u16]),
}

impl PhaseWatch {
    fn append_id(&self, id: &mut String, i: usize, inverse: &mut Vec<u16>) {
        use std::fmt::Write;
        match self.range.as_ref().map(|r| &r.keys) {
            None => id.push_str(self.id(i)),
            Some(WatchKeys::Literal(keys)) => {
                id.push_str(keys.middle(&self.names, i));
                id.push_str(&keys.suffix);
            }
            Some(WatchKeys::Decimal(seq)) => {
                let n = seq.first + seq.step * seq.rank(i, inverse) as i64;
                write!(id, "{}{n:0digits$}{}", seq.stem, seq.suffix, digits = seq.digits).unwrap();
            }
        }
    }

    pub(super) fn sorted_ids(&self, indices: Vec<usize>, inverse: &mut Vec<u16>, prefix: &str) -> Vec<String> {
        let mut ids: Vec<_> = indices
            .into_iter()
            .map(|i| {
                let mut id = String::with_capacity(prefix.len() + 16);
                id.push_str(prefix);
                self.append_id(&mut id, i, inverse);
                id
            })
            .collect();
        ids.sort_unstable();
        ids
    }

    pub(super) fn has_changes(&self) -> bool {
        let changed = |state: &WatchState| {
            state.next.is_some_and(|(phase, doubt)| {
                state.last.is_none_or(|(old, flag)| phase.label(doubt) != old.label(flag))
            })
        };
        self.pending.iter().any(|&i| {
            let Some(range) = &self.range else { return changed(&self.slots[i].state) };
            match &range.pages[i - range.offset] {
                WatchPage::UniformEdit(state) => changed(state),
                WatchPage::Dirty(rows) => rows.iter().any(changed),
                WatchPage::Few { original, edits, count } => edits[..*count as usize].iter().any(|&(offset, next)| {
                    changed(&WatchState { last: original.get(offset as usize, range.high.get(i)), next: Some(next) })
                }),
                _ => unreachable!(),
            }
        })
    }

    pub(super) fn advance(
        &mut self,
        revision: &str,
        mut emit: impl FnMut(&'static str, WatchOrder<'_>, std::ops::Range<usize>, usize),
    ) {
        let mut changed = false;
        let paged = self.range.is_some();
        let mut apply =
            |index: usize, mut range: std::ops::Range<usize>, slot: &mut WatchState, literal: Option<&WatchNames>| {
                let Some((phase, doubt)) = slot.next.take() else { return };
                let label = phase.label(doubt);
                let old = slot.last.map_or("missing", |(p, flag)| p.label(flag));
                if old == label {
                    return;
                }
                slot.last = Some((phase, doubt));
                changed = true;
                let order = if let Some(keys) = literal {
                    if !keys.through.is_empty() {
                        let rank = range.start;
                        let start = if rank == 0 { 0 } else { keys.through[rank - 1] as usize };
                        range = start..keys.through[rank] as usize;
                    }
                    WatchOrder::Packed(&keys.positions)
                } else {
                    WatchOrder::Wide(&self.order)
                };
                let n = range.len() * self.copies;
                if paged && literal.is_none() && range.len() > 1 {
                    for i in range {
                        emit(label, WatchOrder::Wide(&[]), i..i + 1, i);
                    }
                } else {
                    emit(label, order, range, index);
                }
                let previous = self.counts.get_mut(old).unwrap();
                *previous -= n;
                if *previous == 0 {
                    self.counts.remove(old);
                }
                *self.counts.entry(label).or_default() += n;
            };
        let pending = std::mem::take(&mut self.pending);
        if let Some(range) = &mut self.range {
            let total = range.len.div_ceil(WATCH_PAGE);
            let literal = match &range.keys {
                WatchKeys::Literal(keys) => Some(keys),
                WatchKeys::Decimal(_) => None,
            };
            let dense = pending.len() >= total.div_ceil(8);
            let shared_pages = dense.then_some(total);
            for i in pending {
                let start = i * WATCH_PAGE;
                let len = (range.len - start).min(WATCH_PAGE);
                let page = &mut range.pages[i - range.offset];
                let mut rows = match std::mem::replace(page, WatchPage::Same(None)) {
                    WatchPage::Few { original, edits, count } => {
                        *page = *original;
                        for &(index, next) in &edits[..count as usize] {
                            let offset = index as usize;
                            let mut state = WatchState { last: page.get(offset, range.high.get(i)), next: Some(next) };
                            let input = start + offset;
                            apply(input, input..input + 1, &mut state, literal);
                            page.push(input, state.last, &mut range.high, shared_pages);
                        }
                        if len <= edits.len() {
                            let first = page.get(0, range.high.get(i));
                            if (1..len).all(|j| page.get(j, range.high.get(i)) == first) {
                                *page = WatchPage::Same(first);
                            }
                        }
                        continue;
                    }
                    WatchPage::UniformEdit(mut state) => {
                        apply(start, start..start + len, &mut state, None);
                        *page = WatchPage::Same(state.last);
                        continue;
                    }
                    WatchPage::Dirty(rows) => rows,
                    _ => unreachable!(),
                };
                for (offset, state) in rows[..len].iter_mut().enumerate() {
                    if state.next.is_some() {
                        let input = start + offset;
                        apply(input, input..input + 1, state, literal);
                    }
                    if offset == 0 {
                        *page = WatchPage::Same(state.last);
                    } else {
                        page.push(start + offset, state.last, &mut range.high, shared_pages);
                    }
                }
            }
            if dense
                && let Some(WatchPage::Same(first)) = range.pages.first()
                && (range.pages.len() == total || *first == range.base)
                && range.pages.iter().all(|p| matches!(p, WatchPage::Same(v) if v == first))
            {
                range.base = *first;
                range.pages = Vec::new();
                range.high = Vec::new();
            }
        } else {
            for i in pending {
                let start = if i == 0 { 0 } else { self.slots[i - 1].through };
                let slot = &mut self.slots[i];
                apply(i, start..slot.through, &mut slot.state, None);
            }
        }
        if changed {
            self.initial_revision_len = None;
            self.token = check::hash(format!("{}:{revision}", self.token).as_bytes());
        }
    }
}
