use super::*;

impl Ledger {
    pub fn watch_prefixed_phases(
        &self,
        prefix: &str,
        ids: &[&str],
        revision: &str,
    ) -> (String, Vec<Option<&'static str>>) {
        let mut phases = Vec::with_capacity(ids.len());
        let token = Self::watch_token(prefix, ids, revision, 1);
        let watch = self.start_watch(prefix, ids, revision, 1, Some(&mut phases), token);
        let token = watch.token.clone();
        *self.watch.lock().unwrap() = Some(watch);
        (token, phases)
    }

    pub fn watch_phase_block(
        &self,
        prefix: &str,
        ids: &[&str],
        revision: &str,
        repeat: usize,
        mut phases: Option<&mut Vec<Option<&'static str>>>,
    ) -> Option<(String, BTreeMap<&'static str, usize>)> {
        if ids.is_empty()
            || repeat == 0
            || repeat > 32768 / ids.len()
            || (repeat > 1 && ids.iter().any(|id| prefix.len() + id.len() > lines::events::LONG_NAME))
        {
            return None;
        }
        if let Some(out) = &mut phases {
            out.clear();
        }
        Some(self.register_phases(prefix, ids, revision, repeat, phases))
    }

    pub fn watch_numbered_phases(
        &self,
        prefix: &str,
        digits: usize,
        numbers: std::iter::StepBy<std::ops::Range<u32>>,
        revision: &str,
        repeat: usize,
        emit: impl FnMut(Option<&'static str>),
    ) -> Option<(String, BTreeMap<&'static str, usize>)> {
        let width = numbers.len();
        let seq = WatchRange::numbered("", digits, numbers)?;
        self.watch_decimal(prefix, seq, width, revision, repeat, emit)
    }

    pub fn watch_sparse_phases(
        &self,
        prefix: &str,
        digits: usize,
        values: Vec<u32>,
        revision: &str,
        repeat: usize,
        emit: impl FnMut(Option<&'static str>),
    ) -> Option<(String, BTreeMap<&'static str, usize>)> {
        let width = values.len();
        if width > 32768 || !values.windows(2).all(|p| p[0] < p[1]) {
            return None;
        }
        let first = *values.first()?;
        let mut step = values.get(1).map_or(1, |n| n - first);
        let index = if values.windows(2).all(|p| p[1] - p[0] == step) {
            DecimalIndex::Direct
        } else {
            step = 1;
            DecimalIndex::Sparse(values.into_boxed_slice())
        };
        let seq = WatchRange {
            stem: String::new(),
            suffix: String::new(),
            digits,
            first: first.into(),
            step: step.into(),
            index,
        };
        self.watch_decimal(prefix, seq, width, revision, repeat, emit)
    }

    fn watch_decimal(
        &self,
        prefix: &str,
        seq: WatchRange,
        width: usize,
        revision: &str,
        repeat: usize,
        mut emit: impl FnMut(Option<&'static str>),
    ) -> Option<(String, BTreeMap<&'static str, usize>)> {
        use sha2::{Digest, Sha256};
        use std::fmt::Write;
        let digits = seq.digits;
        if width == 0 || repeat == 0 || repeat > 32768 / width || !(1..=9).contains(&digits) {
            return None;
        }
        let last = seq.first + seq.step * seq.rank(width - 1, &mut Vec::new()) as i64;
        if last > 999_999_999 || prefix.len() + digits.max(last.to_string().len()) > lines::events::LONG_NAME {
            return None;
        }
        let mut range = WatchPages::new(WatchKeys::Decimal(seq), width);
        let mut hash = Sha256::new();
        hash.update(revision);
        let mut counts = BTreeMap::new();
        let mut id = prefix.to_owned();
        let mut read = self.phase_views();
        let mut active = false;
        for copy in 0..repeat {
            for i in 0..width {
                let WatchKeys::Decimal(seq) = &range.keys else { unreachable!() };
                let n = match &seq.index {
                    DecimalIndex::Sparse(values) => values[i] as i64,
                    _ => seq.first + seq.step * i as i64,
                };
                id.truncate(prefix.len());
                write!(id, "{n:0digits$}").unwrap();
                hash.update((id.len() as u64).to_le_bytes());
                hash.update(id.as_bytes());
                if copy == 0 {
                    let last = read(&id);
                    let label = last.map(|(p, d)| p.label(d));
                    *counts.entry(label.unwrap_or("missing")).or_default() += repeat;
                    active |= last.is_none_or(|(p, _)| !p.is_over());
                    range.push(i, width, last);
                    emit(label);
                }
            }
        }
        let token = lines::to_hex(&hash.finalize());
        *self.watch.lock().unwrap() = Some(Box::new(PhaseWatch {
            initial_revision_len: Some(revision.len()),
            counts: counts.clone(),
            token: token.clone(),
            prefix: prefix.to_owned(),
            names: String::new(),
            slots: Vec::new(),
            range: active.then(|| Box::new(range)),
            order: Vec::new(),
            width,
            copies: repeat,
            pending: Vec::new(),
        }));
        Some((token, counts))
    }

    pub(super) fn watch_token(prefix: &str, ids: &[&str], revision: &str, repeat: usize) -> String {
        use sha2::{Digest, Sha256};
        let mut hash = Sha256::new();
        hash.update(revision);
        fn feed(prefix: &str, ids: &[&str], mut write: impl FnMut(&[u8])) {
            for id in ids {
                write(&((prefix.len() + id.len()) as u64).to_le_bytes());
                if !prefix.is_empty() {
                    write(prefix.as_bytes());
                }
                write(id.as_bytes());
            }
        }
        let bytes = || ids.iter().map(|id| 8 + prefix.len() + id.len()).sum::<usize>();
        if repeat >= 8
            && let size @ 1..=4096 = bytes()
        {
            let mut block = Vec::with_capacity(4096.min(size * repeat));
            feed(prefix, ids, |data| block.extend_from_slice(data));
            let batch = (4096 / size).min(repeat);
            while block.len() < batch * size {
                block.extend_from_within(..block.len().min(batch * size - block.len()));
            }
            for _ in 0..repeat / batch {
                hash.update(&block);
            }
            hash.update(&block[..repeat % batch * size]);
        } else {
            for _ in 0..repeat {
                feed(prefix, ids, |data| hash.update(data));
            }
        }
        lines::to_hex(&hash.finalize())
    }

    fn register_phases(
        &self,
        prefix: &str,
        ids: &[&str],
        revision: &str,
        repeat: usize,
        phases: Option<&mut Vec<Option<&'static str>>>,
    ) -> (String, BTreeMap<&'static str, usize>) {
        let token = Self::watch_token(prefix, ids, revision, repeat);
        if phases.is_none()
            && let Some(watch) = self.watch.lock().unwrap().as_ref()
            && watch.initial_revision_len == Some(revision.len())
            && watch.pending.is_empty()
            && token == watch.token
        {
            return (token, watch.counts.clone());
        }
        let watch = self.start_watch(prefix, ids, revision, repeat, phases, token);
        let result = (watch.token.clone(), watch.counts.clone());
        *self.watch.lock().unwrap() = Some(watch);
        result
    }

    pub(super) fn start_watch(
        &self,
        prefix: &str,
        ids: &[&str],
        revision: &str,
        repeat: usize,
        mut phases: Option<&mut Vec<Option<&'static str>>>,
        token: String,
    ) -> Box<PhaseWatch> {
        let mut buffer = prefix.to_owned();
        let mut bytes = 0;
        let mut slots = Vec::new();
        let mut counts = BTreeMap::new();
        let width = watch_period(ids);
        let block_len = ids.len();
        let copies = block_len.checked_div(width).unwrap_or(1) * repeat;
        let ids = &ids[..width];
        let mut read_claim = self.phase_views();
        let mut range = WatchRange::detect(ids).map(|seq| WatchPages::new(WatchKeys::Decimal(seq), width));
        let mut active = false;
        let mut order = if range.is_some() { Vec::new() } else { watch_order(ids) };
        let literal = range.is_none()
            && (WATCH_PAGE..=u16::MAX as usize).contains(&width)
            && ids.iter().all(|id| id.len() <= u16::MAX as usize);
        if literal {
            range = Some(WatchPages::new(WatchKeys::Literal(WatchNames::default()), 0));
        }
        if let Some(out) = &mut phases {
            out.resize(ids.len(), None);
        }
        let mut read = 0;
        let mut through = 0;
        while read < ids.len() {
            let position = |i: usize| if order.is_empty() { i } else { order[i] };
            let id = ids[position(read)];
            let mut end = read + 1;
            while end < ids.len() && ids[position(end)] == id {
                end += 1;
            }
            let full = if prefix.is_empty() {
                id
            } else {
                buffer.truncate(prefix.len());
                buffer.push_str(id);
                buffer.as_str()
            };
            let last = read_claim(full);
            let label = last.map(|(phase, doubt)| phase.label(doubt));
            *counts.entry(label.unwrap_or("missing")).or_default() += (end - read) * copies;
            if let Some(out) = &mut phases {
                for i in read..end {
                    out[position(i)] = label;
                }
            }
            let state = WatchState { last, next: None };
            let live = last.is_none_or(|(phase, _)| !phase.is_over());
            if !literal && let Some(range) = &mut range {
                active |= live;
                range.push(read, width, last);
            } else if live {
                if through != read {
                    if order.is_empty() {
                        order.extend(0..ids.len());
                    }
                    order.copy_within(read..end, through);
                }
                through += end - read;
                bytes += id.len();
                if let Some(pages) = &mut range {
                    active = true;
                    let WatchKeys::Literal(keys) = &mut pages.keys else { unreachable!() };
                    if end - read > 1 && keys.through.is_empty() {
                        keys.through.extend(1..=pages.len as u16);
                    }
                    if end - read > 1 || !keys.through.is_empty() {
                        keys.through.push(through as u16);
                    }
                    pages.push(pages.len, width, last);
                    pages.len += 1;
                } else {
                    slots.push(WatchSlot { end: bytes, through, state });
                }
            }
            read = end;
        }
        if let Some(out) = phases {
            while out.len() < block_len {
                out.extend_from_within(..out.len().min(block_len - out.len()));
            }
        }
        order.truncate(through);
        let mut prefix = prefix.to_owned();
        let names = if literal && active {
            let pages = range.as_mut().unwrap();
            let WatchKeys::Literal(keys) = &mut pages.keys else { unreachable!() };
            let packed = keys.pack(ids, &order, pages.len, bytes, &mut prefix);
            order = Vec::new();
            packed
        } else {
            let mut names = String::with_capacity(bytes);
            for slot in &slots {
                let i = slot.through - 1;
                names.push_str(ids[if order.is_empty() { i } else { order[i] }]);
            }
            order.shrink_to_fit();
            names
        };
        Box::new(PhaseWatch {
            initial_revision_len: Some(revision.len()),
            range: range.filter(|_| active).map(Box::new),
            counts,
            prefix,
            token,
            names,
            slots,
            order,
            width,
            copies,
            pending: Vec::new(),
        })
    }
}
