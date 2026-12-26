use super::*;

pub(super) struct WatchRange {
    pub(super) stem: String,
    pub(super) suffix: String,
    pub(super) digits: usize,
    pub(super) first: i64,
    pub(super) step: i64,
    pub(super) index: DecimalIndex,
}

pub(super) enum DecimalIndex {
    Direct,
    Permutation(Box<[u16]>),
    Sparse(Box<[u32]>),
}

pub(super) enum WatchKeys {
    Decimal(WatchRange),
    Literal(WatchNames),
}

#[derive(Default)]
pub(super) struct WatchNames {
    pub(super) suffix: String,
    stride: usize,
    pub(super) ends: Vec<u32>,
    pub(super) positions: Vec<u16>,
    pub(super) through: Vec<u16>,
}

impl WatchNames {
    pub(super) fn pack(
        &mut self,
        ids: &[&str],
        order: &[usize],
        count: usize,
        bytes: usize,
        prefix: &mut String,
    ) -> String {
        let key = |rank: usize| {
            let i = if self.through.is_empty() || rank == 0 { rank } else { self.through[rank - 1] as usize };
            ids[if order.is_empty() { i } else { order[i] }]
        };
        let first = key(0);
        let mut head = first.len();
        let mut tail = first.len();
        let fixed = key(count - 1).len() == first.len();
        for i in 1..count {
            let id = key(i);
            if head == 0 && tail == 0 {
                break;
            }
            if !id.as_bytes().starts_with(&first.as_bytes()[..head]) {
                head = first.bytes().zip(id.bytes()).take_while(|(a, b)| a == b).count().min(head);
            }
            if !id.as_bytes().ends_with(&first.as_bytes()[first.len() - tail..]) {
                tail = first.bytes().rev().zip(id.bytes().rev()).take_while(|(a, b)| a == b).count().min(tail);
            }
        }
        head = first.floor_char_boundary(head);
        tail = first.len() - first.ceil_char_boundary(first.len() - tail.min(first.len() - head));
        prefix.push_str(&first[..head]);
        self.suffix = first[first.len() - tail..].to_owned();
        let mut names = String::with_capacity(bytes - count * (head + tail));
        if fixed {
            self.stride = first.len() - head - tail;
        } else {
            self.ends.reserve_exact(count);
        }
        self.positions = order.iter().map(|&i| i as u16).collect();
        for i in 0..count {
            let id = key(i);
            names.push_str(&id[head..id.len() - tail]);
            if !fixed {
                self.ends.push(names.len() as u32);
            }
        }
        names
    }

    pub(super) fn middle<'a>(&self, names: &'a str, i: usize) -> &'a str {
        if self.ends.is_empty() {
            &names[i * self.stride..(i + 1) * self.stride]
        } else {
            let start = if i == 0 { 0 } else { self.ends[i - 1] as usize };
            &names[start..self.ends[i] as usize]
        }
    }

    pub(super) fn position(&self, names: &str, count: usize, id: &str) -> Option<usize> {
        let id = id.strip_suffix(&self.suffix)?;
        if self.ends.is_empty() && id.len() != self.stride {
            return None;
        }
        watch_index(id, count, |i| self.middle(names, i))
    }
}

impl WatchRange {
    pub(super) fn numbered(
        prefix: &str,
        digits: usize,
        mut numbers: std::iter::StepBy<std::ops::Range<u32>>,
    ) -> Option<Self> {
        let first = numbers.next()?;
        let step = numbers.next().map_or(1, |n| n - first);
        Some(Self {
            stem: prefix.into(),
            suffix: String::new(),
            digits,
            first: first.into(),
            step: step.into(),
            index: DecimalIndex::Direct,
        })
    }

    pub(super) fn rank(&self, i: usize, inverse: &mut Vec<u16>) -> usize {
        let positions = match &self.index {
            DecimalIndex::Direct => return i,
            DecimalIndex::Sparse(values) => return (values[i] - values[0]) as usize,
            DecimalIndex::Permutation(positions) => positions,
        };
        if inverse.is_empty() {
            inverse.resize(positions.len(), 0);
            for (rank, &position) in positions.iter().enumerate() {
                inverse[position as usize] = rank as u16;
            }
        }
        inverse[i] as usize
    }

    pub(super) fn detect(ids: &[&str]) -> Option<Self> {
        if ids.len() < WATCH_PAGE {
            return None;
        }
        let numbered = ids[0].trim_end_matches(|ch: char| !ch.is_ascii_digit());
        if numbered.is_empty() {
            return None;
        }
        let suffix = &ids[0][numbered.len()..];
        let stem = numbered.trim_end_matches(|ch: char| ch.is_ascii_digit());
        let fixed = stem.len() + suffix.len();
        let digits = ids[0].len().min(ids.last()?.len()).checked_sub(fixed)?;
        let first = numbered[stem.len()..].parse::<i64>().ok()?;
        let step = ids[1].strip_prefix(stem)?.strip_suffix(suffix)?.parse::<i64>().ok()?.checked_sub(first)?;
        if step == 0 || digits == 0 {
            return None;
        }
        let mut range =
            Self { stem: stem.into(), suffix: suffix.into(), digits, first, step, index: DecimalIndex::Direct };
        if ids.iter().enumerate().all(|(i, id)| range.position(id) == Some(i)) {
            return Some(range);
        }
        if ids.len() > u16::MAX as usize {
            return None;
        }
        range.digits = ids.iter().map(|s| s.len()).min()?.checked_sub(fixed)?;
        if range.digits == 0 {
            return None;
        }
        let mut low = first;
        let mut high = first;
        for id in ids {
            let n = range.number(id)?;
            low = low.min(n);
            high = high.max(n);
            if high - low >= ids.len() as i64 {
                return None;
            }
        }
        if high - low != ids.len() as i64 - 1 {
            return None;
        }
        let mut positions = vec![u16::MAX; ids.len()];
        for (i, id) in ids.iter().enumerate() {
            let slot = &mut positions[(range.number(id)? - low) as usize];
            if *slot != u16::MAX {
                return None;
            }
            *slot = i as u16;
        }
        range.first = low;
        range.step = 1;
        range.index = DecimalIndex::Permutation(positions.into_boxed_slice());
        Some(range)
    }

    pub(super) fn number(&self, id: &str) -> Option<i64> {
        let digits = id.strip_prefix(&self.stem)?;
        let digits = if self.suffix.is_empty() { digits } else { digits.strip_suffix(&self.suffix)? };
        if digits.len() < self.digits
            || (digits.len() > self.digits && digits.starts_with('0'))
            || !digits.as_bytes().first()?.is_ascii_digit()
        {
            return None;
        }
        digits.parse().ok()
    }

    pub(super) fn position(&self, id: &str) -> Option<usize> {
        let number = self.number(id)?;
        let delta = number - self.first;
        match &self.index {
            DecimalIndex::Direct => {}
            DecimalIndex::Sparse(values) => return values.binary_search(&u32::try_from(number).ok()?).ok(),
            DecimalIndex::Permutation(positions) => {
                return positions.get(usize::try_from(delta).ok()?).map(|&p| usize::from(p));
            }
        }
        if delta % self.step != 0 {
            return None;
        }
        usize::try_from(delta / self.step).ok()
    }
}

pub(super) fn watch_key(id: &str) -> (usize, &str) {
    (id.len(), id)
}

pub(super) fn watch_index<'a>(id: &str, mut hi: usize, name: impl Fn(usize) -> &'a str) -> Option<usize> {
    let mut lo = 0;
    while lo < hi {
        let i = lo + (hi - lo) / 2;
        match watch_key(name(i)).cmp(&watch_key(id)) {
            std::cmp::Ordering::Less => lo = i + 1,
            std::cmp::Ordering::Greater => hi = i,
            std::cmp::Ordering::Equal => return Some(i),
        }
    }
    None
}

pub(super) fn watch_period(ids: &[&str]) -> usize {
    let mut width = ids.len();
    let mut remaining = width;
    let mut factor = 2;
    while remaining > 1 {
        if factor > remaining / factor {
            factor = remaining;
        }
        while remaining.is_multiple_of(factor) {
            remaining /= factor;
            let step = width / factor;
            if ids[..width - step] != ids[step..width] {
                while remaining.is_multiple_of(factor) {
                    remaining /= factor;
                }
                break;
            }
            width = step;
        }
        factor += 1;
    }
    width
}

pub(super) fn watch_order(ids: &[&str]) -> Vec<usize> {
    if ids.is_sorted_by(|a, b| watch_key(a) <= watch_key(b)) {
        return Vec::new();
    }
    let mut order: Vec<_> = (0..ids.len()).collect();
    #[cfg(target_pointer_width = "64")]
    if ids.len() <= u32::MAX as usize
        && ids[0].len() >= 4
        && ids[ids.len() - 1].len() == ids[0].len()
        && ids[0].as_bytes()[..4] != ids[ids.len() - 1].as_bytes()[..4]
        && ids.iter().all(|id| id.len() == ids[0].len())
    {
        for (i, key) in order.iter_mut().enumerate() {
            let head = u32::from_be_bytes(ids[i].as_bytes()[..4].try_into().unwrap());
            *key |= (head as usize) << 32;
        }
        order.sort_unstable_by_key(|key| *key >> 32);
        for group in order.chunk_by_mut(|a, b| *a >> 32 == *b >> 32) {
            for i in &mut *group {
                *i &= u32::MAX as usize;
            }
            group.sort_unstable_by_key(|&i| ids[i]);
        }
        return order;
    }
    order.sort_unstable_by_key(|&i| watch_key(ids[i]));
    order
}

pub(super) fn numbered_tail(id: &str) -> Option<(&str, u32)> {
    let stem = id.trim_end_matches(|c: char| c.is_ascii_digit());
    let digits = &id[stem.len()..];
    if !(1..=9).contains(&digits.len()) {
        return None;
    }
    Some((stem, digits.parse().ok()?))
}
