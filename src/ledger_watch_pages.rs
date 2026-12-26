use super::*;

pub(super) const WATCH_PAGE: usize = 128;

pub(super) type WatchedPhase = Option<(Phase, bool)>;

#[derive(Clone)]
pub(super) enum WatchPage {
    Same(WatchedPhase),
    Pair { states: [WatchedPhase; 2], bits: [u64; 2] },
    Three { states: [WatchedPhase; 3], low: [u64; 2] },
    Four { states: [WatchedPhase; 4], codes: Box<[u64; 4]> },
    Mixed(Box<[WatchedPhase; WATCH_PAGE]>),
    Few { original: Box<WatchPage>, edits: [(u8, (Phase, bool)); 4], count: u8 },
    UniformEdit(WatchState),
    Dirty(Box<[WatchState; WATCH_PAGE]>),
}

impl WatchPage {
    pub(super) fn push(
        &mut self,
        i: usize,
        state: WatchedPhase,
        high: &mut Vec<[u64; 2]>,
        shared_pages: Option<usize>,
    ) {
        let page = i / WATCH_PAGE;
        let i = i % WATCH_PAGE;
        let bit = 1 << (i % 64);
        match self {
            Self::Same(first) if *first == state => {}
            Self::Same(first) => {
                let mut bits = [0; 2];
                bits[i / 64] = bit;
                *self = Self::Pair { states: [*first, state], bits };
            }
            Self::Pair { states, bits } if states[0] == state => bits[i / 64] &= !bit,
            Self::Pair { states, bits } if states[1] == state => bits[i / 64] |= bit,
            Self::Pair { states, bits } => {
                if high.is_empty() {
                    let Some(pages) = shared_pages else {
                        let mut codes = Box::new([bits[0], bits[1], 0, 0]);
                        codes[i / 64] &= !bit;
                        codes[2 + i / 64] = bit;
                        *self = Self::Four { states: [states[0], states[1], state, state], codes };
                        return;
                    };
                    high.resize(pages, [0; 2]);
                }
                high[page] = [0; 2];
                high[page][i / 64] = bit;
                bits[i / 64] &= !bit;
                *self = Self::Three { states: [states[0], states[1], state], low: *bits };
            }
            Self::Three { states, low } => {
                let upper = &mut high[page][i / 64];
                let lower = &mut low[i / 64];
                if state == states[0] {
                    *lower &= !bit;
                    *upper &= !bit;
                } else if state == states[1] {
                    *lower |= bit;
                    *upper &= !bit;
                } else if state == states[2] {
                    *lower &= !bit;
                    *upper |= bit;
                } else {
                    *lower |= bit;
                    *upper |= bit;
                    *self = Self::Four {
                        states: [states[0], states[1], states[2], state],
                        codes: Box::new([low[0], low[1], high[page][0], high[page][1]]),
                    };
                }
            }
            Self::Four { states, codes } => {
                let code = if let Some(code) = states.iter().position(|s| *s == state) {
                    code
                } else if states[2] == states[3] {
                    states[3] = state;
                    3
                } else {
                    let mut rows = Box::new(std::array::from_fn(|j| self.get(j, None)));
                    rows[i] = state;
                    *self = Self::Mixed(rows);
                    return;
                };
                let word = i / 64;
                codes[word] = (codes[word] & !bit) | if code & 1 != 0 { bit } else { 0 };
                codes[word + 2] = (codes[word + 2] & !bit) | if code & 2 != 0 { bit } else { 0 };
            }
            Self::Mixed(rows) => rows[i] = state,
            Self::Few { .. } | Self::UniformEdit(_) | Self::Dirty(_) => unreachable!(),
        }
    }

    pub(super) fn get(&self, i: usize, high: Option<&[u64; 2]>) -> WatchedPhase {
        match self {
            Self::Same(state) => *state,
            Self::Pair { states, bits } => states[((bits[i / 64] >> (i % 64)) & 1) as usize],
            Self::Three { states, low } => {
                let word = i / 64;
                let bit = i % 64;
                states[(((low[word] >> bit) & 1) | (((high.unwrap()[word] >> bit) & 1) << 1)) as usize]
            }
            Self::Four { states, codes } => {
                let bit = |plane| (codes[i / 64 + plane] >> (i % 64)) & 1u64;
                states[(bit(0) | bit(2) << 1) as usize]
            }
            Self::Mixed(rows) => rows[i],
            Self::Few { original, .. } => original.get(i, high),
            Self::UniformEdit(state) => state.last,
            Self::Dirty(rows) => rows[i].last,
        }
    }

    pub(super) fn record(&mut self, i: usize, phase: Phase, doubted: bool, high: Option<&[u64; 2]>) -> bool {
        let value = (phase, doubted);
        match self {
            Self::UniformEdit(state) => {
                if state.next != Some(value) {
                    let mut rows = Box::new([*state; WATCH_PAGE]);
                    rows[i].next = Some(value);
                    *self = Self::Dirty(rows);
                }
            }
            Self::Dirty(rows) => rows[i].next = Some(value),
            Self::Few { original, edits, count } => {
                let n = *count as usize;
                if let Some(entry) = edits[..n].iter_mut().find(|entry| entry.0 as usize == i) {
                    entry.1 = value;
                    return false;
                }
                if n < edits.len() {
                    edits[n] = (i as u8, value);
                    *count += 1;
                    return false;
                }
                let mut rows =
                    Box::new(std::array::from_fn(|j| WatchState { last: original.get(j, high), next: None }));
                for &(index, next) in edits.iter() {
                    rows[index as usize].next = Some(next);
                }
                rows[i].next = Some(value);
                *self = Self::Dirty(rows);
            }
            _ => {
                let original = Box::new(std::mem::replace(self, Self::Same(None)));
                *self = Self::Few { original, edits: [(i as u8, value); 4], count: 1 };
                return true;
            }
        }
        false
    }
}

pub(super) struct WatchPages {
    pub(super) keys: WatchKeys,
    pub(super) len: usize,
    pub(super) offset: usize,
    pub(super) base: WatchedPhase,
    pub(super) pages: Vec<WatchPage>,
    pub(super) high: Vec<[u64; 2]>,
}

impl WatchPages {
    pub(super) fn new(keys: WatchKeys, len: usize) -> Self {
        Self { keys, len, offset: 0, base: None, pages: Vec::new(), high: Vec::new() }
    }

    pub(super) fn ensure_page(&mut self, i: usize, width: usize, sparse: bool) {
        let index = i / WATCH_PAGE;
        if self.pages.is_empty() && sparse {
            self.offset = index;
            self.pages = vec![WatchPage::Same(self.base)];
        } else if index < self.offset || index - self.offset >= self.pages.len() {
            let mut pages = vec![WatchPage::Same(self.base); width.div_ceil(WATCH_PAGE)];
            if let Some(page) = self.pages.pop() {
                pages[self.offset] = page;
            }
            self.offset = 0;
            self.pages = pages;
        }
    }

    pub(super) fn push(&mut self, i: usize, width: usize, state: WatchedPhase) {
        if i == 0 {
            self.base = state;
        }
        if self.pages.is_empty() && state == self.base {
            return;
        }
        self.ensure_page(i, width, false);
        let page = &mut self.pages[i / WATCH_PAGE];
        if i.is_multiple_of(WATCH_PAGE) {
            *page = WatchPage::Same(state);
        } else {
            page.push(i, state, &mut self.high, Some(width.div_ceil(WATCH_PAGE)));
        }
    }
}
