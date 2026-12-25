use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::hash::{BuildHasher, RandomState};

use lines::events::{self, By, Event};
use lines::{Log, Map, Name, Part, Prior, Signer, Text, Whole, name};
use serde::{Deserialize, Serialize};

use crate::check;
use crate::fund::{Fund, Funded};
use crate::pool::{DemandGroup, Pool, Shared};
use crate::rule::{Rules, Work};
use crate::rules::{BOND_MULTIPLE, FEE_PERCENT, JUDGE_WINDOW, WINDOW};

pub struct ExactMatch {
    pub source: Name,
    pub id: Name,
    pub earned: u64,
    pub amount: u64,
    pub scanned: usize,
}

type RankedMatch = (std::cmp::Reverse<u64>, (usize, Name, Name, u64));

pub struct ExactMatches(std::vec::IntoIter<RankedMatch>);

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

#[derive(Debug, Default, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct Purse {
    pub free: u64,
    pub earned: u64,
}

impl Purse {
    pub fn sum(self) -> u64 {
        self.free + self.earned
    }

    /// Nothing if it is more than a ledger can count, at which the ledger itself stops.
    pub(crate) fn plus(self, other: Purse) -> Option<Purse> {
        Some(Purse { free: self.free.checked_add(other.free)?, earned: self.earned.checked_add(other.earned)? })
    }

    pub fn split_fee(mut self) -> (Purse, Purse) {
        let charge = self.take(fee(self.sum())).unwrap_or_default();
        (charge, self)
    }

    pub(crate) fn take(&mut self, amount: u64) -> Option<Purse> {
        let free = amount.min(self.free);
        let part = Purse { free, earned: amount - free };
        *self = Purse { free: self.free - free, earned: self.earned.checked_sub(part.earned)? };
        Some(part)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Place {
    Person(Name),
    Reward(Name),
    Bond(Name),
    Stake(Name),
    Fees,
    Expired,
    Withdrawn,
}

#[derive(Debug, Default, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub enum Phase {
    #[default]
    Offered,
    Cancelled,
    Ignored,
    Open,
    Disputed,
    Paid,
    Refuted,
    Lapsed,
    Given,
    Funding,
}

impl Phase {
    const ALL: [Self; 10] = [
        Self::Offered,
        Self::Cancelled,
        Self::Ignored,
        Self::Open,
        Self::Disputed,
        Self::Paid,
        Self::Refuted,
        Self::Lapsed,
        Self::Given,
        Self::Funding,
    ];

    fn bucket(self, doubted: bool) -> usize {
        if self == Self::Disputed && doubted { Self::ALL.len() } else { self as usize }
    }

    pub fn is_over(self) -> bool {
        !matches!(self, Phase::Offered | Phase::Funding | Phase::Open | Phase::Disputed)
    }
}

#[derive(Debug, Default, Clone, PartialEq, Serialize, Deserialize)]
pub struct Claim<N = Name> {
    pub phase: Phase,
    pub is_doubted: bool,
    pub by: N,
    pub payer: N,
    pub amount: u64,
    pub paid_free: u32,
    pub disputed_by: N,
    pub judged_by: N,
    pub reward: Purse,
    pub bond: Purse,
    pub stake: Purse,
    pub proof: N,
    pub content: Option<u64>,
    pub offered: u64,
    pub since: u64,
}

impl Claim {
    fn borrowed(&self) -> Claim<&str> {
        Claim {
            by: &self.by,
            payer: &self.payer,
            amount: self.amount,
            paid_free: self.paid_free,
            disputed_by: &self.disputed_by,
            judged_by: &self.judged_by,
            is_doubted: self.is_doubted,
            reward: self.reward,
            bond: self.bond,
            stake: self.stake,
            proof: &self.proof,
            phase: self.phase,
            content: self.content,
            offered: self.offered,
            since: self.since,
        }
    }
}

#[derive(Default, Clone, Serialize, Deserialize)]
struct Purchases {
    jobs: u64,
    gross: u64,
    last: Option<u64>,
}

impl Purchases {
    fn record(&mut self, claim: &Claim) {
        if claim.phase == Phase::Paid {
            self.payment(claim.amount, claim.since);
        }
    }

    fn payment(&mut self, amount: u64, day: u64) {
        if amount > 0 {
            self.jobs += 1;
            self.gross += amount;
            self.last = self.last.max(Some(day));
        }
    }
}

pub type Activity = (u64, u64, Option<u64>, u64, u64);

struct ActivityWatch {
    token: String,
    names: String,
    slots: Vec<ActivitySlot>,
    order: Vec<usize>,
    width: usize,
    len: usize,
    pending: Vec<usize>,
}

struct ActivitySlot {
    end: usize,
    through: usize,
    last: Activity,
    pending: bool,
}

impl ActivityWatch {
    fn payer(&self, i: usize) -> &str {
        let start = if i == 0 { 0 } else { self.slots[i - 1].end };
        &self.names[start..self.slots[i].end]
    }

    fn mark(&mut self, who: &str) {
        if let Some(i) = watch_index(who, self.slots.len(), |i| self.payer(i))
            && !self.slots[i].pending
        {
            self.pending.push(i);
            self.slots[i].pending = true;
        }
    }
}

impl Ledger {
    pub fn activity(&self, payer: &str) -> Activity {
        let totals = self.purchase_totals(payer);
        let purse = self.people.get(payer).unwrap_or_default();
        (totals.jobs, totals.gross, totals.last, purse.free, purse.earned)
    }

    pub fn watch_activity(&self, payers: &[&str], revision: &str) -> (String, Vec<Activity>) {
        use sha2::{Digest, Sha256};
        let mut hash = Sha256::new();
        hash.update(b"activity:");
        hash.update((revision.len() as u64).to_le_bytes());
        hash.update(revision);
        for &payer in payers {
            hash.update((payer.len() as u64).to_le_bytes());
            hash.update(payer);
        }
        let len = payers.len();
        let width = watch_period(payers);
        let block = &payers[..width];
        let order = watch_order(block);
        let position = |i: usize| if order.is_empty() { i } else { order[i] };
        let mut rows = vec![Activity::default(); len];
        let (mut count, mut bytes) = (0, 0);
        for i in 0..width {
            let payer = block[position(i)];
            if i == 0 || payer != block[position(i - 1)] {
                count += 1;
                bytes += payer.len();
            }
        }
        let mut names = String::with_capacity(bytes);
        let mut slots = Vec::with_capacity(count);
        let mut i = 0;
        while i < width {
            let payer = block[position(i)];
            names.push_str(payer);
            let last = self.activity(payer);
            while i < width && block[position(i)] == payer {
                rows[position(i)] = last;
                i += 1;
            }
            slots.push(ActivitySlot { end: names.len(), through: i, last, pending: false });
        }
        if width < len {
            let (first, rest) = rows.split_at_mut(width);
            for copy in rest.chunks_exact_mut(width) {
                copy.copy_from_slice(first);
            }
        }
        let token = lines::to_hex(&hash.finalize());
        *self.activity_watch.lock().unwrap() = Some(Box::new(ActivityWatch {
            token: token.clone(),
            names,
            slots,
            order,
            width,
            len,
            pending: Vec::new(),
        }));
        (token, rows)
    }

    fn mark_activity(&mut self, who: &str) {
        if let Some(watch) = self.activity_watch.get_mut().unwrap() {
            watch.mark(who);
        }
        self.sessions.get_mut().unwrap().push(who, WatchEdit::Activity);
    }

    pub fn activity_changes(&self, token: &str, revision: &str) -> Option<(String, Vec<(usize, Activity)>)> {
        let mut guard = self.activity_watch.lock().unwrap();
        let watch = guard.as_mut().filter(|w| w.token == token)?;
        let mut changes = Vec::new();
        while let Some(i) = watch.pending.pop() {
            let row = self.activity(watch.payer(i));
            let start = if i == 0 { 0 } else { watch.slots[i - 1].through };
            let slot = &mut watch.slots[i];
            slot.pending = false;
            if row != slot.last {
                slot.last = row;
                for j in start..slot.through {
                    let pos = if watch.order.is_empty() { j } else { watch.order[j] };
                    changes.extend((pos..watch.len).step_by(watch.width).map(|k| (k, row)));
                }
            }
        }
        if !changes.is_empty() {
            changes.sort_unstable_by_key(|x| x.0);
            watch.token = check::hash(format!("{}:{revision}", watch.token).as_bytes());
        }
        Some((watch.token.clone(), changes))
    }
}

pub struct PhaseDelta {
    pub watch: String,
    pub changes: BTreeMap<&'static str, Vec<usize>>,
    pub counts: Option<BTreeMap<&'static str, usize>>,
    pub width: usize,
    pub copies: usize,
}

pub struct PhaseIdDelta<T = Vec<String>> {
    pub watch: String,
    pub changes: BTreeMap<&'static str, T>,
    pub counts: Option<BTreeMap<&'static str, usize>>,
}

pub enum PhaseIds {
    Names { prefix: String, tails: Vec<String> },
    Numbers { prefix: String, first: String, step: i64, ranks: Vec<usize> },
}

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

struct PhaseWatch {
    initial_revision_len: Option<usize>,
    counts: BTreeMap<&'static str, usize>,
    token: String,
    prefix: String,
    names: String,
    slots: Vec<WatchSlot>,
    range: Option<Box<WatchPages>>,
    order: Vec<usize>,
    width: usize,
    copies: usize,
    pending: Vec<usize>,
}

struct WatchSlot {
    end: usize,
    through: usize,
    state: WatchState,
}

#[derive(Clone, Copy)]
struct WatchState {
    last: Option<(Phase, bool)>,
    next: Option<(Phase, bool)>,
}

const WATCH_PAGE: usize = 128;

type WatchedPhase = Option<(Phase, bool)>;

#[derive(Clone)]
enum WatchPage {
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
    fn push(&mut self, i: usize, state: WatchedPhase, high: &mut Vec<[u64; 2]>, shared_pages: Option<usize>) {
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

    fn get(&self, i: usize, high: Option<&[u64; 2]>) -> WatchedPhase {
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

    fn record(&mut self, i: usize, phase: Phase, doubted: bool, high: Option<&[u64; 2]>) -> bool {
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

struct WatchRange {
    stem: String,
    suffix: String,
    digits: usize,
    first: i64,
    step: i64,
    index: DecimalIndex,
}

enum DecimalIndex {
    Direct,
    Permutation(Box<[u16]>),
    Sparse(Box<[u32]>),
}

enum WatchKeys {
    Decimal(WatchRange),
    Literal(WatchNames),
}

#[derive(Default)]
struct WatchNames {
    suffix: String,
    stride: usize,
    ends: Vec<u32>,
    positions: Vec<u16>,
    through: Vec<u16>,
}

impl WatchNames {
    fn pack(&mut self, ids: &[&str], order: &[usize], count: usize, bytes: usize, prefix: &mut String) -> String {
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

    fn middle<'a>(&self, names: &'a str, i: usize) -> &'a str {
        if self.ends.is_empty() {
            &names[i * self.stride..(i + 1) * self.stride]
        } else {
            let start = if i == 0 { 0 } else { self.ends[i - 1] as usize };
            &names[start..self.ends[i] as usize]
        }
    }

    fn position(&self, names: &str, count: usize, id: &str) -> Option<usize> {
        let id = id.strip_suffix(&self.suffix)?;
        if self.ends.is_empty() && id.len() != self.stride {
            return None;
        }
        watch_index(id, count, |i| self.middle(names, i))
    }
}

struct WatchPages {
    keys: WatchKeys,
    len: usize,
    offset: usize,
    base: WatchedPhase,
    pages: Vec<WatchPage>,
    high: Vec<[u64; 2]>,
}

pub struct ClaimMarker(std::sync::Arc<()>);

struct TrackedClaims {
    marker: ClaimMarker,
    range: WatchRange,
    count: usize,
    runs: Vec<ClaimRun>,
    scattered: Option<Box<ScatteredClaims>>,
}

struct ScatteredClaims {
    codes: ClaimCodes,
    priors: Vec<Option<(Phase, Name)>>,
}

enum ClaimCodes {
    Single(Vec<u64>),
    Mixed(Box<[u8]>),
}

fn marked(words: &[u64]) -> impl Iterator<Item = usize> + '_ {
    words.iter().enumerate().flat_map(|(i, &word)| {
        let mut bits = word;
        std::iter::from_fn(move || {
            if bits == 0 {
                return None;
            }
            let offset = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            Some(i * 64 + offset)
        })
    })
}

impl ScatteredClaims {
    fn contains(&self, i: usize) -> bool {
        match &self.codes {
            ClaimCodes::Single(words) => words.get(i / 64).is_some_and(|w| w & (1 << (i % 64)) != 0),
            ClaimCodes::Mixed(bytes) => bytes[i] != 0,
        }
    }

    fn mark(&mut self, count: usize, range: std::ops::Range<usize>, code: u8) {
        if let ClaimCodes::Single(words) = &mut self.codes {
            if code == 1 {
                let len = range.end.div_ceil(64);
                if words.len() < len {
                    words.resize(len.next_power_of_two(), 0);
                }
                for i in range {
                    words[i / 64] |= 1 << (i % 64);
                }
                return;
            }
            let mut bytes = vec![0; count].into_boxed_slice();
            for i in marked(words) {
                bytes[i] = 1;
            }
            self.codes = ClaimCodes::Mixed(bytes);
        }
        if let ClaimCodes::Mixed(bytes) = &mut self.codes {
            bytes[range].fill(code);
        }
    }

    fn code(&mut self, prior: Option<(Phase, Name)>) -> Option<u8> {
        if let Some(i) = self.priors.iter().position(|p| *p == prior) {
            return Some((i + 1) as u8);
        }
        if self.priors.len() == 64 {
            return None;
        }
        self.priors.push(prior);
        Some(self.priors.len() as u8)
    }

    fn from_runs(count: usize, runs: Vec<ClaimRun>) -> Self {
        let mut edits = Self { codes: ClaimCodes::Single(Vec::new()), priors: Vec::new() };
        for run in runs {
            let code = edits.code(run.prior).expect("at most 64 original runs");
            edits.mark(count, run.start as usize..run.end as usize, code);
        }
        edits
    }
}

struct ClaimRun {
    start: u32,
    end: u32,
    prior: Option<(Phase, Name)>,
}

impl Ledger {
    pub fn track_claims(
        &self,
        prefix: &str,
        digits: usize,
        numbers: std::iter::StepBy<std::ops::Range<u32>>,
    ) -> Option<ClaimMarker> {
        let count = numbers.len();
        let range = WatchRange::numbered(prefix, digits, numbers)?;
        let marker = ClaimMarker(std::sync::Arc::new(()));
        *self.tracked.lock().unwrap() = Some(Box::new(TrackedClaims {
            marker: ClaimMarker(marker.0.clone()),
            range,
            count,
            runs: Vec::new(),
            scattered: None,
        }));
        Some(marker)
    }

    pub fn release_claims(&self, marker: ClaimMarker) {
        let mut slot = self.tracked.lock().unwrap();
        if slot.as_ref().is_some_and(|t| std::sync::Arc::ptr_eq(&t.marker.0, &marker.0)) {
            *slot = None;
        }
    }

    pub fn visit_claim_changes(
        &self,
        marker: &mut ClaimMarker,
        mut visit: impl FnMut(u32, &str, Option<(Phase, &str)>) -> Option<()>,
    ) -> Option<()> {
        use std::fmt::Write;
        let mut slot = self.tracked.lock().unwrap();
        let tracked = slot.as_mut()?;
        if !std::sync::Arc::ptr_eq(&tracked.marker.0, &marker.0) {
            return None;
        }
        if tracked.runs.is_empty() && tracked.scattered.is_none() {
            return Some(());
        }
        let WatchRange { stem, first, step, digits, .. } = &tracked.range;
        let (mut id, first, step, digits) = (stem.to_string(), *first, *step, *digits);
        let prefix = id.len();
        let runs = std::mem::take(&mut tracked.runs);
        let scattered = tracked.scattered.take();
        drop(slot);
        let mut emit = |i: u32, prior: &Option<(Phase, Name)>| {
            let number = (first + step * i as i64) as u32;
            id.truncate(prefix);
            write!(id, "{number:0digits$}").ok()?;
            visit(number, &id, prior.as_ref().map(|(phase, by)| (*phase, by.as_str())))
        };
        for run in runs {
            for i in run.start..run.end {
                emit(i, &run.prior)?;
            }
        }
        if let Some(edits) = scattered {
            match &edits.codes {
                ClaimCodes::Single(words) => {
                    for i in marked(words) {
                        emit(i as u32, &edits.priors[0])?;
                    }
                }
                ClaimCodes::Mixed(bytes) => {
                    for (i, &code) in bytes.iter().enumerate() {
                        if code != 0 {
                            emit(i as u32, &edits.priors[usize::from(code) - 1])?;
                        }
                    }
                }
            }
        }
        Some(())
    }

    fn track_edits<'a>(&mut self, ids: impl Iterator<Item = (&'a Name, Option<Name>)>) {
        let append = self.append();
        let outgrown = &mut self.outgrown_claims;
        let mut end = |slot: &mut Option<Box<TrackedClaims>>| *outgrown = append.zip(slot.take());
        let slot = self.tracked.get_mut().unwrap();
        let Some(tracked) = slot else { return };
        for (id, target) in ids {
            let Some(i) = tracked.range.position(id).filter(|&i| i < tracked.count) else { continue };
            let original =
                || target.map(|by| (Phase::Offered, by)).or_else(|| self.open.view(id).map(|c| (c.phase, c.by.into())));
            if let Some(edits) = &mut tracked.scattered {
                if !edits.contains(i) {
                    let Some(code) = edits.code(original()) else {
                        end(slot);
                        break;
                    };
                    edits.mark(tracked.count, i..i + 1, code);
                }
                continue;
            }
            let i = i as u32;
            let runs = &mut tracked.runs;
            let at = runs.partition_point(|r| r.end <= i);
            if runs.get(at).is_some_and(|r| r.start <= i) {
                continue;
            }
            let prior = original();
            let left = at > 0 && runs[at - 1].end == i && runs[at - 1].prior == prior;
            let right = runs.get(at).is_some_and(|r| r.start == i + 1 && r.prior == prior);
            if left {
                runs[at - 1].end = if right { runs.remove(at).end } else { i + 1 };
            } else if right {
                runs[at].start = i;
            } else if runs.len() == 64 {
                if tracked.count > 32768 {
                    end(slot);
                    break;
                }
                let mut edits = ScatteredClaims::from_runs(tracked.count, std::mem::take(runs));
                let Some(code) = edits.code(prior) else {
                    tracked.scattered = Some(Box::new(edits));
                    end(slot);
                    break;
                };
                edits.mark(tracked.count, i as usize..i as usize + 1, code);
                tracked.scattered = Some(Box::new(edits));
            } else {
                runs.insert(at, ClaimRun { start: i, end: i + 1, prior });
            }
        }
    }
}

impl WatchRange {
    fn numbered(prefix: &str, digits: usize, mut numbers: std::iter::StepBy<std::ops::Range<u32>>) -> Option<Self> {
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

    fn rank(&self, i: usize, inverse: &mut Vec<u16>) -> usize {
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

    fn detect(ids: &[&str]) -> Option<Self> {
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

    fn number(&self, id: &str) -> Option<i64> {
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

    fn position(&self, id: &str) -> Option<usize> {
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

impl WatchPages {
    fn new(keys: WatchKeys, len: usize) -> Self {
        Self { keys, len, offset: 0, base: None, pages: Vec::new(), high: Vec::new() }
    }

    fn ensure_page(&mut self, i: usize, width: usize, sparse: bool) {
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

    fn push(&mut self, i: usize, width: usize, state: WatchedPhase) {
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

fn watch_key(id: &str) -> (usize, &str) {
    (id.len(), id)
}

fn watch_index<'a>(id: &str, mut hi: usize, name: impl Fn(usize) -> &'a str) -> Option<usize> {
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

fn watch_period(ids: &[&str]) -> usize {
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

fn watch_order(ids: &[&str]) -> Vec<usize> {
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

impl PhaseWatch {
    fn id(&self, i: usize) -> &str {
        let start = if i == 0 { 0 } else { self.slots[i - 1].end };
        &self.names[start..self.slots[i].end]
    }

    fn record(&mut self, id: &str, phase: Phase, doubted: bool) {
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

    fn record_run(&mut self, id: &str, count: u16, phase: Phase, doubted: bool) {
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
    fn told(&self, i: usize) -> WatchedPhase {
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
    fn resume(&mut self, ledger: &Ledger) {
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

    fn watch_token(prefix: &str, ids: &[&str], revision: &str, repeat: usize) -> String {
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

    fn start_watch(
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

enum WatchOrder<'a> {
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

    fn sorted_ids(&self, indices: Vec<usize>, inverse: &mut Vec<u16>, prefix: &str) -> Vec<String> {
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

    fn has_changes(&self) -> bool {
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

    fn advance(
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

#[derive(Default, Serialize, Deserialize)]
struct Dictionary {
    prefixes: Vec<Name>,
    retired: usize,
}

#[derive(Default)]
struct ListIds {
    dictionary: Whole<Dictionary>,
    ranges: lines::Array<[u32; 2]>,
    bytes: lines::Array<u8>,
}

impl ListIds {
    fn choose(open: &Map<OpenRow>, count: usize) -> (Self, bool) {
        let mut ids = Self::default();
        const MIN: usize = 16;
        let prefix = open.common_prefix();
        if prefix.len() >= MIN {
            ids.dictionary.prefixes.push(prefix.into());
            return (ids, false);
        }
        let keys = open.sample_keys(1024);
        for group in keys.chunk_by(|a, b| a.as_bytes().get(..MIN) == b.as_bytes().get(..MIN)) {
            if group.len() < 4 || group[0].len() < MIN {
                continue;
            }
            let first = group[0];
            let len = first.bytes().zip(group.last().unwrap().bytes()).take_while(|(a, b)| a == b).count();
            let len = first.floor_char_boundary(len);
            if len >= MIN {
                ids.dictionary.prefixes.push(first[..len].into());
            }
        }
        let ranks = ids.dictionary.prefixes.is_empty()
            && (1024..1 << 23).contains(&count)
            && count <= u32::MAX as usize / events::LONG_NAME
            && keys.iter().map(|key| key.len()).sum::<usize>() >= 24 * keys.len();
        if ranks {
            ids.ranges = Vec::with_capacity(count).into();
        } else if ids.dictionary.prefixes.is_empty() && count >= 16384 {
            for width in (4..=MIN.max(prefix.len() + 3)).rev() {
                let mut hits = 0;
                for group in keys.chunk_by(|a, b| a.get(..width) == b.get(..width)) {
                    if group.len() >= 2
                        && let Some(part) = group[0].get(..width)
                    {
                        ids.dictionary.prefixes.push(part.into());
                        hits += group.len();
                    }
                }
                if hits * 16 >= keys.len() * 15 {
                    return (ids, false);
                }
                ids.dictionary.prefixes.clear();
            }
            if prefix.len() >= 4 {
                ids.dictionary.prefixes.push(prefix.into());
            }
        }
        (ids, ranks)
    }

    fn plain(&self) -> bool {
        self.ranges.is_empty() && self.dictionary.prefixes.is_empty()
    }

    fn code(rank: usize) -> Name {
        let digits = [18, 12, 6, 0].map(|shift| b'!' + ((rank >> shift) & 63) as u8);
        std::str::from_utf8(&digits).unwrap().into()
    }

    fn append(&mut self, id: &str) -> Name {
        let start = self.bytes.len() as u32;
        self.bytes.extend(id.as_bytes());
        self.ranges.push([start, self.bytes.len() as u32]);
        Self::code(2 * self.ranges.len() - 1)
    }

    fn key(&self, [start, end]: [u32; 2]) -> &[u8] {
        self.bytes.slice(start as usize..end as usize)
    }

    fn encode(&self, id: &str) -> Option<Name> {
        if !self.ranges.is_empty() {
            let i = self.ranges.partition_point(|r| self.key(*r) < id.as_bytes());
            return Some(if i < self.ranges.len() && self.key(self.ranges[i]) == id.as_bytes() {
                Self::code(2 * i + 1)
            } else {
                name!("{}{id}", Self::code(2 * i))
            });
        }
        if self.dictionary.prefixes.is_empty() {
            return None;
        }
        let n = self.dictionary.prefixes.partition_point(|p| p.as_str() <= id);
        Some(self.encode_prefix(id, n))
    }

    fn encode_prefix(&self, id: &str, n: usize) -> Name {
        let gap = '!' as u32 + 2 * n as u32;
        let (tag, rest) = if n > 0
            && let Some(rest) = id.strip_prefix(self.dictionary.prefixes[n - 1].as_str())
        {
            (gap - 1, rest)
        } else {
            (gap, id)
        };
        let mut encoded = Name::default();
        encoded.push(char::from_u32(tag).unwrap());
        encoded.push_str(rest);
        encoded
    }

    fn pieces<'a>(&'a self, id: &'a str) -> (&'a str, &'a str) {
        if !self.ranges.is_empty() {
            let rank = id.as_bytes()[..4].iter().fold(0usize, |n, &b| n * 64 + (b - b'!') as usize);
            return (
                "",
                if rank % 2 == 0 { &id[4..] } else { std::str::from_utf8(self.key(self.ranges[rank / 2])).unwrap() },
            );
        }
        if self.dictionary.prefixes.is_empty() {
            return ("", id);
        }
        let mut chars = id.chars();
        let tag = chars.next().unwrap() as usize - '!' as usize;
        let rest = chars.as_str();
        (if tag % 2 == 1 { &self.dictionary.prefixes[tag / 2] } else { "" }, rest)
    }

    fn expand_into<'a>(&'a self, raw: &'a str, buffer: &'a mut String) -> &'a str {
        let (prefix, rest) = self.pieces(raw);
        if prefix.is_empty() {
            return rest;
        }
        buffer.clear();
        buffer.reserve(prefix.len() + rest.len());
        buffer.push_str(prefix);
        buffer.push_str(rest);
        buffer
    }

    fn decode<'a>(&'a self, id: &'a str) -> std::borrow::Cow<'a, str> {
        let (prefix, rest) = self.pieces(id);
        if prefix.is_empty() { rest.into() } else { format!("{prefix}{rest}").into() }
    }

    fn seek(&self, key: &mut String) {
        if self.plain() {
            return;
        }
        let fields = match key.split(' ').next().unwrap() {
            "m" | "f" | "v" | "in" => 3,
            _ => 2,
        };
        if let Some((i, _)) = key.match_indices(' ').nth(fields - 1) {
            let id = self.encode(&key[i + 1..]).unwrap();
            key.truncate(i + 1);
            key.push_str(&id);
        }
    }
}

#[derive(Clone)]
struct OpenRow<N = Name>(Claim<N>);

#[derive(Serialize, Deserialize)]
enum Stored<N, C> {
    Offer { by: N, payer: N, proof: N, reward: Purse, day: u64 },
    Full(C),
}

impl Serialize for OpenRow {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let c = &self.0;
        let row = if c.phase == Phase::Offered
            && c.offered == c.since
            && c.reward.free.checked_add(c.reward.earned) == Some(c.amount)
            && c.paid_free == 0
            && c.content.is_none()
            && !c.is_doubted
            && c.disputed_by.is_empty()
            && c.judged_by.is_empty()
            && c.bond == Purse::default()
            && c.stake == Purse::default()
        {
            Stored::Offer { by: &c.by, payer: &c.payer, proof: &c.proof, reward: c.reward, day: c.since }
        } else {
            Stored::Full(c)
        };
        row.serialize(serializer)
    }
}

impl<'de, N: Deserialize<'de> + Default> Deserialize<'de> for OpenRow<N> {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Ok(Self(match Stored::deserialize(deserializer)? {
            Stored::Offer { by, payer, proof, reward, day } => Claim {
                by,
                payer,
                proof,
                reward,
                offered: day,
                since: day,
                amount: reward
                    .free
                    .checked_add(reward.earned)
                    .ok_or_else(|| serde::de::Error::custom("invalid offer reward"))?,
                ..Claim::default()
            },
            Stored::Full(c) => c,
        }))
    }
}

impl OpenRow {
    fn borrowed(&self) -> OpenRow<&str> {
        OpenRow(self.0.borrowed())
    }
}

#[derive(Default)]
struct OpenClaims {
    rows: Map<OpenRow>,
    proof_buffer: Name,
    proofs: lines::Array<[[u8; 8]; 9]>,
    counts: lines::Array<u64>,
    vacant: Vec<usize>,
    recent: HashSet<u64>,
    tags: HashMap<u64, usize>,
    hash: RandomState,
}

impl OpenClaims {
    const RADIX: usize = (b'~' - b'!' + 1) as usize;
    const SLOTS: usize = Self::RADIX * Self::RADIX;

    fn proof_at(&self, slot: usize) -> &str {
        let (len, bytes) = self.proofs[slot].as_flattened().split_first().unwrap();
        std::str::from_utf8(&bytes[..*len as usize]).expect("validated proof")
    }

    fn pack(&mut self, mut c: Claim) -> Claim {
        if c.proof.is_empty() {
            return c;
        }
        debug_assert!(c.proof.len() > 2);
        if self.tags.is_empty() && self.vacant.is_empty() {
            for i in 0..self.proofs.len() {
                if self.counts[i] == 0 {
                    self.vacant.push(i);
                } else {
                    self.tags.insert(self.hash.hash_one(self.proof_at(i)), i);
                }
            }
        }
        let tag = self.hash.hash_one(c.proof.as_str());
        let slot = if let Some(&slot) = self.tags.get(&tag) {
            if self.proof_at(slot) != c.proof.as_str() {
                return c;
            }
            slot
        } else {
            if self.proofs.len() == Self::SLOTS && self.vacant.is_empty() {
                return c;
            }
            if !self.recent.remove(&tag) {
                if self.recent.len() == Self::SLOTS {
                    let mut keep = false;
                    self.recent.retain(|_| {
                        keep = !keep;
                        keep
                    });
                }
                self.recent.insert(tag);
                return c;
            }
            let mut entry = [[0; 8]; 9];
            let bytes = entry.as_flattened_mut();
            bytes[0] = c.proof.len() as u8;
            bytes[1..=c.proof.len()].copy_from_slice(c.proof.as_bytes());
            let slot = if let Some(i) = self.vacant.pop() {
                assert_eq!(self.counts[i], 0);
                self.proofs[i] = entry;
                i
            } else {
                self.proofs.push(entry);
                self.counts.push(0);
                self.proofs.len() - 1
            };
            self.tags.insert(tag, slot);
            slot
        };
        self.proof_buffer = std::mem::take(&mut c.proof);
        self.counts[slot] += 1;
        let digits = [b'!' + (slot / Self::RADIX) as u8, b'!' + (slot % Self::RADIX) as u8];
        c.proof = std::str::from_utf8(&digits[usize::from(slot < Self::RADIX)..]).unwrap().into();
        c
    }

    fn code(proof: &str) -> Option<usize> {
        match proof.as_bytes() {
            [code] => Some(usize::from(*code - b'!')),
            [a, b] => Some(usize::from(*a - b'!') * Self::RADIX + usize::from(*b - b'!')),
            _ => None,
        }
    }

    fn lookup(&self, proof: &str) -> Option<&str> {
        Some(self.proof_at(Self::code(proof)?))
    }

    fn release(&mut self, c: &Claim) {
        if let Some(slot) = Self::code(&c.proof) {
            let count = &mut self.counts[slot];
            *count -= 1;
            if *count == 0 && !self.tags.is_empty() {
                let tag = self.hash.hash_one(self.proof_at(slot));
                if self.tags.get(&tag) == Some(&slot) {
                    self.tags.remove(&tag);
                }
                self.vacant.push(slot);
            }
        }
    }

    fn expand(&self, c: Claim) -> Claim {
        self.expand_into(c, &mut Name::default())
    }

    fn expand_into(&self, mut c: Claim, buffer: &mut Name) -> Claim {
        if let Some(full) = self.lookup(&c.proof) {
            buffer.clear();
            buffer.push_str(full);
            c.proof = std::mem::take(buffer);
        }
        c
    }

    fn borrow<'a>(&'a self, mut c: Claim<&'a str>) -> Claim<&'a str> {
        if let Some(full) = self.lookup(c.proof) {
            c.proof = full;
        }
        c
    }

    fn get(&self, id: &str) -> Option<Claim> {
        self.rows.get(id).map(|c| self.expand(c.0))
    }

    fn from<'a>(&'a self, start: &str) -> impl Iterator<Item = (&'a str, Claim)> + use<'a> {
        self.rows.from(start).map(|(id, c)| (id, self.expand(c.0)))
    }

    fn view(&self, id: &str) -> Option<Claim<&str>> {
        self.rows.view(id, OpenRow::borrowed).expect("same claim layout").map(|c| self.borrow(c.0))
    }

    fn views<'a>(&'a self) -> impl FnMut(&str) -> Option<Claim<&'a str>> {
        let mut read = self.rows.views(OpenRow::borrowed);
        move |id| read(id).expect("same claim layout").map(|c| self.borrow(c.0))
    }

    fn scan_borrower<'a>(&'a self) -> impl Fn(Claim<&'a str>) -> Claim<&'a str> {
        let slots = if self.rows.scan_bound() >= 4 * self.proofs.len() {
            (0..self.proofs.len()).map(|i| self.proof_at(i)).collect::<Vec<_>>()
        } else {
            Vec::new()
        };
        move |mut c| {
            if let Some(slot) = Self::code(c.proof) {
                c.proof = slots.get(slot).copied().unwrap_or_else(|| self.proof_at(slot));
            }
            c
        }
    }

    fn values(&self) -> impl Iterator<Item = Claim<&str>> {
        let borrow = self.scan_borrower();
        self.rows.value_views(OpenRow::borrowed).map(move |c| borrow(c.expect("same claim layout").0))
    }
}

#[derive(Default)]
pub struct Ledger {
    audited: std::sync::OnceLock<(u64, u64)>,
    recent_sources: std::sync::Mutex<Vec<Origin>>,
    demand_changes: VecDeque<DemandRun>,
    demand_ids: VecDeque<Name>,
    demand_marker: std::sync::Mutex<Option<DemandMarker>>,
    pub(crate) demand_pool: std::sync::Mutex<Shared>,
    exact_marker: std::sync::Mutex<Option<ExactMarker>>,
    exact_changes: VecDeque<ExactChange>,
    skipped: std::sync::Mutex<Option<Box<Skipped>>>,
    watch: std::sync::Mutex<Option<Box<PhaseWatch>>>,
    sessions: std::sync::Mutex<WatchSessions>,
    tracked: std::sync::Mutex<Option<Box<TrackedClaims>>>,
    activity_watch: std::sync::Mutex<Option<Box<ActivityWatch>>>,
    offers_since: std::sync::Mutex<Option<Box<OfferWatch>>>,
    /// Watches that ended since an append had too much news for them. If it fails, they go on.
    outgrown_offers: Option<Box<OfferWatch>>,
    outgrown_claims: Option<(u64, Box<TrackedClaims>)>,
    text: Option<Text>,
    state: Whole<State>,
    people: Map<Purse>,
    undecided: Map<u64>,
    lost: Map<u64>,
    open: OpenClaims,
    lists: Map<()>,
    ids: ListIds,
    changed: HashMap<Name, Vec<Name>>,
    /// How many keys were put into the lists one by one since they were last built or packed.
    listed: usize,
    /// Whether keys left the lists in one sweep since then.
    is_swept: bool,
    /// Whether the orders that end now have left the lists already.
    is_sweeping: bool,
    rebuild: bool,
    over: Log<Receipt>,
    purchases: Map<Purchases>,
    committed: Map<u64>,
    sources: lines::Table,
    source_rows: lines::Array<u32>,
    pub(crate) funds: Map<Fund>,
    pub(crate) fund_lists: Map<Name>,
}

#[derive(Clone, Debug)]
pub struct DemandMarker(std::sync::Arc<str>, isize, u64);

const DEMAND_HISTORY: usize = 256;
const DEMAND_IDS: usize = 64;

pub struct DemandChange {
    pub proof: Name,
    pub payer: Name,
    pub reward: Purse,
    pub assigned: bool,
    pub added: bool,
}

struct DemandRun {
    first: DemandChange,
    second: Option<Box<DemandChange>>,
    count: u32,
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

#[derive(Clone, Debug)]
pub struct ExactMarker(std::sync::Arc<str>, u64);

const EXACT_HISTORY: usize = 512;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum ExactChange {
    Added(u32),
    Removed(u32),
}

impl PartialEq for ExactMarker {
    fn eq(&self, other: &Self) -> bool {
        self.1 == other.1 && std::sync::Arc::ptr_eq(&self.0, &other.0)
    }
}

struct Origin {
    id: Name,
    maker: Name,
    proof: Name,
    at: u64,
}

struct Skipped {
    exact: bool,
    who: Name,
    first: Name,
    through: Name,
    count: usize,
    costs: std::ops::Range<u64>,
}

impl Skipped {
    fn contains(&self, id: &str, c: &Claim) -> bool {
        c.phase == Phase::Offered && !c.proof.is_empty() && (c.by.is_empty() || c.by == self.who) && {
            let key = name!("{} {id}", price_key(c.amount));
            self.first <= key && key <= self.through
        }
    }
}

#[derive(Default)]
struct Watches {
    cursor: usize,
    phases: Option<Box<PhaseWatch>>,
    activity: Option<Box<ActivityWatch>>,
    offers: Option<Box<OfferWatch>>,
    outgrown: Option<Box<OfferWatch>>,
}

pub struct PhaseMarker(std::sync::Arc<()>, u64);

#[derive(Default)]
struct PhaseHistory {
    epoch: std::sync::Arc<()>,
    sequence: u64,
    ids: VecDeque<Name>,
    bytes: usize,
}

impl PhaseHistory {
    fn since(&self, marker: &PhaseMarker) -> Option<std::collections::vec_deque::Iter<'_, Name>> {
        if !std::sync::Arc::ptr_eq(&self.epoch, &marker.0) {
            return None;
        }
        let count = usize::try_from(self.sequence.checked_sub(marker.1)?).ok()?;
        Some(self.ids.range(self.ids.len().checked_sub(count)?..))
    }
}

#[derive(Default)]
struct WatchSessions {
    history: Option<Box<PhaseHistory>>,
    current: u8,
    others: BTreeMap<u8, Watches>,
    edits: Vec<(Name, WatchEdit)>,
    events: usize,
    bytes: usize,
    unread: usize,
    phases: bool,
    activity: bool,
    offers: bool,
    /// The append that the last offer edits are from, and the first of them.
    append: Option<(u64, usize)>,
}

#[derive(Clone, Copy)]
enum WatchEdit {
    Phase(Phase, bool, u16),
    Activity,
    Offer(bool),
}

fn numbered_tail(id: &str) -> Option<(&str, u32)> {
    let stem = id.trim_end_matches(|c: char| c.is_ascii_digit());
    let digits = &id[stem.len()..];
    if !(1..=9).contains(&digits.len()) {
        return None;
    }
    Some((stem, digits.parse().ok()?))
}

impl Watches {
    fn catch_up(&mut self, edits: &[(Name, WatchEdit)], append: Option<(u64, usize)>) {
        for (at, (id, edit)) in edits.iter().enumerate().skip(self.cursor) {
            match *edit {
                WatchEdit::Phase(phase, doubted, count) => {
                    if let Some(watch) = &mut self.phases {
                        watch.record_run(id, count, phase, doubted);
                    }
                }
                WatchEdit::Activity => {
                    if let Some(watch) = &mut self.activity {
                        watch.mark(id);
                    }
                }
                WatchEdit::Offer(added) => {
                    let append = append.filter(|(_, first)| at >= *first).map(|(end, _)| end);
                    Ledger::edit_offers(&mut self.offers, &mut self.outgrown, id, added, append);
                }
            }
        }
        self.cursor = 0;
    }

    /// Goes on in `ledger`, which has read further, or which has the lines before an append that
    /// failed: `append` is where they end, and what the watches took in from there on never was.
    fn resume(&mut self, ledger: &Ledger, append: Option<u64>) {
        if let Some(watch) = &mut self.phases {
            watch.resume(ledger);
        }
        if let Some(activity) = &mut self.activity {
            activity.pending.clear();
            for (i, slot) in activity.slots.iter_mut().enumerate() {
                slot.pending = true;
                activity.pending.push(i);
            }
        }
        let outgrown = self.outgrown.take();
        if let Some(end) = append {
            self.offers = self.offers.take().or(outgrown.filter(|watch| watch.append == end));
            if let Some(watch) = &mut self.offers {
                watch.resume(ledger, end);
            }
        }
    }
}

impl WatchSessions {
    fn park(
        &mut self,
        phases: Option<Box<PhaseWatch>>,
        activity: Option<Box<ActivityWatch>>,
        offers: Option<Box<OfferWatch>>,
    ) {
        self.phases |= phases.is_some();
        self.activity |= activity.is_some();
        self.offers |= offers.is_some();
        let cursor = self.edits.len();
        self.others.insert(self.current, Watches { cursor, phases, activity, offers, outgrown: None });
    }

    fn take(&mut self, slot: u8, reset: bool) -> Watches {
        let Some(mut set) = self.others.remove(&slot) else { return Watches::default() };
        if set.cursor < self.edits.len() {
            if !reset {
                set.catch_up(&self.edits, self.append);
            }
            self.unread -= 1;
            if self.unread == 0 {
                self.flush();
            }
        }
        if reset { Watches::default() } else { set }
    }

    fn push(&mut self, id: &str, edit: WatchEdit) {
        let needed = match edit {
            WatchEdit::Phase(..) => self.phases,
            WatchEdit::Activity => self.activity,
            WatchEdit::Offer(_) => self.offers,
        };
        if !needed || self.others.is_empty() {
            return;
        }
        if self.unread == self.others.len()
            && let WatchEdit::Phase(phase, doubt, _) = edit
            && let Some((start, WatchEdit::Phase(p, d, count))) = self.edits.last_mut()
            && *p == phase
            && *d == doubt
            && start.len() == id.len()
            && let Some((a, first)) = numbered_tail(start)
            && let Some((b, n)) = numbered_tail(id)
            && a == b
            && first + u32::from(*count) == n
        {
            *count += 1;
        } else {
            self.edits.push((Name::from(id), edit));
            self.bytes += id.len();
        }
        self.events += 1;
        self.unread = self.others.len();
        if self.events >= 32768 || self.edits.len() >= 8192 || self.bytes >= 256 * 1024 {
            self.flush();
        }
    }

    fn flush(&mut self) {
        self.phases = false;
        self.activity = false;
        self.offers = false;
        for set in self.others.values_mut() {
            set.catch_up(&self.edits, self.append);
            self.phases |= set.phases.is_some();
            self.activity |= set.activity.is_some();
            self.offers |= set.offers.is_some();
        }
        self.append = self.append.map(|(end, _)| (end, 0));
        self.edits.clear();
        self.events = 0;
        self.bytes = 0;
        self.unread = 0;
    }
}

impl Ledger {
    pub fn select_watches(&self, slot: u8, reset: bool) {
        let mut sessions = self.sessions.lock().unwrap();
        let current = sessions.current;
        if current == slot && !reset {
            return;
        }
        let mut phases = self.watch.lock().unwrap();
        let mut activity = self.activity_watch.lock().unwrap();
        let mut offers = self.offers_since.lock().unwrap();
        if current != slot && (phases.is_some() || activity.is_some() || offers.is_some()) {
            sessions.park(phases.take(), activity.take(), offers.take());
        }
        let next = sessions.take(slot, reset);
        *phases = next.phases;
        *activity = next.activity;
        *offers = next.offers;
        sessions.current = slot;
    }

    pub fn phase_marker(&self) -> PhaseMarker {
        let mut sessions = self.sessions.lock().unwrap();
        let history = sessions.history.get_or_insert_default();
        PhaseMarker(history.epoch.clone(), history.sequence)
    }

    pub fn phase_range_unchanged(
        &self,
        marker: &PhaseMarker,
        prefix: &str,
        digits: usize,
        numbers: std::iter::StepBy<std::ops::Range<u32>>,
    ) -> bool {
        self.phase_positions(marker, prefix, digits, numbers, |_| false) == Some(true)
    }

    pub fn phase_range_changes(
        &self,
        marker: &PhaseMarker,
        prefix: &str,
        digits: usize,
        numbers: std::iter::StepBy<std::ops::Range<u32>>,
    ) -> Option<Vec<usize>> {
        let mut positions = Vec::new();
        self.phase_positions(marker, prefix, digits, numbers, |i| {
            positions.push(i);
            true
        })?;
        positions.sort_unstable();
        positions.dedup();
        Some(positions)
    }

    pub fn phase_ids_since(&self, marker: &PhaseMarker) -> Option<Vec<Name>> {
        let sessions = self.sessions.lock().unwrap();
        Some(sessions.history.as_ref()?.since(marker)?.cloned().collect())
    }

    fn phase_positions(
        &self,
        marker: &PhaseMarker,
        prefix: &str,
        digits: usize,
        numbers: std::iter::StepBy<std::ops::Range<u32>>,
        visit: impl FnMut(usize) -> bool,
    ) -> Option<bool> {
        let sessions = self.sessions.lock().unwrap();
        let edits = sessions.history.as_ref()?.since(marker)?;
        if edits.len() == 0 {
            return Some(true);
        }
        let count = numbers.len();
        let range = WatchRange::numbered(prefix, digits, numbers)?;
        Some(edits.rev().filter_map(|id| range.position(id).filter(|&i| i < count)).all(visit))
    }

    fn record_phase(&mut self, id: &str, phase: Phase, doubted: bool) {
        if let Some(watch) = self.watch.get_mut().unwrap() {
            watch.record(id, phase, doubted);
        }
        let sessions = self.sessions.get_mut().unwrap();
        if let Some(history) = &mut sessions.history {
            if std::sync::Arc::strong_count(&history.epoch) == 1 || id.len() > 32768 || history.sequence == u64::MAX {
                sessions.history = None;
            } else {
                while history.ids.len() >= 256 || history.bytes + id.len() > 32768 {
                    history.bytes -= history.ids.pop_front().unwrap().len();
                }
                history.ids.push_back(id.into());
                history.bytes += id.len();
                history.sequence += 1;
            }
        }
        sessions.push(id, WatchEdit::Phase(phase, doubted, 1));
    }
}

struct OfferWatch {
    revision: String,
    added: BTreeSet<Name>,
    removed: BTreeSet<Name>,
    /// What an append took out of `added`, and with true out of `removed`, in case it fails.
    undone: Vec<(Name, bool)>,
    /// Where the lines before that append end.
    append: u64,
}

impl OfferWatch {
    fn begin(&mut self, append: u64) {
        if self.append != append {
            self.undone.clear();
            self.append = append;
        }
    }

    /// The news of an append that failed: `ledger` has the lines before it, which end at `append`.
    /// Whether the reader was told of an offer has not changed. So what the ledger has decides.
    fn resume(&mut self, ledger: &Ledger, append: u64) {
        self.begin(append);
        let added = std::mem::take(&mut self.added).into_iter().map(|id| (id, false));
        let removed = std::mem::take(&mut self.removed).into_iter().map(|id| (id, true));
        for (id, is_told) in added.chain(removed).chain(std::mem::take(&mut self.undone)) {
            let is_there = ledger.open.view(&id).is_some_and(|claim| claim.phase == Phase::Offered);
            match (is_told, is_there) {
                (false, true) => _ = self.added.insert(id),
                (true, false) => _ = self.removed.insert(id),
                _ => {}
            }
        }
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

    fn demand_changed(&mut self, id: &Name, claim: &Claim, added: bool) {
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

    pub fn exact_marker(&self, who: &str) -> ExactMarker {
        let mut marker = self.exact_marker.lock().unwrap();
        if let Some(current) = marker.as_ref()
            && current.0.as_ref() == who
        {
            return current.clone();
        }
        marker.insert(ExactMarker(who.into(), 0)).clone()
    }

    pub fn exact_changes_since(
        &self,
        previous: &ExactMarker,
    ) -> Option<impl Iterator<Item = ExactChange> + Clone + '_> {
        let guard = self.exact_marker.lock().unwrap();
        let current = guard.as_ref()?;
        if !std::sync::Arc::ptr_eq(&current.0, &previous.0) {
            return None;
        }
        let count = usize::try_from(current.1.checked_sub(previous.1)?).ok()?;
        let start = self.exact_changes.len().checked_sub(count)?;
        Some(self.exact_changes.range(start..).copied())
    }

    fn exact_offer_changed(&mut self, claim: &Claim, added: bool) {
        let marker = self.exact_marker.get_mut().unwrap();
        let Some(current) = marker else { return };
        let proof = self.open.lookup(&claim.proof).unwrap_or(&claim.proof);
        if !proof.starts_with("sha256-")
            || claim.payer.as_str() == current.0.as_ref()
            || (!claim.by.is_empty() && claim.by.as_str() != current.0.as_ref())
        {
            return;
        }
        if current.1 == u64::MAX {
            *marker = None;
            return;
        }
        current.1 += 1;
        let maker = current.0.clone();
        let earned = claim.reward.split_fee().1.earned;
        let payout = if earned > 0 && self.paid_source(&maker, proof).is_some() { earned } else { 0 };
        if self.exact_changes.len() == EXACT_HISTORY {
            self.exact_changes.pop_front();
        }
        let payout = u32::try_from(payout).expect("offer amount is at most one billion");
        self.exact_changes.push_back(if added { ExactChange::Added(payout) } else { ExactChange::Removed(payout) });
    }

    pub fn offer_changes(&self, since: Option<&str>, current: &str) -> Option<(BTreeSet<Name>, BTreeSet<Name>)> {
        let mut guard = self.offers_since.lock().unwrap();
        if let Some(expected) = since {
            let watch = guard.as_mut().filter(|w| w.revision == expected)?;
            current.clone_into(&mut watch.revision);
            watch.undone = Vec::new();
            return Some((std::mem::take(&mut watch.added), std::mem::take(&mut watch.removed)));
        }
        *guard = Some(Box::new(OfferWatch {
            revision: current.to_owned(),
            added: BTreeSet::new(),
            removed: BTreeSet::new(),
            undone: Vec::new(),
            append: u64::MAX,
        }));
        Some(Default::default())
    }

    /// Where the lines before the append end that is being tried.
    fn append(&self) -> Option<u64> {
        if let Some(Text::Supposed(_, end, _)) = &self.text { Some(*end) } else { None }
    }

    fn offer_changed(&mut self, id: &Name, added: bool) {
        let append = self.append();
        if self.outgrown_offers.as_ref().is_some_and(|watch| Some(watch.append) != append) {
            self.outgrown_offers = None;
        }
        Self::edit_offers(self.offers_since.get_mut().unwrap(), &mut self.outgrown_offers, id, added, append);
        let sessions = self.sessions.get_mut().unwrap();
        if sessions.append.map(|(end, _)| end) != append {
            sessions.append = append.map(|end| (end, sessions.edits.len()));
        }
        sessions.push(id, WatchEdit::Offer(added));
    }

    fn edit_offers(
        slot: &mut Option<Box<OfferWatch>>,
        outgrown: &mut Option<Box<OfferWatch>>,
        id: &Name,
        added: bool,
        append: Option<u64>,
    ) {
        let Some(watch) = slot else { return };
        let opposite = if added { &mut watch.removed } else { &mut watch.added };
        if let Some(id) = opposite.take(id) {
            if let Some(end) = append {
                watch.begin(end);
                watch.undone.push((id, added));
            }
            return;
        }
        if watch.added.len() + watch.removed.len() == 1024 {
            if let Some(end) = append {
                watch.begin(end);
                *outgrown = slot.take();
            }
            *slot = None;
        } else if added {
            watch.added.insert(id.clone());
        } else {
            watch.removed.insert(id.clone());
        }
    }

    fn inserted_offer(&mut self, id: &str, c: &Claim) {
        let Some(range) = self.skipped.get_mut().unwrap().as_ref() else { return };
        if !range.contains(id, c) {
            return;
        }
        let who = range.who.clone();
        let earned = c.reward.split_fee().1.earned;
        let available = c.payer != who && earned > 0 && self.paid_source(&who, &c.proof).is_some();
        let range = self.skipped.get_mut().unwrap().as_mut().unwrap();
        if available {
            range.costs.start = range.costs.start.max(earned);
        }
        range.count += 1;
    }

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

    fn scan_rewards(&self, who: &str, cost: u64, limit: usize) -> Vec<(std::cmp::Reverse<u64>, ())> {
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

    fn select_values<T: Ord>(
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

pub struct PaidSources<'a> {
    ledger: &'a Ledger,
    maker: &'a str,
    recent: [Option<(&'a str, Option<Name>)>; 4],
    key: String,
}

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

#[derive(Default, Serialize, Deserialize)]
pub struct State {
    phase_totals: [u64; Phase::ALL.len() + 1],
    pub day: u64,
    pub ended: u64,
    pub lapsed: u64,
    pub issued: Purse,
    pub fees: Purse,
    pub expired: Purse,
    pub withdrawn: Purse,
    pub judges: BTreeSet<String>,
    pub checks: BTreeMap<String, String>,
}

impl std::ops::Deref for Ledger {
    type Target = State;

    fn deref(&self) -> &State {
        &self.state
    }
}

struct Payment {
    by: Name,
    payer: Name,
    reward: Purse,
    bond: Purse,
}

impl Payment {
    fn new(claim: Claim) -> Self {
        debug_assert_eq!(claim.phase, Phase::Paid);
        debug_assert_eq!(claim.amount, claim.reward.sum());
        debug_assert_eq!(claim.stake, Purse::default());
        Self { by: claim.by, payer: claim.payer, reward: claim.reward, bond: claim.bond }
    }
}

enum Archived<'a> {
    Single(Option<lines::Prepared<Receipt>>),
    Next(&'a mut lines::Ready<Receipt>),
}

impl Archived<'_> {
    fn commit(&mut self, over: &mut Log<Receipt>, id: &str, groups: [&str; 3]) -> Prior<Receipt> {
        match self {
            Self::Single(one) => over.commit_with_history(id, groups, one.take().expect("archived"), 0),
            Self::Next(ready) => over.commit_next_with_history(id, groups, ready, 0),
        }
    }
}

enum Ending {
    Pay(Payment),
    Other(Box<Claim>),
}

#[derive(Default)]
struct Change {
    issued: Option<(Place, Purse)>,
    remaining: Option<(Name, Purse)>,
    moves: Vec<(Place, Place, Purse)>,
    claim: Option<(Name, Claim)>,
    proof_target: Option<Name>,
    brings: bool,
    judge: Option<String>,
    check: Option<(String, String)>,
    day: bool,
    expires_rewards: bool,
    fund: Option<Box<Funded>>,
}

impl<N> Claim<N> {
    pub fn payout(&self) -> Option<Purse> {
        (self.phase == Phase::Paid).then(|| {
            let free = u64::from(self.paid_free);
            Purse { free, earned: self.amount - fee(self.amount) - free }
        })
    }
}

#[derive(Serialize, Deserialize)]
struct Receipt<N = Name> {
    phase: Phase,
    is_doubted: bool,
    by: N,
    payer: N,
    amount: u64,
    paid_free: u32,
    offered: u64,
    since: u64,
    details: Option<ReceiptDetails<N>>,
}

#[derive(Default, Serialize, Deserialize)]
struct ReceiptDetails<N> {
    disputed_by: N,
    judged_by: N,
    proof: N,
    content: Option<u64>,
}

impl From<Claim> for Receipt {
    fn from(c: Claim) -> Self {
        let details = if c.disputed_by.is_empty() && c.judged_by.is_empty() && c.proof.is_empty() && c.content.is_none()
        {
            None
        } else {
            Some(ReceiptDetails {
                disputed_by: c.disputed_by,
                judged_by: c.judged_by,
                proof: c.proof,
                content: c.content,
            })
        };
        Self {
            phase: c.phase,
            is_doubted: c.is_doubted,
            by: c.by,
            payer: c.payer,
            amount: c.amount,
            paid_free: c.paid_free,
            offered: c.offered,
            since: c.since,
            details,
        }
    }
}

impl<N: Default> From<Receipt<N>> for Claim<N> {
    fn from(r: Receipt<N>) -> Self {
        let ReceiptDetails { disputed_by, judged_by, proof, content } = r.details.unwrap_or_default();
        Self {
            phase: r.phase,
            is_doubted: r.is_doubted,
            by: r.by,
            payer: r.payer,
            amount: r.amount,
            paid_free: r.paid_free,
            offered: r.offered,
            since: r.since,
            disputed_by,
            judged_by,
            proof,
            content,
            ..Self::default()
        }
    }
}

impl Claim {
    fn archive<R>(&mut self, prepare: impl FnOnce(&Receipt) -> Result<R, String>) -> Result<Option<R>, String> {
        if !self.phase.is_over() {
            return Ok(None);
        }
        #[cfg(test)]
        archive_fault()?;
        if self.phase == Phase::Paid {
            self.paid_free =
                u32::try_from(self.reward.split_fee().1.free).map_err(|_| "Reward exceeds receipt limit")?;
        }
        let held = (self.reward, self.bond, self.stake);
        let receipt = Receipt::from(std::mem::take(self));
        let record = prepare(&receipt);
        *self = receipt.into();
        (self.reward, self.bond, self.stake) = held;
        record.map(Some)
    }

    pub(crate) fn ending(mut self, day: u64) -> Self {
        self.since = day;
        self.phase = match self.phase {
            Phase::Offered | Phase::Funding => Phase::Cancelled,
            _ if self.is_doubted => Phase::Refuted,
            Phase::Disputed if self.disputed_by != self.payer => {
                self.judged_by = Name::default();
                Phase::Open
            }
            Phase::Disputed => Phase::Lapsed,
            _ => {
                self.amount = self.reward.sum();
                Phase::Paid
            }
        };
        self
    }
}

impl Ledger {
    pub fn purse(&self, place: &Place) -> Purse {
        match place {
            Place::Person(who) => self.people.get(who).unwrap_or_default(),
            Place::Reward(id) | Place::Bond(id) | Place::Stake(id) => {
                self.open.get(id).and_then(|mut claim| claim.held(place).copied()).unwrap_or_default()
            }
            Place::Fees => self.fees,
            Place::Expired => self.expired,
            Place::Withdrawn => self.withdrawn,
        }
    }

    pub fn active_claim(&self, id: &str) -> Option<Claim<&str>> {
        self.open.view(id)
    }

    pub fn find(&self, id: &str) -> Option<Claim> {
        self.find_into(id, &mut Name::default())
    }

    fn find_into(&self, id: &str, buffer: &mut Name) -> Option<Claim> {
        self.open.rows.get(id).map(|c| self.open.expand_into(c.0, buffer)).or_else(|| self.over.get(id).map(Into::into))
    }

    fn views<'a, R: Deserialize<'a> + Into<T>, T>(
        &'a self,
        mut active: impl FnMut(&str) -> Option<T>,
    ) -> impl FnMut(&str) -> Option<T> {
        let mut read = self.over.views::<R>();
        let mut archive = move |id: &str| read(id).map(Into::into);
        let mut closed = false;
        move |id| {
            let first = if closed { archive(id) } else { active(id) };
            first.or_else(|| {
                let other = if closed { active(id) } else { archive(id) }?;
                closed = !closed;
                Some(other)
            })
        }
    }

    pub fn claim_views<'a>(&'a self) -> impl FnMut(&str) -> Option<Claim<&'a str>> {
        self.views::<Receipt<&str>, _>(self.open.views())
    }

    fn phase_views(&self) -> impl FnMut(&str) -> WatchedPhase {
        let mut active = self.open.rows.views(OpenRow::borrowed);
        self.views::<(Phase, bool), _>(move |id| {
            active(id).expect("same claim layout").map(|OpenRow(c)| (c.phase, c.is_doubted))
        })
    }

    pub fn phase_labels(&self) -> impl FnMut(&str) -> Option<&'static str> {
        let mut read = self.phase_views();
        move |id| read(id).map(|(phase, doubted)| phase.label(doubted))
    }

    pub fn paid_sources<'a>(&'a self, maker: &'a str) -> PaidSources<'a> {
        PaidSources { ledger: self, maker, recent: Default::default(), key: String::new() }
    }

    pub fn paid_source(&self, maker: &str, proof: &str) -> Option<Name> {
        self.source_slot(&name!("{maker} {proof}"), maker, proof).map(|(_, id)| id.into())
    }

    fn source_slot(&self, key: &str, maker: &str, proof: &str) -> Option<(usize, &str)> {
        let mut found = None;
        self.sources.find(key, |slot| {
            let row = self.source_rows[slot as usize];
            if let Some((id, claim)) = self.over.entry_view::<Receipt<&str>>(row)
                && claim.by == maker
                && claim.details.as_ref().map_or("", |d| d.proof) == proof
            {
                found = Some((slot as usize, id));
            }
            found.is_some()
        });
        found
    }

    pub fn has(&self, id: &str) -> bool {
        self.open.rows.has(id) || self.over.has(id)
    }

    pub fn knows(&self, who: &str) -> bool {
        self.judges.contains(who) || self.people.get(who).is_some_and(|p| p.sum() > 0)
    }

    pub fn like(&self, who: &str) -> Option<String> {
        if who.len() > events::NAME {
            return None;
        }
        let known = |other: &str| other != who && self.knows(other);
        let mut other = Name::with_capacity(who.len() + 1);
        if who.is_ascii() {
            other.push_str(who);
            other.make_ascii_lowercase();
            if known(&other) {
                return Some(other.into());
            }
            other.make_ascii_uppercase();
            if known(&other) {
                return Some(other.into());
            }
        } else if let Some(found) = [who.to_lowercase(), who.to_uppercase()].into_iter().find(|s| known(s)) {
            return Some(found);
        }
        let long = who.chars().nth(4).is_some();
        for at in who.char_indices().map(|(i, _)| i).chain([who.len()]) {
            let (prefix, rest) = who.split_at(at);
            let mut signs = rest.chars();
            let sign = signs.next();
            let tail = signs.as_str();
            let next = signs.next();
            other.clear();
            other.push_str(prefix);
            let mut matches = |middle: &[char], suffix: &str| {
                other.truncate(at);
                other.extend(middle);
                other.push_str(suffix);
                known(&other)
            };
            if let (Some(a), Some(b)) = (sign, next)
                && !(a.is_ascii_digit() && b.is_ascii_digit())
                && matches(&[b, a], signs.as_str())
            {
                return Some(other.into());
            }
            if let Some(c) = sign
                && let Some(alike) = ["0oO", "1lIi"].into_iter().find(|s| s.contains(c))
                && alike.chars().any(|c| matches(&[c], tail))
            {
                return Some(other.into());
            }
            if long {
                let letters = || ('a'..='z').chain(['-', '.']);
                if letters().any(|c| matches(&[c], rest)) {
                    return Some(other.into());
                }
                let end = |c: Option<char>| matches!(c, None | Some('-' | '.'));
                if sign.is_some_and(|c| !c.is_ascii_digit())
                    && !(end(prefix.chars().next_back()) && end(next))
                    && (matches(&[], tail) || letters().any(|c| matches(&[c], tail)))
                {
                    return Some(other.into());
                }
            }
        }
        None
    }

    pub(crate) fn audited_balances(&self) -> (u64, u64) {
        *self.audited.get_or_init(|| {
            let people = self.people.from("").map(|(_, purse)| purse.sum()).sum();
            let held = self
                .open
                .rows
                .value_views(OpenRow::borrowed)
                .map(|row| {
                    let claim = row.expect("same claim layout").0;
                    claim.reward.sum() + claim.bond.sum() + claim.stake.sum()
                })
                .sum();
            (people, held)
        })
    }

    pub fn places(&self) -> impl Iterator<Item = (Place, Purse)> {
        let held = self.open.rows.from("").flat_map(|(id, claim)| claim.0.places(id));
        let people = self.people.from("").map(|(who, purse)| (Place::Person(who.into()), purse));
        let others = [(Place::Fees, self.fees), (Place::Expired, self.expired), (Place::Withdrawn, self.withdrawn)];
        people.chain(others).chain(held).filter(|(_, purse)| purse.sum() > 0)
    }

    pub fn list<'a>(&'a self, list: &str, from: &str) -> impl Iterator<Item = (Name, Name, Claim)> + use<'a> {
        let checked = list.strip_prefix("for ").map(|who| self.index(&format!("verify {who}"), from));
        merge(self.index(list, from), checked.into_iter().flatten(), |a, b| a.0 <= b.0)
    }

    pub(crate) fn index<'a>(&'a self, list: &str, from: &str) -> impl Iterator<Item = (Name, Name, Claim)> + use<'a> {
        self.positions(list, from).filter_map(|(place, id)| {
            let claim = self.open.get(&id)?;
            Some((place, id, claim))
        })
    }

    pub fn offer_page(&self, from: &str, limit: usize, max_bytes: usize) -> (String, Option<Name>) {
        let mut ids = String::new();
        for (i, key) in self.list_keys("offers", &packed_price(from)).enumerate() {
            let (_, raw) = key.split_once(' ').unwrap();
            let (prefix, rest) = self.ids.pieces(raw);
            if i == limit || ids.len() + usize::from(i > 0) + prefix.len() + rest.len() > max_bytes {
                return (ids, Some(price_cursor(key, raw, &self.ids.decode(raw))));
            }
            if i > 0 {
                ids.push(' ');
            }
            ids.push_str(prefix);
            ids.push_str(rest);
        }
        (ids, None)
    }

    fn list_keys<'a>(&'a self, list: &str, from: &str) -> impl Iterator<Item = &'a str> + use<'a> {
        debug_assert!(
            list == "due" || (!self.rebuild && self.changed.is_empty()),
            "the lists are behind: settle first"
        );
        let kind = list.split(' ').next().unwrap();
        let tag = match kind {
            "offers" => "o",
            "work" => "w",
            "proof" => "p",
            "for" => "f",
            "verify" => "v",
            "mine" => "m",
            "of" => "a",
            "in" | "due" | "disputes" => kind,
            _ => "unknown",
        };
        let list = format!("{tag}{} ", &list[kind.len()..]);
        let mut seek = format!("{list}{from}");
        self.ids.seek(&mut seek);
        self.lists.from(&seek).map_while(move |(key, ())| key.strip_prefix(&list)).fuse()
    }

    fn positions<'a>(&'a self, list: &str, from: &str) -> impl Iterator<Item = (Name, Name)> + use<'a> {
        let owners = matches!(list, "mine" | "for" | "verify");
        let owner = list.split_once(' ').filter(|(_, who)| !who.contains(' ')).map(|(kind, _)| kind);
        let priced =
            matches!(list, "offers" | "work" | "proof" | "for" | "verify") || matches!(owner, Some("for" | "verify"));
        let mine = list == "mine" || owner == Some("mine");
        let encode = |cursor: &str| -> Name {
            if priced {
                packed_price(cursor)
            } else if let Some(rest) = cursor.strip_prefix(EARLY) {
                name!("/{rest}")
            } else if cursor < EARLY {
                Name::default()
            } else {
                cursor.into()
            }
        };
        let encoded = if owners {
            from.split_once(' ').map(|(who, rest)| name!("{who} {}", encode(rest)))
        } else {
            (priced || mine).then(|| encode(from))
        };
        self.list_keys(list, encoded.as_deref().unwrap_or(from)).filter_map(move |key| {
            let raw = key.rsplit(' ').next()?;
            let id: Name = self.ids.decode(raw).into();
            let rank = if owners { key.split_once(' ')?.1 } else { key };
            let mut place = if priced {
                price_cursor(rank, raw, &id)
            } else if mine && rank.starts_with('/') {
                name!("{EARLY}{}{id}", &rank[1..rank.len() - raw.len()])
            } else if self.ids.plain() {
                rank.into()
            } else {
                name!("{}{id}", &rank[..rank.len() - raw.len()])
            };
            if owners {
                place = name!("{}{place}", &key[..key.len() - rank.len()]);
            }
            Some((place, id))
        })
    }

    pub fn offers(&self, who: &str, proof: bool, most: u64) -> impl Iterator<Item = (Name, Claim)> {
        self.ranked(who, proof, most, u64::MAX)
    }

    pub fn proof_ids_below<'a>(
        &'a self,
        who: &str,
        bound: usize,
    ) -> Option<impl Iterator<Item = std::borrow::Cow<'a, str>> + use<'a>> {
        Some(self.proof_keys_below(who, bound)?.map(|raw| self.ids.decode(raw)))
    }

    pub fn visit_proof_ids_below(&self, who: &str, bound: usize, mut visit: impl FnMut(&str)) -> Option<()> {
        let mut buffer = String::new();
        for raw in self.proof_keys_below(who, bound)? {
            visit(self.ids.expand_into(raw, &mut buffer));
        }
        Some(())
    }

    fn proof_keys_below<'a>(&'a self, who: &str, bound: usize) -> Option<impl Iterator<Item = &'a str> + use<'a>> {
        if self.rebuild || !self.changed.is_empty() {
            return None;
        }
        let left = bound - self.lists.prefix_len("p ", bound);
        if left == 0 || self.lists.prefix_len(&format!("v {who} "), left) == left {
            return None;
        }
        let assigned = self.list_keys(&format!("verify {who}"), "");
        Some(self.list_keys("proof", "").chain(assigned).map(|key| key.rsplit(' ').next().unwrap()))
    }

    pub fn proof_views<'a>(
        &'a self,
        who: &str,
        from: &str,
    ) -> impl Iterator<Item = (Name, Name, Claim<&'a str>)> + use<'a> {
        let assigned = self.positions(&format!("verify {who}"), from);
        let mut read = self.open.views();
        merge(assigned, self.positions("proof", from), |a, b| a.0 <= b.0).filter_map(move |(place, id)| {
            let c = read(&id)?;
            Some((place, id, c))
        })
    }

    pub fn proof_ids<'a>(
        &'a self,
        who: &'a str,
        assigned: bool,
        most: u64,
    ) -> impl Iterator<Item = (std::borrow::Cow<'a, str>, &'a str)> + 'a {
        self.proof_rewards(who, assigned, most).map(|(id, proof, _)| (id, proof))
    }

    pub fn proof_rewards<'a>(
        &'a self,
        who: &'a str,
        assigned: bool,
        most: u64,
    ) -> impl Iterator<Item = (std::borrow::Cow<'a, str>, &'a str, Purse)> + 'a {
        self.proof_offers(who, assigned, most).map(|(id, c)| (id, c.proof, c.reward))
    }

    pub fn proof_offers<'a>(
        &'a self,
        who: &'a str,
        assigned: bool,
        most: u64,
    ) -> impl Iterator<Item = (std::borrow::Cow<'a, str>, Claim<&'a str>)> + 'a {
        let list = if assigned { format!("verify {who}") } else { "proof".to_owned() };
        let mut read = self.open.views();
        self.list_keys(&list, &price_key(most.min(1_000_000_000))).filter_map(move |key| {
            let id = self.ids.decode(key.rsplit(' ').next()?);
            let c = read(&id)?;
            (c.payer != who).then_some((id, c))
        })
    }

    pub fn ranked_proof_offers<'a>(
        &'a self,
        who: &'a str,
    ) -> impl Iterator<Item = (std::borrow::Cow<'a, str>, Claim<&'a str>)> + 'a {
        merge(self.proof_offers(who, true, u64::MAX), self.proof_offers(who, false, u64::MAX), |a, b| {
            a.1.amount >= b.1.amount
        })
    }

    fn dense_market(&self, who: &str, public: bool, assigned: bool) -> bool {
        let bound = self.open.rows.scan_bound().div_ceil(4);
        let open = if public { self.lists.prefix_len("p ", bound) } else { 0 };
        open == bound || (assigned && self.lists.prefix_len(&format!("v {who} "), bound - open) == bound - open)
    }

    pub fn dense_offers<'a>(
        &'a self,
        who: &'a str,
        public: bool,
        assigned: bool,
        matches: Option<usize>,
    ) -> Option<impl Iterator<Item = (&'a str, Claim<&'a str>)> + 'a> {
        let dense = matches
            .map_or_else(|| self.dense_market(who, public, assigned), |n| n >= self.open.rows.scan_bound().div_ceil(4));
        dense.then(|| {
            let borrow = self.open.scan_borrower();
            self.open.rows.entry_views(OpenRow::borrowed).filter_map(move |(id, row)| {
                let c = row.expect("same claim layout").0;
                let visible = if c.by.is_empty() { public } else { assigned && c.by == who };
                (visible && c.phase == Phase::Offered && !c.proof.is_empty() && c.payer != who).then(|| (id, borrow(c)))
            })
        })
    }

    pub fn demand_views<'a>(&'a self, who: &'a str) -> (bool, impl Iterator<Item = Claim<&'a str>> + 'a) {
        let payer_keys = self.payer_keys(who);
        let grouped = payer_keys.is_some();
        let eligible =
            move |c: &Claim<&str>| c.phase == Phase::Offered && !c.proof.is_empty() && (c.by.is_empty() || c.by == who);
        let jobs: Box<dyn Iterator<Item = Claim<&'a str>> + 'a>;
        let keys: Box<dyn Iterator<Item = &'a str> + 'a> = if let Some(all) = payer_keys {
            Box::new(all)
        } else {
            let assigned = format!("verify {who}");
            if self.dense_market(who, true, true) {
                jobs = Box::new(self.open.values().filter(eligible));
                return (false, jobs);
            }
            Box::new(self.list_keys(&assigned, "").chain(self.list_keys("proof", "")))
        };
        let mut read = self.open.views();
        let mut id = String::new();
        jobs = Box::new(
            keys.filter_map(move |key| read(self.ids.expand_into(key.rsplit(' ').next()?, &mut id))).filter(eligible),
        );
        (grouped, jobs)
    }

    fn payer_keys<'a>(&'a self, who: &str) -> Option<impl Iterator<Item = &'a str> + use<'a>> {
        let assigned = format!("v {who} ");
        let count = |limit| self.lists.prefix_len("p ", limit) + self.lists.prefix_len(&assigned, limit);
        if count(128) < 128 {
            return None;
        }
        let mine = || self.lists.from("m ").take_while(|(k, ())| k.starts_with("m "));
        let mut previous = "";
        let mut distinct = 0;
        for (key, ()) in mine().take(128) {
            let payer = key.split(' ').nth(1)?;
            if payer != previous {
                distinct += 1;
                previous = payer;
            }
        }
        if distinct < 16 {
            return None;
        }
        let n = count(usize::MAX);
        let max = n + n / 4;
        if self.lists.prefix_len("m ", max + 1) > max {
            return None;
        }
        Some(mine().map(|(key, ())| key))
    }

    pub fn work(&self, who: &str) -> impl Iterator<Item = (Name, Claim)> {
        let most = self.purse(&Place::Person(who.into())).sum() / bond(1);
        let checked = self.offers(who, true, u64::MAX);
        let judged = self.ranked(who, false, most, most);
        merge(checked, judged, |a, b| a.1.amount >= b.1.amount)
    }

    pub(crate) fn ranked(
        &self,
        who: &str,
        proof: bool,
        public: u64,
        assigned: u64,
    ) -> impl Iterator<Item = (Name, Claim)> {
        let (kind, target) = if proof { ("proof", "verify") } else { ("work", "for") };
        let own = self.index(&format!("{target} {who}"), &dear(assigned));
        let all = self.index(kind, &dear(public)).filter(move |(.., c)| c.payer != who);
        merge(own, all, |a, b| a.2.amount >= b.2.amount).map(|(_, id, claim)| (id, claim))
    }

    pub fn phase_totals(&self) -> BTreeMap<&'static str, u64> {
        Phase::ALL
            .into_iter()
            .map(|p| (p, false))
            .chain([(Phase::Disputed, true)])
            .filter_map(|(phase, doubted)| {
                let n = self.state.phase_totals[phase.bucket(doubted)];
                (n != 0).then(|| (phase.label(doubted), n))
            })
            .collect()
    }

    pub fn claims(&self) -> BTreeMap<String, Claim> {
        self.finished().chain(self.open.from("").map(|(id, claim)| (id.to_string(), claim))).collect()
    }

    pub fn bought(&self, payer: &str) -> impl Iterator<Item = (String, Claim)> {
        self.over.of(0, payer).map(|(id, r)| (id, r.into()))
    }

    fn purchase_totals(&self, payer: &str) -> Purchases {
        self.purchases.get(payer).unwrap_or_else(|| {
            let mut totals = Purchases::default();
            if let Some((_, claim)) = self.bought(payer).next() {
                totals.record(&claim);
            }
            totals
        })
    }

    pub fn committed(&self, payer: &str) -> u64 {
        self.committed.get(payer).unwrap_or(0)
    }

    pub fn usage(&self, payer: &str) -> lines::Value {
        let totals = self.purchase_totals(payer);
        lines::json!({"payer":payer,"day":self.day,"paid_jobs":totals.jobs,"gross_rewards":totals.gross,"last_paid_day":totals.last})
    }

    pub fn ordered<'a>(&'a self, maker: &str, product: &str) -> impl Iterator<Item = (String, Claim)> + use<'a> {
        self.over.of(2, &name!("{maker} {product}")).map(|(id, r)| (id, r.into()))
    }

    pub fn last_order(&self, payer: &str, maker: &str, product: &str) -> Option<Phase> {
        let mut purchases = self.over.rows_of(0, payer);
        let mut orders = self.over.rows_of(2, &name!("{maker} {product}"));
        while let (Some(mut purchase), Some(mut order)) = (purchases.next(), orders.next()) {
            for _ in 0..16 {
                match purchase.cmp(&order) {
                    std::cmp::Ordering::Greater => purchase = purchases.next()?,
                    std::cmp::Ordering::Less => order = orders.next()?,
                    std::cmp::Ordering::Equal => break,
                }
            }
            let (id, receipt) = self.over.entry_view::<Receipt<&str>>(purchase.min(order))?;
            if receipt.payer == payer
                && receipt.by == maker
                && Self::suffix(id) == product
                && matches!(receipt.phase, Phase::Paid | Phase::Ignored | Phase::Refuted)
            {
                return Some(receipt.phase);
            }
        }
        None
    }

    pub fn failed(&self, maker: &str, product: &str) -> u64 {
        self.lost.get(&name!("{maker} {product}")).unwrap_or(0)
    }

    pub fn undecided(&self, payer: &str) -> u64 {
        self.undecided.get(payer).unwrap_or(0)
    }

    pub fn lost(&self, maker: &str) -> u64 {
        self.lost.get(maker).unwrap_or(0)
    }

    pub fn called(&self, start: &str) -> impl Iterator<Item = (String, Claim)> {
        let is_called =
            move |id: &str| id.strip_prefix(start).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'));
        let open = self.open.from(start).take_while(move |(id, _)| id.starts_with(start));
        let open = open.map(|(id, claim)| (id.to_string(), claim));
        open.chain(self.over.of(1, first(start)).map(|(id, r)| (id, r.into()))).filter(move |(id, _)| is_called(id))
    }

    pub fn due<N>(claim: &Claim<N>) -> u64 {
        claim.since + if claim.phase == Phase::Disputed && !claim.is_doubted { JUDGE_WINDOW } else { WINDOW }
    }

    fn put(&mut self, place: &Place, about: &mut Option<(Name, Claim)>, change: impl Fn(&mut Purse)) {
        match place {
            Place::Person(who) => {
                self.mark_activity(who);
                self.people.update(who.clone(), |there| {
                    let mut purse = there.unwrap_or_default();
                    change(&mut purse);
                    *there = Some(purse).filter(|purse| purse.sum() > 0);
                })
            }
            Place::Reward(id) | Place::Bond(id) | Place::Stake(id) => match about {
                Some((name, claim)) if name == id => claim.held(place).into_iter().for_each(change),
                _ => self.open.rows.update(id.clone(), |claim| {
                    claim.iter_mut().filter_map(|claim| claim.0.held(place)).for_each(change);
                }),
            },
            Place::Fees => change(&mut self.state.fees),
            Place::Expired => change(&mut self.state.expired),
            Place::Withdrawn => change(&mut self.state.withdrawn),
        }
    }

    fn change(&self, line: &str, buffer: &mut Name) -> Result<Change, String> {
        let mut fields = [""; 8];
        let words = events::words_in(&EVENTS, line, &mut fields)?;
        let mut existing = |id: &str, wanted: Phase| {
            let claim = self.find_into(id, buffer).ok_or_else(|| format!("there is no claim {id}"))?;
            if matches!(words.first(), Some(&"prove" | &"reuse")) && claim.proof.is_empty() {
                return Err(format!("{id} has no hash, so people have to judge it: claim it"));
            }
            let leaves = claim.phase == Phase::Funding && words.first() == Some(&"cancel");
            if claim.phase == wanted || leaves {
                Ok(claim)
            } else {
                Err(format!("{id} is {:?}, not {wanted:?}", claim.phase))
            }
        };
        let person = |who: &str| Place::Person(who.into());
        let debit = |who: &str, amount: u64| {
            let mut purse = self.people.get(who).unwrap_or_default();
            let has = purse.sum();
            let paid = purse.take(amount).ok_or_else(|| format!("{who} has only {has}"))?;
            Ok::<_, String>((paid, purse))
        };
        let spend = |who: &str, amount| debit(who, amount).map(|(paid, _)| paid);
        let new = |payer: &str, by: &str, amount: u64| {
            let (payer, by, offered, since) = (payer.into(), by.into(), self.day, self.day);
            Claim { payer, by, amount, offered, since, ..Claim::default() }
        };
        let given = |name: &[&str], payer: &str, by: &str, amount: u64| {
            let Some(name) = name.first() else { return Ok(None) };
            let same = |c: &Claim| c.phase == Phase::Given && (&*c.payer, &*c.by, c.amount) == (payer, by, amount);
            match self.find(name) {
                Some(claim) if same(&claim) => Err(format!("{name} is done already, on day {}", claim.since)),
                Some(_) => Err(format!("{name} is something else: nothing was done, so take another name")),
                None => Ok(Some((Name::from(*name), Claim { phase: Phase::Given, ..new(payer, by, amount) }))),
            }
        };
        let mut change = Change::default();
        match words[..] {
            [] => {}
            ["grant", who, n] => {
                change.issued = Some((person(who), Purse { free: amount(n)?, earned: 0 }));
            }
            ["deposit", who, n, ref name @ ..] => {
                let earned = amount(n)?;
                change.claim = given(name, "", who, earned)?;
                change.issued = Some((person(who), Purse { free: 0, earned }));
            }
            ["pay", from, to, n, ref name @ ..] => {
                change.claim = given(name, from, to, amount(n)?)?;
                if from == to {
                    return Err(format!("{from} can't pay themself"));
                }
                let paid = spend(from, more_than_fee(n)?)?;
                change.moves = hand_over(person(from), to, paid).into();
            }
            ["withdraw", who, n, ref name @ ..] => {
                let earned = amount(n)?;
                change.claim = given(name, who, "", earned)?;
                let (has, part) = (self.purse(&person(who)), Purse { free: 0, earned });
                if part.earned > has.earned {
                    return Err(format!("{who} can withdraw only {}; {} are free tokens", has.earned, has.free));
                }
                change.moves = vec![(person(who), Place::Withdrawn, part)];
            }
            ["offer", id, payer, n, ref rest @ ..] if rest.len() < 3 => {
                let (proof, by) = match rest.split_last() {
                    Some((last, by)) if is_proof(last) => (self.proof(last)?, by),
                    _ => ("", rest),
                };
                if by.len() > 1 {
                    return Err(format!("{} isn't a hash: sha256- and 64 of 0-9 and a-f", by[1]));
                }
                let by = by.first().map_or("", |by| *by);
                if by == payer {
                    return Err(format!("{payer} can't work for themself"));
                }
                if self.has(id) {
                    return Err(format!("there is a claim {id} already"));
                }
                let (reward, remaining) = debit(payer, more_than_fee(n)?)?;
                change.remaining = Some((payer.into(), remaining));
                let mut claim = Claim { reward, ..new(payer, by, reward.sum()) };
                if !proof.is_empty() {
                    buffer.clear();
                    buffer.push_str(proof);
                    claim.proof = std::mem::take(buffer);
                }
                change.claim = Some((id.into(), claim));
            }
            ["cancel", id, who] => {
                let mut claim = existing(id, Phase::Offered)?;
                let may_refuse = claim.proof.is_empty()
                    && (spend(&claim.by, bond(claim.amount)).is_err() || self.undecided(&claim.payer) > 0);
                if who != claim.payer && !(who == claim.by && may_refuse) {
                    let payer = claim.payer;
                    return Err(format!("only {payer} can cancel {id}, or whom it is for if they lack the bond"));
                }
                let is_offered = claim.phase == Phase::Offered;
                if let Some(fund) = self.fund_of(id).filter(|_| is_offered) {
                    return Err(format!("order_reserved: {} reserved {id} with {fund}", claim.by));
                }
                let is_late = is_offered && !claim.by.is_empty() && !may_refuse && self.day > claim.since;
                (claim.phase, claim.since) = (if is_late { Phase::Ignored } else { Phase::Cancelled }, self.day);
                change.moves = vec![(Place::Reward(id.into()), person(&claim.payer), claim.reward)];
                change.claim = Some((id.into(), claim));
            }
            ["claim", id, who, ref content @ ..] if content.len() < 2 => {
                let mut claim = existing(id, Phase::Offered)?;
                if who == claim.payer {
                    return Err(format!("{who} can't claim their own offer"));
                }
                if !claim.by.is_empty() && claim.by != who {
                    return Err(format!("{id} is offered to {} only", claim.by));
                }
                if !claim.proof.is_empty() {
                    return Err(format!("{id} needs no claim: prove it"));
                }
                let bond = bond(claim.amount);
                let (bond, remaining) = debit(who, bond).map_err(|e| format!("{e}, and the bond is {bond}"))?;
                change.remaining = Some((who.into(), remaining));
                claim.bond = bond;
                (claim.by, claim.phase, claim.since) = (who.into(), Phase::Open, self.day);
                change.brings = content.first().map(|content| check::bytes(content)).transpose()?.is_some();
                change.claim = Some((id.into(), claim));
            }
            [event @ ("prove" | "reuse"), id, who, content] => {
                let mut claim = existing(id, Phase::Offered)?;
                if who == claim.payer || !claim.by.is_empty() && claim.by != who {
                    return Err(format!("{id} isn't for {who} to prove"));
                }
                if event == "reuse" {
                    let mut recent = self.recent_sources.lock().unwrap();
                    let cached = recent.iter().find(|s| s.id == content && s.maker == who && s.proof == claim.proof);
                    claim.content = Some(if let Some(source) = cached {
                        source.at
                    } else {
                        let source = existing(content, Phase::Paid)?;
                        let Some(at) = source.content.filter(|_| source.by == who && source.proof == claim.proof)
                        else {
                            return Err(format!("{content} needs a paid proof by {who} with the same check as {id}"));
                        };
                        if recent.len() == 4 {
                            recent.remove(0);
                        }
                        recent.push(Origin { id: content.into(), maker: source.by, proof: source.proof, at });
                        at
                    });
                } else {
                    if !self.is_right(&claim.proof, &check::bytes(content)?)? {
                        let wanted = self.rules(&claim.proof).unwrap_or(claim.proof.to_string());
                        return Err(format!("this isn't what {id} wants, which is {wanted}"));
                    }
                    change.brings = true;
                }
                change.proof_target = Some(claim.by);
                (claim.by, claim.phase, claim.since) = (who.into(), Phase::Paid, self.day);
                change.claim = Some((id.into(), claim));
            }
            ["check", program] => {
                let bytes = check::bytes(program)?;
                check::valid(&bytes)?;
                change.check = Some((check::hash(&bytes), program.into()));
            }
            ["judge", who] => change.judge = Some(who.into()),
            [event @ ("dispute" | "clear" | "refute"), id, who] => {
                let wanted = if event == "dispute" { Phase::Open } else { Phase::Disputed };
                let mut claim = existing(id, wanted)?;
                if who == claim.by || event != "dispute" && claim.people().iter().any(|name| **name == *who) {
                    return Err(format!("{who} has a part in {id}, and can't {event} it"));
                }
                let has_lapsed = !claim.disputed_by.is_empty() && claim.judged_by.is_empty();
                if event == "dispute" && has_lapsed && who != claim.payer {
                    return Err(format!(
                        "no judge answered {} about {id}, and now only {} can dispute it",
                        claim.disputed_by, claim.payer
                    ));
                }
                if event != "dispute" && !self.judges.contains(who) {
                    return Err(format!("{who} isn't a judge"));
                }
                let has_others =
                    self.judges.iter().any(|judge| judge != who && claim.people().iter().all(|part| *part != judge));
                if event != "dispute" && claim.judged_by == who && has_others {
                    return Err(format!("{who} has judged {id}, and now it needs another judge"));
                }
                match event {
                    "dispute" => {
                        (claim.phase, claim.since, claim.disputed_by) = (Phase::Disputed, self.day, who.into());
                        change.moves = vec![(person(who), Place::Stake(id.into()), spend(who, claim.amount)?)];
                    }
                    "clear" => {
                        (claim.phase, claim.since) = (Phase::Open, self.day);
                        (claim.judged_by, claim.is_doubted) = (who.into(), false);
                        change.moves = hand_over(Place::Stake(id.into()), &claim.by, claim.stake).into();
                        pay_judge(&mut change.moves, who, claim.amount);
                    }
                    _ if has_others && !claim.is_doubted => {
                        (claim.judged_by, claim.is_doubted, claim.since) = (who.into(), true, self.day);
                    }
                    _ => {
                        (claim.phase, claim.since) = (Phase::Refuted, self.day);
                        change.moves =
                            refute(id, &claim, &[who, &claim.judged_by][..1 + usize::from(claim.is_doubted)]);
                    }
                }
                change.claim = Some((id.into(), claim));
            }
            ["accept", id, who] => {
                let claim = self.find(id).ok_or(format!("there is no claim {id}"))?;
                let is_objected = claim.phase == Phase::Disputed && claim.disputed_by != who && !claim.is_doubted;
                if who != claim.payer || claim.phase != Phase::Open && !is_objected {
                    return Err(format!(
                        "{who} can't accept {id}: only who pays for it can, unless they or a judge object"
                    ));
                }
                let back = (Place::Stake(id.into()), Place::Person(claim.disputed_by.clone()), claim.stake);
                change = Self::end(id, Claim { phase: Phase::Open, ..claim }.ending(self.day));
                change.moves.extend(is_objected.then_some(back));
            }
            ["join", id, who, fund, target, closes, due, earned] => {
                change.fund = Some(self.join(id, who, fund, [target, closes, due, earned])?.into());
            }
            ["reserve", fund, who, request] => change.fund = Some(self.reserve(fund, who, request)?.into()),
            ["day"] => change.day = true,
            ["season"] => {
                if self.issued.free == self.expired.free {
                    return Ok(change);
                }
                let free = self.places().filter(|(place, purse)| *place != Place::Expired && purse.free > 0);
                let ended = free.map(|(place, p)| (place, Place::Expired, Purse { free: p.free, earned: 0 }));
                change.moves = ended.collect();
                change.expires_rewards = change.moves.iter().any(|(from, ..)| matches!(from, Place::Reward(_)));
            }
            _ => return Err(format!("{line}: this means nothing yet")),
        }
        Ok(change)
    }

    pub fn proof<'a>(&self, word: &'a str) -> Result<&'a str, String> {
        let is_hex = |c: u8| c.is_ascii_digit() || (b'a'..=b'f').contains(&c);
        match word.split_once('-') {
            Some((_, hash)) if hash.len() != 64 || !hash.bytes().all(is_hex) => {
                Err(format!("{word} has no hash: 64 of 0-9 and a-f"))
            }
            Some(("sha256", _)) => Ok(word),
            Some(("check", hash)) if self.checks.contains_key(hash) => Ok(word),
            _ => Err(format!("the program of {word} isn't here: add `check HEX`")),
        }
    }

    pub(crate) fn prefix(&self, end: u64) -> Result<(u64, String), String> {
        use sha2::{Digest, Sha256};
        let mut hash = Sha256::new();
        let text = self.text.as_ref().ok_or("no document")?;
        let at = text.lines(0..end, |at, line| {
            hash.update(at.to_le_bytes());
            hash.update(line);
        });
        Ok((at.map_err(|e| e.to_string())?, lines::to_hex(&hash.finalize())))
    }

    pub(crate) fn finished(&self) -> impl Iterator<Item = (String, Claim)> {
        self.over.all().map(|(id, r)| (id, r.into()))
    }

    pub fn content(&self, id: &str) -> Result<String, String> {
        let at = self
            .find(id)
            .and_then(|claim| claim.content)
            .ok_or_else(|| format!("{id} brought no text: `claim {id}` says what became of it"))?;
        let line = self.text.as_ref().ok_or("no document")?.line(at).map_err(|e| e.to_string())?;
        let digits = events::words_in(&EVENTS, &line, &mut [""; 6])?.get(3).copied().unwrap_or_default();
        Ok(String::from_utf8(check::bytes(digits)?).unwrap_or_else(|_| digits.to_owned()))
    }

    pub fn has_text_rules(&self, proof: &str) -> bool {
        proof.strip_prefix("check-").and_then(|hash| self.checks.get(hash)).is_some_and(|hex| !hex.starts_with("00"))
    }

    pub fn rules(&self, proof: &str) -> Option<String> {
        let program = check::bytes(self.checks.get(proof.strip_prefix("check-")?)?).ok()?;
        check::rules(&program).map(str::to_string)
    }

    fn validate_draft(bytes: usize) -> Result<(), String> {
        let max = crate::rules::PROOF_BYTES;
        if bytes as u64 > max {
            return Err(format!("this has more than {max} bytes"));
        }
        Ok(())
    }

    pub fn draft_parts<'a>(
        &'a self,
        prefix: &'a str,
        texts: &'a [&str],
        suffix: &'a str,
    ) -> Result<impl Fn(&str) -> Option<usize> + 'a, (usize, String)> {
        self.draft_parts_within(prefix, texts, suffix, None)
    }

    /// As [`Ledger::draft_parts`]. A None says nothing once `work` is spent.
    pub fn draft_parts_within<'a>(
        &'a self,
        prefix: &'a str,
        texts: &'a [&str],
        suffix: &'a str,
        work: Option<&'a Work>,
    ) -> Result<impl Fn(&str) -> Option<usize> + 'a, (usize, String)> {
        let shared = prefix.len().saturating_add(suffix.len());
        let mut longest = 0;
        for (i, text) in texts.iter().enumerate() {
            let size = shared.saturating_add(text.len());
            Self::validate_draft(size).map_err(|e| (i, e))?;
            longest = longest.max(size);
        }
        Ok(move |proof: &str| {
            let program = check::bytes(self.checks.get(proof.strip_prefix("check-")?)?).ok()?;
            let rules = Rules::read(check::rules(&program)?).ok()?;
            let accepts = |text: &str| work.is_none_or(|w| w.take(rules.count(), text.len())) && rules.accept(text);
            if shared == 0 || texts.is_empty() {
                return texts.iter().position(|text| accepts(text));
            }
            let mut joined = String::with_capacity(longest);
            joined.push_str(prefix);
            texts.iter().position(|part| {
                joined.truncate(prefix.len());
                joined.push_str(part);
                joined.push_str(suffix);
                accepts(&joined)
            })
        })
    }

    pub fn draft<'a>(&'a self, text: &'a str) -> Result<impl FnMut(&str) -> Option<bool> + 'a, String> {
        self.draft_within(text, None)
    }

    /// As [`Ledger::draft`]. A None says nothing once `work` is spent.
    pub fn draft_within<'a>(
        &'a self,
        text: &'a str,
        work: Option<&'a Work>,
    ) -> Result<impl FnMut(&str) -> Option<bool> + 'a, String> {
        Self::validate_draft(text.len())?;
        let mut digest = None;
        let mut checks = HashMap::<Name, Option<bool>>::new();
        Ok(move |proof: &str| {
            if let Some(hash) = proof.strip_prefix("sha256-") {
                return Some(hash == digest.get_or_insert_with(|| check::hash(text.as_bytes())).as_str());
            }
            if let Some(result) = checks.get(proof) {
                return *result;
            }
            if work.is_some_and(Work::is_spent) {
                return None;
            }
            let rules = self.rules(proof);
            let rules = rules.filter(|rules| work.is_none_or(|w| w.take(rules.split(';').count(), text.len())));
            let result = rules.and_then(|rules| crate::rule::accept(&rules, text).ok());
            checks.insert(proof.into(), result);
            result
        })
    }

    /// Takes from `work` what [`Ledger::attempt`] needs for a text of so many bytes, unless too little is left.
    pub fn may_attempt(&self, proof: &str, bytes: usize, work: &Work) -> bool {
        if !proof.starts_with("check-") {
            return true;
        }
        match self.rules(proof) {
            Some(rules) => work.take(rules.split(';').count(), bytes),
            None => work.take(1, crate::rules::CHECK_STEPS as usize),
        }
    }

    pub fn attempt(&self, id: &str, content: &str) -> Result<bool, String> {
        let claim = self.find(id).ok_or(format!("there is no claim {id}"))?;
        if claim.proof.is_empty() {
            return Err(format!("{id} has no hash, so people have to judge it"));
        }
        self.is_right(&claim.proof, &check::bytes(content)?)
    }

    fn is_right(&self, proof: &str, content: &[u8]) -> Result<bool, String> {
        match proof.split_once('-') {
            Some(("check", hash)) => {
                let program = self.checks.get(hash).ok_or("the program is gone")?;
                check::accepts(&check::bytes(program)?, content)
            }
            _ => Ok(proof == format!("sha256-{}", check::hash(content))),
        }
    }

    fn end(id: &str, claim: Claim) -> Change {
        let moves = match claim.phase {
            Phase::Offered => Vec::new(),
            Phase::Cancelled | Phase::Ignored => {
                vec![(Place::Reward(id.into()), Place::Person(claim.payer.clone()), claim.reward)]
            }
            Phase::Refuted => refute(id, &claim, &[&claim.judged_by]),
            Phase::Open => vec![(Place::Stake(id.into()), Place::Person(claim.disputed_by.clone()), claim.stake)],
            Phase::Lapsed => claim
                .places(id)
                .into_iter()
                .zip(claim.people())
                .map(|((place, part), who)| (place, Place::Person(who.clone()), part))
                .collect(),
            Phase::Paid => Vec::new(),
            _ => unreachable!("only the outcomes of ending"),
        };
        Change { moves, claim: Some((id.into(), claim)), ..Change::default() }
    }

    fn prepare_lists(&mut self) {
        let n = self.changed.len();
        let recycle = !self.ids.ranges.is_empty() && self.ids.dictionary.retired >= self.ids.ranges.len().div_ceil(2);
        let doubled = self.ids.ranges.len() * 2;
        let expand = n >= 1024 && doubled != 0 && self.open.rows.prefix_len("", doubled) == doubled;
        if expand || recycle || (n >= 1024 && self.lists.prefix_len("a ", n + 1) <= n) {
            self.changed = HashMap::new();
            self.rebuild = true;
        }
    }
}

impl lines::Document for Ledger {
    const VALIDATES_ON_ADD: bool = true;
    const SOURCE: &'static str = env!("SOURCE");
    const LONGEST_LINE: usize = crate::LINE_BYTES;

    fn new(text: Text) -> Self {
        Ledger { text: Some(text), ..Ledger::default() }
    }

    fn text(&mut self) -> &mut Text {
        self.text.get_or_insert(Text::Memory(String::new()))
    }

    fn check(&self, line: &str) -> Result<(), String> {
        self.change(line, &mut Name::default()).map(|_| ())
    }

    fn resume_from(&mut self, previous: &mut Self) -> bool {
        // Only after an append that failed is it known which lines `previous` has and `self` has not.
        let append = previous.append();
        let sessions = previous.sessions.get_mut().unwrap();
        let offers = previous.offers_since.get_mut().unwrap();
        if append.is_none() && (!sessions.others.is_empty() || offers.is_some()) {
            return false;
        }
        sessions.flush();
        let mut others = std::mem::take(&mut sessions.others);
        let mut active = Watches {
            cursor: 0,
            phases: previous.watch.get_mut().unwrap().take(),
            activity: previous.activity_watch.get_mut().unwrap().take(),
            offers: offers.take(),
            outgrown: previous.outgrown_offers.take(),
        };
        for watches in others.values_mut().chain([&mut active]) {
            watches.resume(self, append);
        }
        let current = sessions.current;
        let sessions = self.sessions.get_mut().unwrap();
        (sessions.current, sessions.others) = (current, others);
        sessions.flush();
        *self.watch.get_mut().unwrap() = active.phases;
        *self.activity_watch.get_mut().unwrap() = active.activity;
        *self.offers_since.get_mut().unwrap() = active.offers;
        if let Some(end) = append {
            // A claim that only the failed append changed is visited too, and is found as it was.
            let outgrown = previous.outgrown_claims.take().filter(|(at, _)| *at == end).map(|(_, claims)| claims);
            *self.tracked.get_mut().unwrap() = previous.tracked.get_mut().unwrap().take().or(outgrown);
        }
        true
    }

    fn prepare_batch<'a>(&mut self, verbs: impl Iterator<Item = &'a str>) {
        self.prepare_append(verbs);
    }

    fn prepare_append<'a>(&mut self, statements: impl Iterator<Item = &'a str>) {
        let (mut payments, mut key_bytes) = (0, 0usize);
        for statement in statements {
            let width = if let Some(("reuse" | "prove", rest)) = statement.split_once(' ') {
                rest.split_once(' ').map_or(rest.len(), |(key, _)| key.len())
            } else {
                let mut words = statement.split_whitespace();
                if !matches!(words.next(), Some("reuse" | "prove")) {
                    return;
                }
                words.next().map_or(0, str::len)
            };
            key_bytes = key_bytes.saturating_add(width);
            payments += 1;
        }
        if payments < 1023 || self.rebuild {
            return;
        }
        let limit = payments * 2 + 1;
        if self.open.rows.prefix_len("", limit + 1) > limit {
            return;
        }
        self.changed = HashMap::new();
        self.rebuild = true;
        if self.lists.prefix_len("due ", 1) == 0 {
            self.lists = Map::default();
            self.ids = ListIds::default();
        }
        self.over.prefetch_appends(payments);
        self.over.reserve_appends(payments, key_bytes);
    }

    fn settle(&mut self) {
        self.prepare_lists();
        if std::mem::take(&mut self.rebuild) {
            let count = self.open.rows.prefix_len("", usize::MAX);
            let (ids, ranks) = ListIds::choose(&self.open.rows, count);
            self.ids = ids;
            let lists = if self.ids.dictionary.prefixes.len() > 1 { 5 } else { 4 };
            let lists = Map::build_set(count * lists, |add| {
                let mut n = 0;
                for (id, OpenRow(claim)) in self.open.rows.from("") {
                    let short = if ranks {
                        Some(self.ids.append(id))
                    } else if self.ids.dictionary.prefixes.is_empty() {
                        None
                    } else {
                        let prefixes = &self.ids.dictionary.prefixes;
                        while n < prefixes.len() && prefixes[n].as_str() <= id {
                            n += 1;
                        }
                        Some(self.ids.encode_prefix(id, n))
                    };
                    let id = short.as_deref().unwrap_or(id);
                    if let Some(due) = claim.due(id) {
                        add(format_args!("{due}"));
                    }
                    claim.each_list(id, add);
                }
            });
            self.replace_lists(lists);
            return;
        }
        for (id, before) in std::mem::take(&mut self.changed) {
            let after = self
                .open
                .get(&id)
                .map_or(Vec::new(), |claim| claim.lists(self.ids.encode(&id).as_deref().unwrap_or(&id)));
            before.iter().filter(|place| !after.contains(place)).for_each(|place| self.lists.remove(place));
            after.into_iter().filter(|place| !before.contains(place)).for_each(|place| self.list_place(place));
        }
    }

    fn parts(&mut self) -> Vec<&mut dyn Part> {
        self.audited.take();
        self.prepare_lists();
        if std::mem::take(&mut self.is_swept) {
            // As if the keys that were swept out had only been marked, and left with this packing.
            self.lists.retain_keys(|_| true);
        }
        self.listed = 0;
        let mut parts = self.over.parts();
        parts.extend(self.people.parts());
        parts.extend(self.purchases.parts());
        parts.extend(self.committed.parts());
        parts.extend(self.sources.parts());
        parts.push(&mut self.source_rows);
        parts.extend(self.funds.parts());
        parts.extend(self.fund_lists.parts());
        parts.extend(self.undecided.parts());
        parts.extend(self.lost.parts());
        parts.extend(self.open.rows.parts());
        parts.push(&mut self.open.proofs);
        parts.push(&mut self.open.counts);
        parts.extend(self.lists.parts());
        parts.push(&mut self.ids.dictionary);
        parts.push(&mut self.ids.ranges);
        parts.push(&mut self.ids.bytes);
        parts.push(&mut self.state);
        parts
    }

    fn signer<'a>(&self, line: &'a str) -> Signer<'a> {
        events::signer(&EVENTS, line)
    }

    fn add(&mut self, at: u64, line: &str) -> Result<(), String> {
        let mut buffer = std::mem::take(&mut self.open.proof_buffer);
        let change = self.change(line, &mut buffer);
        self.open.proof_buffer = buffer;
        let mut change = change?;
        if let Some((_, claim)) = change.claim.as_mut().filter(|_| change.brings) {
            claim.content = Some(at);
        }
        let (mut batch, mut kept) = (lines::Batch::default(), 0);
        let mut prepare = |id: Name, mut claim: Claim| {
            kept += usize::from(claim.archive(|receipt| batch.push(receipt))?.is_some());
            let ending = if claim.phase == Phase::Paid {
                Ending::Pay(Payment::new(claim))
            } else {
                Ending::Other(Box::new(claim))
            };
            Ok::<_, String>((id, ending))
        };
        // Most ledgers have none, and pay nothing for them when a day or a season ends.
        let has_funds = (change.day || change.expires_rewards) && !self.funds.is_empty();
        let mut ended: Vec<_> = if change.day {
            let day = self.day + 1;
            let prefix = format!("due {day:010} ");
            let due = self.lists.prefix_len(&prefix, usize::MAX);
            self.over.prefetch_appends(due);
            if due == 0 {
                Vec::new()
            } else if due >= 1024 && self.open.rows.prefix_len("", due * 2 + 1) <= due * 2 {
                let mut ended = Vec::with_capacity(due);
                for (id, claim) in self.open.from("") {
                    if claim.deadline() == Some(day) {
                        ended.push(prepare(id.into(), claim.ending(day))?);
                    }
                }
                debug_assert_eq!(ended.len(), due);
                ended
            } else {
                let mut read = self.open.rows.views(OpenRow::clone);
                let mut ended = Vec::with_capacity(due);
                for (key, ()) in self.lists.from(&prefix).take(due) {
                    let raw = key.strip_prefix(&prefix).ok_or("inconsistent deadline index")?;
                    let id = self.ids.decode(raw);
                    let OpenRow(claim) = read(&id).map_err(|e| e.to_string())?.ok_or("missing scheduled claim")?;
                    if claim.deadline() != Some(day) {
                        return Err("inconsistent claim deadline".into());
                    }
                    ended.push(prepare(id.into(), self.open.expand(claim).ending(day))?);
                }
                ended
            }
        } else if change.expires_rewards && !has_funds {
            self.settle();
            self.list("offers", "")
                .filter(|(.., claim)| claim.reward.earned < claim.amount)
                .map(|(_, id, mut claim)| {
                    claim.reward.free = 0;
                    prepare(id, claim.ending(self.day))
                })
                .collect::<Result<_, _>>()?
        } else {
            Vec::new()
        };
        if has_funds {
            if change.expires_rewards {
                self.settle();
            }
            for (id, claim) in if change.day { self.day_endings() } else { self.season_endings() } {
                ended.push(prepare(id, claim)?);
            }
        }
        let mut ready = batch.ready(kept)?;
        let archive = match &mut change.claim {
            Some((_, claim)) => claim.archive(|claim| self.over.prepare_next(claim))?,
            None => None,
        };
        let fund = change.fund.take();
        let funded = fund.as_ref().map_or(&[][..], |fund| &fund.2);
        self.track_edits(
            change
                .claim
                .as_ref()
                .map(|(id, _)| (id, change.proof_target.take()))
                .into_iter()
                .chain(ended.iter().map(|(id, _)| (id, None)))
                .chain(funded.iter().map(|(id, _)| (id, None))),
        );
        self.audited.take();
        if change.expires_rewards {
            *self.demand_marker.get_mut().unwrap() = None;
            *self.exact_marker.get_mut().unwrap() = None;
            *self.skipped.get_mut().unwrap() = None;
            let shared = self.demand_pool.get_mut().unwrap();
            if matches!(shared, Shared::Kept(_)) {
                *shared = Shared::Asked;
            }
        }
        let already_removed = change.day
            && ended.len() >= 1024
            && self.changed.is_empty()
            && ended.iter().all(|(_, end)| matches!(end, Ending::Pay(_)))
            && (!self.rebuild || self.open.rows.prefix_len("", ended.len() * 16 + 1) <= ended.len() * 16)
            && self.lists.prefix_len("", ended.len() * 32 + 1) <= ended.len() * 32;
        if already_removed {
            self.state.phase_totals[Phase::Open as usize] -= ended.len() as u64;
        }
        let limit = ended.len() + ended.len() / 8;
        let open = already_removed.then(|| self.open.rows.prefix_len("", limit + 1));
        if open == Some(ended.len()) {
            self.open = OpenClaims::default();
            self.lists = Map::default();
            self.ids = ListIds::default();
        } else if open.is_some_and(|n| self.rebuild || n <= limit) && ended.is_sorted_by(|a, b| a.0 < b.0) {
            let mut paid = ended.iter().peekable();
            self.open.rows.retain_keys(|id| paid.next_if(|(name, _)| name.as_bytes() == id).is_none());
            debug_assert!(paid.next().is_none());
            self.rebuild = true;
            if self.lists.prefix_len("due ", ended.len() + 1) == ended.len() {
                self.lists = Map::default();
                self.ids = ListIds::default();
            } else {
                let today = format!("due {:010} ", self.day + 1);
                self.lists.retain_keys(|key| key.starts_with(b"due ") && !key.starts_with(today.as_bytes()));
            }
        } else if already_removed {
            let paid: HashSet<&[u8]> = ended.iter().map(|(id, _)| id.as_bytes()).collect();
            let first = *paid.iter().min().unwrap();
            let last = *paid.iter().max().unwrap();
            let keep = |id: &[u8]| id < first || id > last || !paid.contains(id);
            self.open.rows.retain_keys(keep);
            if !self.ids.ranges.is_empty() {
                self.ids.dictionary.retired += paid.len();
            }
            let ids = &self.ids;
            self.lists.retain_keys(|key| {
                let raw = key.rsplit(|b| *b == b' ').next().unwrap();
                if ids.plain() { keep(raw) } else { keep(ids.decode(std::str::from_utf8(raw).unwrap()).as_bytes()) }
            });
        }
        if already_removed {
            (self.listed, self.is_swept) = (0, false);
        } else {
            self.is_sweeping = self.sweep(&ended);
        }
        if change.day && has_funds {
            self.end_funds(self.day + 1);
        }
        self.apply(change, Archived::Single(archive));
        if let Some(fund) = fund {
            let (name, fund, orders) = *fund;
            self.put_fund(name, fund, &orders);
            for order in orders {
                self.apply(Change { claim: Some(order), ..Change::default() }, Archived::Single(None));
            }
        }
        let mut ended = ended.into_iter();
        while let Some((id, ending)) = ended.next() {
            match ending {
                Ending::Pay(payment) => {
                    let rest = already_removed.then_some(&mut ended);
                    self.pay(id, payment, Archived::Next(&mut ready), rest);
                }
                Ending::Other(claim) => {
                    if claim.phase == Phase::Offered {
                        // A reserved order goes on with less: it leaves every list of offers, and enters them anew.
                        let out = Claim { phase: Phase::Funding, ..(*claim).clone() };
                        self.apply(
                            Change { claim: Some((id.clone(), out)), ..Change::default() },
                            Archived::Single(None),
                        );
                    }
                    self.apply(Self::end(&id, *claim), Archived::Next(&mut ready))
                }
            }
        }
        self.is_sweeping = false;
        Ok(())
    }
}

impl Ledger {
    fn pay(
        &mut self,
        id: Name,
        payment: Payment,
        mut archived: Archived,
        rest: Option<&mut std::vec::IntoIter<(Name, Ending)>>,
    ) {
        let Payment { by, payer, reward, bond } = payment;
        let product = Self::product(&id, &by);
        let mut credit = self.credit(&id, reward, bond);
        let mut totals = Purchases::default();
        totals.payment(reward.sum(), self.day);
        let prior = archived.commit(&mut self.over, &id, [&payer, first(&id), &product]);
        let removed = rest.is_some();
        if let Some(rest) = rest {
            let suffix = Self::suffix(&id);
            while let Some((next, Ending::Pay(p))) = rest.as_slice().first() {
                if p.by != by || p.payer != payer || Self::suffix(next) != suffix {
                    break;
                }
                let Some((key, Ending::Pay(p))) = rest.next() else { unreachable!() };
                add(&mut credit, self.credit(&key, p.reward, p.bond));
                totals.payment(p.reward.sum(), self.day);
                archived.commit(&mut self.over, &key, [&payer, first(&key), &product]);
            }
        }
        self.put(&Place::Person(by), &mut None, |purse| add(purse, credit));
        self.record_purchases(payer, prior, totals);
        if !removed {
            self.update_open(id, Phase::Paid, None, false);
        }
    }

    fn credit(&mut self, id: &str, reward: Purse, bond: Purse) -> Purse {
        let (fee, mut credit) = reward.split_fee();
        add(&mut credit, bond);
        add(&mut self.state.fees, fee);
        self.state.phase_totals[Phase::Paid as usize] += 1;
        self.record_phase(id, Phase::Paid, false);
        credit
    }

    fn suffix(id: &str) -> &str {
        id.rsplit_once('.').map_or("", |(_, product)| product)
    }

    fn product(id: &str, maker: &str) -> Name {
        let product = Self::suffix(id);
        name!("{maker} {product}")
    }

    fn record_purchases(&mut self, payer: Name, prior: Prior<Receipt>, mut totals: Purchases) {
        self.mark_activity(&payer);
        match prior {
            Prior::Empty if totals.jobs < 2 => return,
            Prior::One(first) => totals.record(&first.into()),
            _ => {}
        }
        if totals.jobs > 0 {
            self.purchases.update(payer, |entry| {
                let old = entry.get_or_insert_default();
                old.jobs += totals.jobs;
                old.gross += totals.gross;
                old.last = old.last.max(totals.last);
            });
        }
    }

    fn apply(&mut self, mut change: Change, mut archived: Archived) {
        let is_new = change.remaining.is_some();
        if let Some((place, part)) = change.issued {
            add(&mut self.state.issued, part);
            self.put(&place, &mut None, |purse| add(purse, part));
        }
        if let Some((who, remaining)) = change.remaining {
            self.mark_activity(&who);
            if remaining.sum() == 0 {
                self.people.remove_owned(who);
            } else {
                self.people.insert(who, remaining);
            }
        }
        for (from, to, part) in change.moves {
            let rest =
                |purse: &mut Purse| *purse = Purse { free: purse.free - part.free, earned: purse.earned - part.earned };
            self.put(&from, &mut change.claim, rest);
            self.put(&to, &mut change.claim, |purse| add(purse, part));
        }
        let state = &mut *self.state;
        state.judges.extend(change.judge);
        state.checks.extend(change.check);
        state.day += u64::from(change.day);
        if let Some((id, claim)) = change.claim {
            let phase = claim.phase;
            if phase == Phase::Paid {
                if change.brings && !claim.proof.is_empty() {
                    let marker = self.exact_marker.get_mut().unwrap();
                    if marker.as_ref().is_some_and(|m| m.0.as_ref() == claim.by.as_str())
                        && claim.proof.starts_with("sha256-")
                    {
                        *marker = None;
                    }
                    let key = name!("{} {}", claim.by, claim.proof);
                    let row = self.over.next_number();
                    if let Some((slot, _)) = self.source_slot(&key, &claim.by, &claim.proof) {
                        self.source_rows[slot] = row;
                    } else {
                        let prefix = self.skipped.get_mut().unwrap();
                        if prefix.as_ref().is_some_and(|p| p.who == claim.by) {
                            *prefix = None;
                        }
                        self.sources.push(&key);
                        self.source_rows.push(row);
                    }
                }
                let mut claim = claim;
                if !claim.proof.is_empty() {
                    self.open.proof_buffer = std::mem::take(&mut claim.proof);
                }
                self.pay(id, Payment::new(claim), archived, None);
                return;
            }
            self.state.phase_totals[phase.bucket(claim.is_doubted)] += 1;
            self.record_phase(&id, phase, claim.is_doubted);
            if phase == Phase::Offered {
                self.demand_changed(&id, &claim, true);
                self.exact_offer_changed(&claim, true);
                self.offer_changed(&id, true);
                self.inserted_offer(&id, &claim);
            }
            let is_new = is_new && phase == Phase::Offered;
            if is_new {
                let charge = if claim.proof.is_empty() { claim.amount.saturating_mul(2) } else { claim.amount };
                self.committed.update(claim.payer.clone(), |total| {
                    *total = Some(total.unwrap_or(0).saturating_add(charge));
                });
            }
            if self.rebuild && is_new {
                let stored = self.open.pack(claim);
                self.open.rows.insert(id, OpenRow(stored));
                return;
            }
            if phase.is_over() {
                let failed = matches!(phase, Phase::Refuted | Phase::Ignored);
                let product = failed.then(|| Self::product(&id, &claim.by));
                debug_assert_eq!((claim.reward, claim.bond, claim.stake), Default::default());
                let groups = [&*claim.payer, first(&id), product.as_deref().unwrap_or_default()];
                let prior = archived.commit(&mut self.over, &id, groups);
                self.record_purchases(claim.payer.clone(), prior, Purchases::default());
                if phase == Phase::Given {
                    return;
                }
                for name in (phase == Phase::Refuted).then(|| claim.by.clone()).into_iter().chain(product) {
                    self.lost.update(name, |count| *count = Some(count.unwrap_or(0) + 1));
                }
            }
            self.update_open(id, phase, Some(claim), is_new);
        }
    }

    fn update_open(&mut self, id: Name, phase: Phase, claim: Option<Claim>, is_new: bool) {
        debug_assert_eq!(claim.is_none(), phase == Phase::Paid);
        let is_undecided =
            |claim: &Claim| matches!(claim.phase, Phase::Disputed | Phase::Lapsed) && claim.disputed_by == claim.payer;
        let is_now = claim.as_ref().is_some_and(is_undecided);
        let has_lapsed = matches!(phase, Phase::Lapsed | Phase::Open)
            && claim.as_ref().is_some_and(|claim| claim.judged_by.is_empty());
        let is_over = phase.is_over();
        if is_over && !self.ids.ranges.is_empty() {
            self.ids.dictionary.retired += 1;
        }
        let short = if is_new { None } else { self.ids.encode(&id) };
        let key = short.as_deref().unwrap_or(&id);
        let is_due = claim.as_ref().and_then(|claim| claim.due(key));
        let next = claim.filter(|_| !is_over).map(|c| self.open.pack(c));
        let mut before = None;
        self.open
            .rows
            .update(id.clone(), |there| before = std::mem::replace(there, next.map(OpenRow)).map(|row| row.0));
        if let Some(old) = &before {
            self.state.phase_totals[old.phase.bucket(old.is_doubted)] -= 1;
        }
        if let Some(old) = before.as_ref().filter(|c| c.phase == Phase::Offered) {
            debug_assert_ne!(phase, Phase::Offered, "{id} would be told as added, which it was");
            self.demand_changed(&id, old, false);
            self.exact_offer_changed(old, false);
            self.offer_changed(&id, false);
        }
        if let Some(old) = before.as_ref().filter(|c| matches!(c.phase, Phase::Offered | Phase::Funding)) {
            self.open.release(old);
        }
        if let Some(prefix) = self.skipped.get_mut().unwrap()
            && before.as_ref().is_some_and(|c| prefix.contains(&id, c))
        {
            prefix.count -= 1;
        }
        if let Some(before) = before.as_ref().filter(|before| is_undecided(before) != is_now) {
            self.undecided.update(before.payer.clone(), |count| {
                let known = count.unwrap_or(0);
                *count = Some(if is_now { known + 1 } else { known - 1 });
            });
        }
        if !matches!(phase, Phase::Disputed | Phase::Paid)
            && before.as_ref().is_some_and(|before| before.phase == Phase::Disputed)
        {
            self.state.ended += 1;
            self.state.lapsed += u64::from(has_lapsed);
        }
        let was_due = before.as_ref().and_then(|claim| claim.due(key));
        if was_due != is_due {
            was_due.into_iter().for_each(|place| self.lists.remove_owned(place));
            is_due.into_iter().for_each(|place| self.list_place(place));
        }
        if !self.rebuild {
            if is_over && self.is_sweeping {
                debug_assert!(!self.changed.contains_key(&id));
            } else if is_over {
                if let Some(places) = self.changed.remove(&id) {
                    for place in places {
                        self.lists.remove_owned(place);
                    }
                } else if let Some(before) = before {
                    before.each_list(key, &mut |place| {
                        self.lists.remove_owned(name!("{place}"));
                    });
                }
            } else {
                self.changed.entry(id.clone()).or_insert_with(|| before.map_or(Vec::new(), |claim| claim.lists(key)));
                if self.changed.len() == 1024 && self.lists.prefix_len("a ", 1) == 0 {
                    self.changed = HashMap::new();
                    self.rebuild = true;
                }
            }
        }
    }

    fn list_place(&mut self, place: Name) {
        self.listed += 1;
        self.lists.insert(place, ());
    }

    fn replace_lists(&mut self, lists: Map<()>) {
        (self.lists, self.listed, self.is_swept) = (lists, 0, false);
    }

    /// Takes the keys of all orders that end out of the lists in one pass, if they are many.
    /// Taking them one by one marks them, and marked keys leave at the next packing, which then sorts what is there.
    /// So the saved bytes are the same if at least one key would be marked and not only taken from those that were
    /// put in since the last packing: hence more keys have to leave than were put in.
    fn sweep(&mut self, ended: &[(Name, Ending)]) -> bool {
        #[cfg(test)]
        if ONE_BY_ONE.get() {
            return false;
        }
        if ended.len() < 1024 || self.rebuild || !self.changed.is_empty() {
            return false;
        }
        let is_over = |end: &Ending| !matches!(end, Ending::Other(claim) if !claim.phase.is_over());
        let gone: HashSet<&[u8]> = ended.iter().filter(|(_, end)| is_over(end)).map(|(id, _)| id.as_bytes()).collect();
        let most = gone.len() * 32;
        if gone.len() < 1024 || gone.len() <= self.listed || self.lists.prefix_len("", most + 1) > most {
            return false;
        }
        let ids = &self.ids;
        let mut buffer = String::new();
        self.lists.retain_keys(|key| {
            let raw = key.rsplit(|b| *b == b' ').next().unwrap();
            !gone.contains(ids.expand_into(std::str::from_utf8(raw).unwrap(), &mut buffer).as_bytes())
        });
        self.is_swept = true;
        #[cfg(test)]
        SWEPT.set(SWEPT.get() + 1);
        true
    }
}

impl Claim {
    pub(crate) fn people(&self) -> [&Name; 3] {
        [&self.payer, &self.by, &self.disputed_by]
    }

    fn places(&self, id: &str) -> [(Place, Purse); 3] {
        [
            (Place::Reward(id.into()), self.reward),
            (Place::Bond(id.into()), self.bond),
            (Place::Stake(id.into()), self.stake),
        ]
    }

    fn held(&mut self, place: &Place) -> Option<&mut Purse> {
        match place {
            Place::Reward(_) => Some(&mut self.reward),
            Place::Bond(_) => Some(&mut self.bond),
            Place::Stake(_) => Some(&mut self.stake),
            _ => None,
        }
    }

    fn deadline(&self) -> Option<u64> {
        matches!(self.phase, Phase::Open | Phase::Disputed).then(|| Ledger::due(self))
    }

    fn due(&self, id: &str) -> Option<Name> {
        self.deadline().map(|day| name!("due {day:010} {id}"))
    }

    fn lists(&self, id: &str) -> Vec<Name> {
        let mut lists = Vec::with_capacity(5);
        self.each_list(id, &mut |key| lists.push(name!("{key}")));
        lists
    }

    fn each_list(&self, id: &str, add: &mut dyn FnMut(std::fmt::Arguments<'_>)) {
        let people = self.people().into_iter().filter(|who| !who.is_empty());
        for who in people {
            add(format_args!("a {who} {id}"));
        }
        match self.phase {
            Phase::Offered => {
                let day = self.since + if self.by.is_empty() { WINDOW } else { 1 };
                if day < 100 {
                    add(format_args!("m {} /{day:02} {id}", self.payer));
                } else {
                    add(format_args!("m {} {day:010} {id}", self.payer));
                }
                let dear = price_key(self.amount);
                add(format_args!("o {dear} {id}"));
                match (&*self.by, &*self.proof) {
                    ("", "") => add(format_args!("w {dear} {id}")),
                    ("", _) => add(format_args!("p {dear} {id}")),
                    (by, "") => add(format_args!("f {by} {dear} {id}")),
                    (by, _) => add(format_args!("v {by} {dear} {id}")),
                }
            }
            Phase::Open => add(format_args!("m {} /00 {id}", self.payer)),
            Phase::Disputed => {
                let due = Ledger::due(self);
                add(format_args!("disputes {due:010} {id}"));
                if self.disputed_by != self.payer {
                    add(format_args!("m {} /00 {id}", self.payer));
                }
                for who in BTreeSet::from(self.people()) {
                    add(format_args!("in {who} {due:010} {id}"));
                }
            }
            _ => {}
        }
    }
}

fn merge<T>(
    a: impl Iterator<Item = T>,
    b: impl Iterator<Item = T>,
    first: impl Fn(&T, &T) -> bool,
) -> impl Iterator<Item = T> {
    let (mut a, mut b) = (a.peekable(), b.peekable());
    std::iter::from_fn(move || match (a.peek(), b.peek()) {
        (Some(x), Some(y)) if first(x, y) => a.next(),
        (_, Some(_)) => b.next(),
        _ => a.next(),
    })
}

const EARLY: &str = "00000000";
const NINES: &str = "9999999999";

fn price_key(mut amount: u64) -> Name {
    if amount < 80 {
        return std::str::from_utf8(&[b'~' - amount as u8]).unwrap().into();
    }
    let mut bytes = [0; 11];
    let mut i = NINES.len();
    while amount != 0 {
        bytes[i] = b'9' - (amount % 10) as u8;
        amount /= 10;
        i -= 1;
    }
    bytes[i] = b'!' + i as u8;
    std::str::from_utf8(&bytes[i..]).unwrap().into()
}

fn price_cursor(key: &str, raw: &str, id: &str) -> Name {
    let tag = key.as_bytes()[0];
    if tag >= b'/' {
        return name!("{}{:02} {id}", &NINES[..8], tag - b'/' + 20);
    }
    let digits = (tag - b'!') as usize;
    name!("{}{}{id}", &NINES[..digits], &key[1..key.len() - raw.len()])
}

fn packed_price(cursor: &str) -> Name {
    if let Some(tail) = cursor.strip_prefix(&NINES[..8])
        && let [tens @ b'2'..=b'9', rest @ ..] = tail.as_bytes()
    {
        let start = b'/' + (tens - b'2') * 10;
        return match rest {
            [ones @ b'0'..=b'9', ..] => name!("{}{}", char::from(start + (ones - b'0')), &tail[2..]),
            [c, ..] if *c > b'9' => name!("{}", char::from(start + 10)),
            _ => name!("{}", char::from(start)),
        };
    }
    let n = cursor.bytes().take(8).take_while(|&b| b == b'9').count();
    if cursor.as_bytes().get(n).is_some_and(|&b| b > b'9') {
        return "\u{7f}".into();
    }
    name!("{}{}", char::from(b'!' + n as u8), &cursor[n..])
}

fn dear(amount: u64) -> Name {
    name!("{:010}", 9_999_999_999 - amount.min(9_999_999_999))
}

fn first(id: &str) -> &str {
    id.split('.').next().unwrap_or_default()
}

pub const EVENTS: [Event; 19] = [
    Event("grant WHO N", By::Admin, "free tokens, which end with the season"),
    Event("deposit WHO N [NAME]", By::Admin, "tokens from outside"),
    Event(
        "pay WHO WHO N [NAME]",
        By::Word(1),
        "the payer's free tokens go first, and stay free; with a NAME it happens only once, also if you send it again",
    ),
    Event("withdraw WHO N [NAME]", By::Word(1), "only tokens that aren't free can leave"),
    Event(
        "offer NAME WHO N [WHO] [sha256-HASH|check-HASH]",
        By::Word(2),
        "sets a reward aside for some work, which only the second one can claim; or for content that has this hash or \
         that the program with this hash accepts: no bond, no days to wait, and nobody judges",
    ),
    Event(
        "cancel NAME WHO",
        By::Word(2),
        "takes back an offer that nobody has claimed; whom it is for can do so too if they lack the bond, or WHO left disputes undecided",
    ),
    Event(
        "claim NAME WHO [HEX]",
        By::Word(2),
        "says that the work is done, and sets a bond aside; HEX is a text with it, for all to read; on `due_on_day` it is paid, unless somebody disputes it",
    ),
    Event(
        "check HEX",
        By::Nobody,
        "a program that can tell whether content is right: rules in words, or a WebAssembly module",
    ),
    Event("prove NAME WHO HEX", By::Word(2), "gives the content of an offer, for all to read, and is paid at once"),
    Event(
        "reuse NAME WHO NAME",
        By::Word(2),
        "delivers the same maker’s paid content from the last NAME under an identical proof",
    ),
    Event(
        "join NAME WHO NAME N N N N",
        By::Word(2),
        "lets an offer with a hash wait in a fund, the second NAME, for others with the same hash and maker: the fund's target, \
         the day it closes, the day the work is due, and the tokens in this offer that aren't free; until somebody reserves the \
         fund, `cancel` takes the offer back, and if nobody does, it ends when the fund closes",
    ),
    Event(
        "reserve NAME WHO NAME",
        By::Word(2),
        "if what isn't free in a fund, less the fee on each offer, reaches its target, only WHO can prove its offers, until the \
         work is due; what isn't proved then goes back; the last NAME is of this request, which happens only once",
    ),
    Event("judge WHO", By::Admin, "they may decide disputes from now on"),
    Event(
        "dispute NAME WHO",
        By::Word(2),
        "stops the payment of a claim, and sets as much as the reward aside; `next` then asks both sides why",
    ),
    Event(
        "accept NAME WHO",
        By::Word(2),
        "who pays finds it right: it is paid at once, also if somebody else disputes it, who gets the stake back",
    ),
    Event(
        "clear NAME WHO",
        By::Word(2),
        "a judge finds it right: it gets the stake, its window starts again, and the judge gets as much as the fee on the reward",
    ),
    Event(
        "refute NAME WHO",
        By::Word(2),
        "a judge finds it wrong: if another judge agrees, or none says anything for days, the bond is lost, the payer gets the reward back and as much of the bond, and those judges get as much as for the other answer",
    ),
    Event(
        "day",
        By::Admin,
        "a day has passed: claims whose window is over are paid, and of a payer's disputes that no judge has decided in time, \
         everybody gets back what they set aside; those of others are as if they had not been",
    ),
    Event(
        "season",
        By::Admin,
        "all free tokens end, wherever they are, and so do offers that had some of them set aside",
    ),
];

pub fn fee(amount: u64) -> u64 {
    (amount * FEE_PERCENT).div_ceil(100)
}

pub fn is_proof(word: &str) -> bool {
    word.starts_with("sha256-") || word.starts_with("check-")
}

pub fn least() -> u64 {
    (1..).find(|amount| *amount > fee(*amount)).expect("the fee is less than all")
}

pub fn bond(reward: u64) -> u64 {
    reward * BOND_MULTIPLE
}

fn hand_over(from: Place, to: &str, part: Purse) -> [(Place, Place, Purse); 2] {
    let (fee, part) = part.split_fee();
    [(from.clone(), Place::Fees, fee), (from, Place::Person(to.into()), part)]
}

fn pay_judge(moves: &mut Vec<(Place, Place, Purse)>, who: &str, reward: u64) {
    let Some((from, _, rest)) = moves.iter_mut().find(|(_, to, _)| *to == Place::Fees) else { return };
    let part = rest.take(fee(reward).min(rest.sum())).unwrap_or_default();
    let paid = (from.clone(), Place::Person(who.into()), part);
    moves.push(paid);
}

fn refute(id: &str, claim: &Claim, judges: &[&str]) -> Vec<(Place, Place, Purse)> {
    let [(reward_at, reward), (bond_at, mut bond), (stake_at, stake)] = claim.places(id);
    let part = bond.take(claim.amount.min(bond.sum())).unwrap_or_default();
    let mut moves = Vec::with_capacity(5 + judges.len());
    moves.push((bond_at.clone(), Place::Fees, bond));
    moves.push((reward_at, Place::Person(claim.payer.clone()), reward));
    moves.extend(hand_over(bond_at, &claim.payer, part));
    moves.push((stake_at, Place::Person(claim.disputed_by.clone()), stake));
    judges.iter().for_each(|judge| pay_judge(&mut moves, judge, claim.amount));
    moves
}

fn more_than_fee(digits: &str) -> Result<u64, String> {
    amount(digits).and_then(|n| if n > fee(n) { Ok(n) } else { Err(format!("all of {n} would go to the fee")) })
}

fn add(purse: &mut Purse, part: Purse) {
    *purse = Purse { free: purse.free + part.free, earned: purse.earned + part.earned };
}

pub(crate) fn amount(digits: &str) -> Result<u64, String> {
    let wrong = || format!("{digits} isn't a whole number from 1 to 1000000000");
    digits.parse().ok().filter(|n| (1..=1_000_000_000).contains(n)).ok_or_else(wrong)
}

#[cfg(test)]
thread_local! {
    pub(crate) static FAIL_ARCHIVE: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// Takes each key from the lists by itself, as the reference for taking many at once.
    pub(crate) static ONE_BY_ONE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// How often many keys were taken from the lists at once.
    pub(crate) static SWEPT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
impl Ledger {
    /// As after so many lines that nobody can wait for them: this is with somebody, and this was withdrawn.
    pub(crate) fn hold(&mut self, who: &str, purse: Purse, withdrawn: Purse) {
        self.people.update(who.into(), |there| *there = Some(purse));
        (self.state.issued, self.state.withdrawn) = (purse.plus(withdrawn).unwrap(), withdrawn);
    }

    /// The saved bytes of each field.
    pub(crate) fn fields(&mut self) -> Vec<(&'static str, Vec<u8>)> {
        lines::Document::settle(self);
        // Packs what is saved, and picks the ids.
        lines::Document::parts(self);
        fn all<'a>(parts: impl IntoIterator<Item = &'a mut dyn Part>) -> Vec<&'a mut dyn Part> {
            parts.into_iter().collect()
        }
        let fields = [
            ("over", all(self.over.parts())),
            ("people", all(self.people.parts())),
            ("purchases", all(self.purchases.parts())),
            ("committed", all(self.committed.parts())),
            ("sources", all(self.sources.parts())),
            ("source_rows", vec![&mut self.source_rows]),
            ("funds", all(self.funds.parts())),
            ("fund_lists", all(self.fund_lists.parts())),
            ("undecided", all(self.undecided.parts())),
            ("lost", all(self.lost.parts())),
            ("open.rows", all(self.open.rows.parts())),
            ("open.proofs", vec![&mut self.open.proofs]),
            ("open.counts", vec![&mut self.open.counts]),
            ("lists", all(self.lists.parts())),
            ("ids.dictionary", vec![&mut self.ids.dictionary]),
            ("ids.ranges", vec![&mut self.ids.ranges]),
            ("ids.bytes", vec![&mut self.ids.bytes]),
            ("state", vec![&mut self.state]),
        ];
        fields.into_iter().map(|(name, parts)| (name, crate::tests::written(parts).1)).collect()
    }

    /// The keys of the lists with the ids they stand for.
    pub(crate) fn listed(&self) -> Vec<String> {
        let full = |key: &str| {
            let (list, raw) = key.rsplit_once(' ').unwrap();
            format!("{list} {}", self.ids.decode(raw))
        };
        self.lists.from("").map(|(key, ())| full(key)).collect()
    }

    fn edits(&self, marker: &mut ClaimMarker) -> Option<BTreeMap<Name, Option<(Phase, Name)>>> {
        let mut edits = BTreeMap::new();
        self.visit_claim_changes(marker, |_, id, prior| {
            edits.insert(id.into(), prior.map(|(phase, by)| (phase, by.into())));
            Some(())
        })?;
        Some(edits)
    }
}

#[cfg(test)]
fn archive_fault() -> Result<(), String> {
    let left = FAIL_ARCHIVE.get();
    FAIL_ARCHIVE.set(left.saturating_sub(1));
    if left == 1 {
        return Err(std::io::Error::other("injected archive error").to_string());
    }
    Ok(())
}

#[test]
fn last_order_matches_buyer_scan_for_interleaved_histories() {
    use lines::Document;

    let mut ledger = Ledger::default();
    for who in ["ann", "eve", "bob", "rex"] {
        ledger.add(0, &format!("deposit {who} 100000")).unwrap();
    }
    ledger.add(0, "judge jo").unwrap();
    for i in 0..72 {
        let buyer = if i < 32 || i % 3 == 0 { "ann" } else { "eve" };
        let maker = if i % 5 == 0 { "rex" } else { "bob" };
        let product = if i < 32 && i != 0 || i % 7 == 1 { "q" } else { "p" };
        let id = format!("n.{i}.{product}");
        ledger.add(0, &format!("offer {id} {buyer} 5 {maker}")).unwrap();
        let finish = match i % 4 {
            0 => format!("day\nday\ncancel {id} {buyer}"),
            1 => format!("cancel {id} {buyer}"),
            2 => format!("claim {id} {maker}\ndispute {id} {buyer}\nrefute {id} jo"),
            _ => format!("claim {id} {maker}\n{}", "day\n".repeat(8)),
        };
        for line in finish.lines() {
            ledger.add(0, line).unwrap();
        }
        for payer in ["ann", "eve", "absent"] {
            for by in ["bob", "rex"] {
                for name in ["p", "q", "missing"] {
                    let expected = ledger.bought(payer).find_map(|(id, claim)| {
                        (claim.by == by
                            && Ledger::suffix(&id) == name
                            && matches!(claim.phase, Phase::Paid | Phase::Refuted | Phase::Ignored))
                        .then_some(claim.phase)
                    });
                    assert_eq!(ledger.last_order(payer, by, name), expected, "{i} {payer} {by} {name}");
                }
            }
        }
    }
}

#[test]
fn archived_receipts_restore_claims_and_preserve_live_escrow() {
    let mut ledger = Ledger::default();
    for phase in Phase::ALL.into_iter().filter(|p| p.is_over()) {
        for bits in 0..32 {
            let mut claim = Claim {
                by: "판매자".into(),
                payer: "구매자".into(),
                phase,
                amount: 500,
                offered: 128,
                since: 100000,
                is_doubted: bits & 16 != 0,
                reward: Purse { free: 400, earned: 100 },
                bond: Purse { free: 1, earned: 2 },
                stake: Purse { free: 3, earned: 4 },
                disputed_by: if bits & 1 != 0 { "disputer" } else { "" }.into(),
                judged_by: if bits & 2 != 0 { "judge" } else { "" }.into(),
                proof: if bits & 4 != 0 { "증빙" } else { "" }.into(),
                content: (bits & 8 != 0).then_some(0),
                ..Claim::default()
            };
            let mut expected = claim.clone();
            if phase == Phase::Paid {
                expected.paid_free = expected.reward.split_fee().1.free as u32;
            }
            assert!(claim.archive(|_| Err::<(), _>("prepare".into())).is_err());
            assert_eq!(claim, expected);
            let prepared = claim
                .archive(|r| {
                    assert_eq!(r.details.is_some(), bits & 15 != 0);
                    Log::prepare(r)
                })
                .unwrap()
                .unwrap();
            assert_eq!(claim, expected);
            let id = format!("{phase:?}-{bits}");
            ledger.over.commit(&id, ["payer", "job", "product"], prepared);
            (expected.reward, expected.bond, expected.stake) = Default::default();
            assert_eq!(ledger.find(&id), Some(expected.clone()));
            assert_eq!(ledger.claim_views()(&id), Some(expected.borrowed()));
            assert_eq!(ledger.phase_views()(&id), Some((phase, expected.is_doubted)));
        }
    }
}

#[test]
fn a_matching_table_hash_alone_cannot_select_another_source() {
    let mut ledger = Ledger::default();
    let claim = Claim { by: "maker".into(), proof: "proof".into(), ..Claim::default() };
    ledger.over.push("job", ["", "", ""], &claim.into()).unwrap();
    ledger.sources.push("same bucket");
    ledger.source_rows.push(0);
    assert!(ledger.source_slot("same bucket", "maker", "proof").is_some());
    assert!(ledger.source_slot("same bucket", "other", "proof").is_none());
    assert!(ledger.source_slot("same bucket", "maker", "different").is_none());
}

#[test]
fn deadlines_alone_allow_bulk_indexing_but_a_settled_payer_keeps_incremental_updates() {
    use lines::Document;
    for settled in [false, true] {
        let mut ledger = Ledger::default();
        for line in ["deposit alice 1000000", "deposit bob 1000000"] {
            ledger.add(0, line).unwrap();
        }
        if settled {
            ledger.add(0, "offer old alice 10").unwrap();
            ledger.settle();
        }
        for i in 0..1025 {
            ledger.add(0, &format!("offer x{i} alice 10 bob")).unwrap();
            ledger.add(0, &format!("claim x{i} bob")).unwrap();
            if i == 1022 {
                assert!(!ledger.rebuild);
                drop(ledger.parts());
            }
            if i >= 1023 {
                assert_eq!(ledger.rebuild, !settled);
            }
        }
        assert_eq!(ledger.list("due", "").count(), 1025);
        if !settled {
            assert!(ledger.changed.is_empty());
        }
        drop(ledger.parts());
        ledger.settle();
        assert_eq!(ledger.list("of alice", "").count(), 1025 + usize::from(settled));
        assert_eq!(ledger.list("of bob", "").count(), 1025);
        let mut marker = ledger.track_claims("x", 1, (1020..1025).step_by(1)).unwrap();
        for _ in 0..WINDOW {
            ledger.add(0, "day").unwrap();
        }
        ledger.settle();
        assert_eq!(ledger.list("of alice", "").count(), usize::from(settled));
        assert_eq!(ledger.list("due", "").count(), 0);
        let before = ledger.edits(&mut marker).unwrap();
        assert_eq!(before.len(), 5);
        assert_eq!(before["x1023"], Some((Phase::Open, "bob".into())));
        assert_eq!(ledger.find("x1023").unwrap().phase, Phase::Paid);
        assert_eq!(ledger.phase_totals()["paid"], 1025);
        assert_eq!(ledger.phase_totals().values().sum::<u64>(), 1025 + u64::from(settled));
    }
}

#[test]
fn watch_skips_completed_names_but_preserves_input_offsets() {
    use lines::Document;
    let mut l = Ledger::default();
    for line in ["deposit p 100", "deposit m 100", "pay p m 10 archived", "offer a p 10 m"] {
        l.add(0, line).unwrap();
    }
    let ids = ["archived", "a", "미등록", "archived", "ab", "a", "archived", ""];
    let (token, _) = l.watch_prefixed_phases("", &ids, "initial");
    {
        let guard = l.watch.lock().unwrap();
        let watch = guard.as_ref().unwrap();
        assert_eq!(watch.names, "aab미등록");
        assert_eq!(watch.slots.len(), 4);
        assert_eq!(watch.order.len(), 5);
        let mut start = 0;
        for (j, slot) in watch.slots.iter().enumerate() {
            for &i in &watch.order[start..slot.through] {
                assert_eq!(watch.id(j), ids[i]);
            }
            start = slot.through;
        }
    }
    l.add(0, "claim a m").unwrap();
    l.add(0, "offer ab p 10").unwrap();
    let (_, changes) = l.phase_changes(&token, "other").unwrap();
    assert_eq!(changes["open"], [1, 5]);
    assert_eq!(changes["offered"], [4]);
}

#[test]
fn watch_checks_full_ids_with_shared_prefixes() {
    use lines::Document;
    let mut ledger = Ledger::default();
    ledger.add(0, "deposit p 100").unwrap();
    let ids = ["ab", "a", "abc", "ab"];
    let (token, _) = ledger.watch_prefixed_phases("", &ids, "start");
    ledger.add(0, "offer ab p 10").unwrap();
    let (next, changes) = ledger.phase_changes(&token, "offer").unwrap();
    assert_eq!(changes["offered"], [0, 3]);
    ledger.add(0, "cancel ab p").unwrap();
    let (_, changes) = ledger.phase_changes(&next, "cancel").unwrap();
    assert_eq!(changes["cancelled"], [0, 3]);
}

#[test]
fn reuse_range_survives_unrelated_changes_and_tracks_both_sides_of_the_boundary() {
    use lines::Document;
    let mut ledger = Ledger::default();
    let x = format!("sha256-{}", check::hash(b"x"));
    let y = format!("sha256-{}", check::hash(b"y"));
    let append = |l: &mut Ledger, line: &str| {
        l.add(0, line).unwrap();
        l.settle();
    };
    let query = |l: &Ledger, cost| {
        let (scanned, orders) = l.ranked_reuse("m", cost, 10);
        (scanned, orders.map(|(_, id, _, _)| id.to_string()).collect::<Vec<_>>())
    };
    for line in [
        "deposit p 10000",
        "deposit m 100",
        "deposit t 100",
        &format!("offer src p 10 {x}"),
        "prove src m 78",
        &format!("offer z p 100 {y}"),
        &format!("offer b p 120 m {y}"),
        &format!("offer tail p 10 {x}"),
    ] {
        append(&mut ledger, line);
    }
    assert_eq!(query(&ledger, 3), (3, vec!["tail".into()]));
    for line in
        ["deposit t 10", &format!("offer a p 110 {y}"), &format!("offer c p 130 t {x}"), "cancel z p", "cancel b p"]
    {
        append(&mut ledger, line);
    }
    assert_eq!(ledger.skipped.get_mut().unwrap().as_ref().unwrap().count, 1);
    assert_eq!(query(&ledger, 3), (2, vec!["tail".into()]));
    append(&mut ledger, &format!("offer first p 150 {x}"));
    assert_eq!(query(&ledger, 3), (3, vec!["first".into(), "tail".into()]));
    append(&mut ledger, "reuse first m src");
    assert_eq!(query(&ledger, 3), (2, vec!["tail".into()]));
    append(&mut ledger, &format!("offer new p 5 {y}"));
    append(&mut ledger, "prove new m 79");
    assert!(ledger.skipped.get_mut().unwrap().is_none());
    assert_eq!(query(&ledger, 3), (2, vec!["a".into(), "tail".into()]));
}

#[test]
fn reuse_seek_keeps_longer_ids_and_stops_inside_an_old_range_when_the_heap_fills() {
    use lines::Document;
    let mut ledger = Ledger::default();
    let x = format!("sha256-{}", check::hash(b"x"));
    let y = format!("sha256-{}", check::hash(b"y"));
    for line in [
        "deposit p 5000",
        "deposit m 100",
        &format!("offer src p 10 {x}"),
        "prove src m 78",
        &format!("offer a p 200 {y}"),
        &format!("offer b p 100 {y}"),
        &format!("offer ba p 100 m {x}"),
    ] {
        ledger.add(0, line).unwrap();
    }
    ledger.settle();
    for _ in 0..2 {
        let (count, mut orders) = ledger.ranked_reuse("m", 3, 2);
        assert_eq!(count, 3);
        assert_eq!(orders.next().unwrap().1, "ba");
    }
    ledger.add(0, &format!("offer top p 300 {x}")).unwrap();
    ledger.settle();
    let (count, mut orders) = ledger.ranked_reuse("m", 3, 1);
    assert_eq!(count, 2);
    assert_eq!(orders.next().unwrap().1, "top");
    ledger.add(0, &format!("offer inside p 150 {x}")).unwrap();
    ledger.settle();
    let (count, orders) = ledger.ranked_reuse("m", 3, 3);
    assert_eq!(count, 5);
    assert_eq!(orders.map(|(_, id, ..)| id).collect::<Vec<_>>(), ["top", "inside", "ba"]);
}

#[test]
fn exact_search_never_hides_program_matches_from_a_later_general_search() {
    use lines::Document;
    let mut ledger = Ledger::default();
    let x = format!("sha256-{}", check::hash(b"x"));
    let rule = format!("check-{}", check::hash(b"has x"));
    for line in [
        "check 6861732078",
        "deposit p 1000",
        "deposit m 50",
        &format!("offer program p 10 {rule}"),
        "prove program m 78",
        &format!("offer exact p 10 {x}"),
        "prove exact m 78",
        &format!("offer high p 100 {rule}"),
        &format!("offer low p 10 {x}"),
    ] {
        ledger.add(0, line).unwrap();
    }
    ledger.settle();
    for _ in 0..2 {
        assert_eq!(ledger.exact_matches("m", 0, 1).1.next().unwrap().id, "low");
        assert_eq!(ledger.ranked_reuse("m", 0, 1).1.next().unwrap().1, "high");
    }
}

#[test]
fn large_appends_switch_only_when_the_old_index_is_small_enough() {
    use lines::Document;
    for (old, added, bulk) in [(1, 1023, false), (1, 1024, true), (1024, 1024, true), (1025, 1024, false)] {
        let mut l = Ledger::default();
        l.add(0, "deposit p 100000").unwrap();
        for i in 0..old {
            l.add(0, &format!("offer old{i} p 10")).unwrap();
        }
        l.settle();
        drop(l.parts());
        for i in 0..added {
            l.add(0, &format!("offer new{i} p 10")).unwrap();
        }
        drop(l.parts());
        assert_eq!(l.rebuild, bulk, "{old} existing, {added} new");
        assert_eq!(l.changed.is_empty(), bulk);
        l.settle();
        assert_eq!(l.list("of p", "").count(), old + added);
        assert_eq!(l.list("offers", "").count(), old + added);
    }
}

#[test]
fn bounded_proof_ids_are_complete_or_decline_the_scan() {
    use lines::Document;
    let mut ledger = Ledger::default();
    let proof = format!("sha256-{}", "a".repeat(64));
    ledger.add(0, "deposit p 100000").unwrap();
    ledger.add(0, "deposit m 100000").unwrap();
    for (i, side) in ["p 20", "p 30 m", "p 40 mm", "m 10"].iter().enumerate() {
        ledger.add(0, &format!("offer j{i} {side} {proof}")).unwrap();
    }
    ledger.add(0, "offer judge p 10").unwrap();
    assert!(ledger.proof_ids_below("m", 100).is_none());
    assert!(ledger.visit_proof_ids_below("m", 100, |_| unreachable!()).is_none());
    ledger.settle();
    for maker in ["m", "mm", "p", "other"] {
        let expected = ledger.proof_views(maker, "").map(|(_, id, _)| id.to_string()).collect::<BTreeSet<_>>();
        for bound in 0..=expected.len() {
            assert!(ledger.proof_ids_below(maker, bound).is_none());
            assert!(ledger.visit_proof_ids_below(maker, bound, |_| unreachable!()).is_none());
        }
        let actual = ledger.proof_ids_below(maker, expected.len() + 1).unwrap().map(|s| s.into_owned());
        assert_eq!(actual.collect::<BTreeSet<_>>(), expected);
    }
}

#[test]
fn shared_ids_keep_cursors_when_unrelated_names_arrive() {
    use lines::Document;
    let mut packed = Ledger::default();
    let mut plain = Ledger::default();
    let prefix = "market-공유주문-2026-";
    for ledger in [&mut packed, &mut plain] {
        ledger.add(0, "deposit p 1000000").unwrap();
        ledger.add(0, "deposit m 1000000").unwrap();
    }
    let proof = format!("sha256-{}", "a".repeat(64));
    for i in 0..1024 {
        let suffix = match i % 4 {
            0 => String::new(),
            1 => " m".into(),
            2 => format!(" {proof}"),
            _ => format!(" m {proof}"),
        };
        let line = format!("offer {prefix}{i} p 10{suffix}");
        packed.add(0, &line).unwrap();
        plain.add(0, &line).unwrap();
        plain.settle();
    }
    packed.settle();
    assert_eq!(packed.ids.dictionary.prefixes.as_slice(), [prefix]);
    assert!(plain.ids.plain());
    for l in [&packed, &plain] {
        assert!(l.proof_ids_below("m", 512).is_none());
        let mut visited = Vec::new();
        l.visit_proof_ids_below("m", 513, |id| visited.push(id.to_owned())).unwrap();
        assert!(l.proof_ids_below("m", 513).unwrap().eq(visited.iter().map(String::as_str)));
        let names = visited.into_iter().collect::<BTreeSet<_>>();
        assert_eq!(names, (0..1024).filter(|i| i % 4 >= 2).map(|i| format!("{prefix}{i}")).collect());
    }
    drop(packed.parts());
    for line in [
        "offer a p 10",
        "offer 시장 p 10",
        "offer market p 10",
        &format!("offer {prefix} p 10"),
        &format!("claim {prefix}0 m"),
        "claim a m",
        &format!("claim {prefix}1 m"),
        "claim 시장 m",
    ] {
        for ledger in [&mut packed, &mut plain] {
            ledger.add(0, line).unwrap();
            ledger.settle();
        }
    }
    for list in ["offers", "mine p", "work", "of p", "of m", "for m", "proof", "verify m", "due"] {
        let expected: Vec<_> = plain.list(list, "").collect();
        assert!(!expected.is_empty());
        assert!(packed.list(list, "").eq(expected.iter().cloned()), "{list}");
        for (at, (place, ..)) in expected.iter().enumerate().step_by(97) {
            assert!(packed.list(list, place).take(5).eq(expected[at..].iter().take(5).cloned()), "{list} {place}");
        }
        for from in ["0", "market", "market-공", prefix, "9999999990 ", "z", "하"] {
            assert!(packed.list(list, from).take(3).eq(plain.list(list, from).take(3)), "{list} {from}");
        }
    }
}

#[test]
fn ordered_tags_round_trip_all_groups_and_gaps_including_multibyte_tags() {
    let mut open = Map::default();
    let mut names = vec![String::new(), "a".to_string(), "힣".to_string()];
    for i in 0..256 {
        let p = format!("market-{i:03}-거래대상-");
        for suffix in ["a", "b", "가", "각"] {
            let id = format!("{p}{suffix}");
            open.insert(id.clone().into(), OpenRow(Claim::default()));
            names.push(id);
        }
        names.extend([format!("market-{i:03}"), format!("market-{i:03}-힣"), p]);
    }
    names.sort();
    for _ in 0..2 {
        let ids = ListIds::choose(&open, open.prefix_len("", usize::MAX)).0;
        assert_eq!(ids.dictionary.prefixes.len(), 256);
        let encoded = names.iter().map(|id| ids.encode(id).unwrap()).collect::<Vec<_>>();
        assert!(encoded.windows(2).all(|w| w[0] < w[1]));
        for (key, name) in encoded.iter().zip(&names) {
            assert!(!key.contains(' '));
            assert_eq!(ids.decode(key), name.as_str());
        }
        open.parts();
    }
}

#[test]
fn a_single_outlier_cannot_break_order_or_hide_a_shared_group() {
    let mut open = Map::default();
    for i in 0..4096 {
        open.insert(name!("project-공동주문-{i:04}"), OpenRow(Claim::default()));
    }
    open.insert("a".into(), OpenRow(Claim::default()));
    let ids = ListIds::choose(&open, open.prefix_len("", usize::MAX)).0;
    assert_eq!(ids.dictionary.prefixes.as_slice(), ["project-공동주문-"]);
    assert!(ids.encode("project-공동주문-1234").unwrap().len() < 8);
    assert_eq!(ids.decode(&ids.encode("다른주문").unwrap()), "다른주문");
}

#[test]
fn short_index_prefixes_survive_unrelated_endpoints_and_unicode_gaps() {
    let mut open = Map::default();
    for i in 0..16384 {
        let id = if i % 2 == 0 { name!("task-{i:05}") } else { name!("주문-{i:05}") };
        open.insert(id, OpenRow(Claim::default()));
    }
    open.insert("a".into(), OpenRow(Claim::default()));
    open.insert("힣".into(), OpenRow(Claim::default()));
    for _ in 0..2 {
        assert_eq!(open.common_prefix(), "");
        let (ids, ranks) = ListIds::choose(&open, 16386);
        assert!(!ranks);
        assert!((2..=512).contains(&ids.dictionary.prefixes.len()));
        for key in ["task-01234", "주문-01235"] {
            assert!(ids.encode(key).unwrap().len() < key.len());
        }
        let names = ["a", "task-", "task-01234", "task-01234가", "task-99999", "주", "주문-01235", "힣"];
        let codes = names.map(|id| ids.encode(id).unwrap());
        assert!(codes.windows(2).all(|w| w[0] < w[1]));
        for (id, code) in names.into_iter().zip(codes) {
            assert_eq!(ids.decode(&code), id);
        }
        open.parts();
    }
}

#[test]
fn short_shared_prefix_preserves_order_for_late_arrivals() {
    let mut open = Map::default();
    for i in 0..16384 {
        open.insert(name!("job-{i:05}"), OpenRow(Claim::default()));
    }
    open.parts();
    let (ids, ranks) = ListIds::choose(&open, 16384);
    assert!(!ranks);
    assert!((2..=512).contains(&ids.dictionary.prefixes.len()));
    assert!(ids.dictionary.prefixes.iter().all(|p| p.starts_with("job-")));
    let names = ["job", "job-", "job-00000", "job-00000가", "job-16383", "job.", "주문"];
    let codes = names.map(|id| ids.encode(id).unwrap());
    assert!(codes[2].len() < 6);
    assert!(codes.windows(2).all(|pair| pair[0] < pair[1]));
    for (code, id) in codes.iter().zip(names) {
        assert_eq!(ids.decode(code), id);
    }
}

#[test]
fn ordered_codes_preserve_dictionary_entries_gaps_and_cursors() {
    let mut ids = ListIds::default();
    let mut all = vec![String::new(), "a".into(), "힣".into()];
    for i in 0..4097 {
        let name = format!("job-{i:05}-한글");
        assert_eq!(ids.append(&name).len(), 4);
        all.extend([format!("job-{i:05}"), format!("{name}-b"), name]);
    }
    all.sort();
    let mut previous = None;
    for id in all {
        let key = ids.encode(&id).unwrap();
        assert!(!key.contains(' '));
        assert!(previous.as_ref().is_none_or(|p| p < &key));
        assert_eq!(ids.decode(&key), id);
        let mut cursor = format!("of who {id}");
        ids.seek(&mut cursor);
        assert_eq!(cursor, format!("of who {key}"));
        previous = Some(key);
    }
    let codes = [0, 1, 63, 64, 4095, 4096, 262143, 262144, (1 << 24) - 2, (1 << 24) - 1].map(ListIds::code);
    assert!(codes.windows(2).all(|pair| pair[0] < pair[1]));
    assert!(codes.iter().all(|code| code.len() == 4 && !code.contains(' ')));
}

#[test]
fn unrelated_ids_reclaim_old_ranks_and_keep_new_names_after_repacking() {
    use lines::Document;
    let mut bulk = Ledger::default();
    let mut reference = Ledger::default();
    let id = |i: usize| format!("{i:05}-independent-market-item");
    for l in [&mut bulk, &mut reference] {
        l.add(0, "deposit p 1000000").unwrap();
        l.add(0, "deposit m 1000000").unwrap();
    }
    for i in 0..1024 {
        let event = format!("offer {} p 10", id(i * 2));
        bulk.add(0, &event).unwrap();
        reference.add(0, &event).unwrap();
        reference.settle();
    }
    bulk.settle();
    assert_eq!(bulk.ids.ranges.len(), 1024);
    assert!(reference.ids.plain());
    for i in 0..512 {
        for event in [format!("cancel {} p", id(i * 2)), format!("offer {} p 10", id(i * 2 + 1))] {
            bulk.add(0, &event).unwrap();
            reference.add(0, &event).unwrap();
            reference.settle();
        }
        if [0, 510, 511].contains(&i) {
            drop(bulk.parts());
            bulk.settle();
            assert_eq!(bulk.ids.ranges.len(), 1024);
            assert_eq!(bulk.ids.dictionary.retired, if i == 511 { 0 } else { i + 1 });
            for list in ["of p", "mine p", "offers", "work"] {
                assert!(bulk.list(list, "").eq(reference.list(list, "")));
            }
            let all = reference.list("offers", "").map(|(place, id, _)| (place, id)).collect::<Vec<_>>();
            for offset in [0, 1, 511, 1023] {
                assert!(bulk.positions("offers", &all[offset].0).eq(all[offset..].iter().cloned()));
            }
            for seek in [id(0), id(1), id(513), id(1024), id(2049)] {
                assert!(bulk.list("of p", &seek).take(5).eq(reference.list("of p", &seek).take(5)));
            }
        }
    }
    assert_eq!(bulk.ids.encode(&id(1)).unwrap().len(), 4);
    assert!(bulk.ids.encode(&id(0)).unwrap().len() > 4);
}

#[test]
fn a_doubled_ranked_market_rebuilds_after_deadline_updates() {
    use lines::Document;
    let mut ledger = Ledger::default();
    ledger.add(0, "deposit p 1000000").unwrap();
    ledger.add(0, "deposit m 1000000").unwrap();
    for parity in [0, 1] {
        for i in 0..1024 {
            let n = i * 2 + parity;
            ledger.add(0, &format!("offer {n:05}-long-ranked-order-id p 10")).unwrap();
        }
        ledger.add(0, &format!("claim {parity:05}-long-ranked-order-id m")).unwrap();
        drop(ledger.parts());
        assert_eq!(ledger.list("due", "").count(), parity + 1);
        ledger.settle();
        assert_eq!(ledger.ids.ranges.len(), 1024 * (parity + 1));
        assert_eq!(ledger.list("offers", "").count(), 1023 * (parity + 1));
        assert_eq!(ledger.list("due", "").count(), parity + 1);
    }
    assert_eq!(ledger.ids.encode("00001-long-ranked-order-id").unwrap().len(), 4);
    assert_eq!(ledger.list("of p", "00001-long-ranked-order-id").count(), 2047);
}

#[test]
fn reuse_keeps_source_identity_across_hits_evictions_and_replacement_proofs() {
    use lines::Document;
    let mut ledger = Ledger::default();
    let proof = format!("check-{}", check::hash(b"has x"));
    let other = format!("sha256-{}", check::hash(b"x"));
    ledger.add(0, "check 6861732078").unwrap();
    ledger.add(0, "deposit p 1000").unwrap();
    for i in 0..6 {
        ledger.add(0, &format!("offer s{i} p 10 {proof}")).unwrap();
        ledger.add(100 + i, &format!("prove s{i} m 78{i:02x}")).unwrap();
        ledger.add(0, &format!("offer j{i} p 10 {proof}")).unwrap();
        ledger.add(0, &format!("reuse j{i} m s{i}")).unwrap();
        assert_eq!(ledger.find(&format!("j{i}")).unwrap().content, Some(100 + i));
    }
    assert_eq!(ledger.recent_sources.lock().unwrap().len(), 4);
    ledger.add(0, &format!("offer open p 10 {proof}")).unwrap();
    ledger.add(0, &format!("offer diff p 10 {other}")).unwrap();
    ledger.settle();
    for line in ["reuse open rival s5", "reuse diff m s5", "reuse open m missing", "reuse open m open"] {
        assert!(ledger.add(0, line).is_err(), "{line}");
    }
    assert_eq!(ledger.find("open").unwrap().phase, Phase::Offered);
    assert_eq!(ledger.find("diff").unwrap().phase, Phase::Offered);
    ledger.add(0, "reuse open m s5").unwrap();
    assert_eq!(ledger.find("open").unwrap().content, Some(105));
    ledger.add(0, &format!("offer old p 10 {proof}")).unwrap();
    ledger.add(0, "reuse old m s0").unwrap();
    assert_eq!(ledger.find("old").unwrap().content, Some(100));
    assert_eq!(ledger.paid_source("m", &proof).unwrap(), "s5");
    assert_eq!(ledger.recent_sources.lock().unwrap().len(), 4);
}

#[test]
fn dense_proof_batches_rebuild_at_half_and_keep_deadlines() {
    use lines::Document;
    let hash = format!("sha256-{}", check::hash(b"x"));
    for (n, left, due, expected) in [
        (1022, 0, false, false),
        (1023, 0, false, true),
        (1023, 127, false, true),
        (1023, 128, false, true),
        (1023, 1024, false, true),
        (1023, 1025, false, false),
        (1024, 1025, true, true),
        (1024, 1026, true, false),
        (1024, 129, false, true),
        (1024, 128, true, true),
        (1024, 10, false, true),
        (1024, 0, false, true),
    ] {
        let mut bulk = Ledger::default();
        let mut each = Ledger::default();
        let id = |i: usize| format!("{i:05}-long-independent-proof-request");
        for ledger in [&mut bulk, &mut each] {
            ledger.add(0, "deposit p 100000").unwrap();
            ledger.add(0, "deposit m 500").unwrap();
            ledger.add(0, &format!("offer src p 10 {hash}")).unwrap();
            ledger.add(0, "prove src m 78").unwrap();
            for i in 0..n + left {
                let maker = if i % 3 == 0 { " m" } else { "" };
                ledger.add(0, &format!("offer {} p {}{maker} {hash}", id(i), 10 + i % 7)).unwrap();
            }
            if due {
                ledger.add(0, "offer timed p 10").unwrap();
                ledger.add(0, "claim timed m").unwrap();
                ledger.add(0, &format!("cancel {} p", id(n))).unwrap();
            }
            ledger.settle();
            drop(ledger.parts());
        }
        bulk.prepare_batch(std::iter::repeat_n("reuse", n).chain(["day"]));
        assert!(!bulk.rebuild);
        bulk.prepare_append(std::iter::repeat_n("reuse a m src", n).chain(["day"]));
        assert!(!bulk.rebuild);
        bulk.prepare_append((0..n).map(|i| if i % 2 == 0 { "  reuse\t한 m src" } else { "prove id m 78" }));
        assert_eq!(bulk.rebuild, expected);
        if expected && !due {
            assert_eq!(bulk.lists.prefix_len("", 1), 0);
        }
        for i in 0..n {
            let event = if i % 2 == 0 { format!("reuse {} m src", id(i)) } else { format!("prove {} m 78", id(i)) };
            bulk.add(i as u64, &event).unwrap();
            each.add(i as u64, &event).unwrap();
        }
        drop(bulk.parts());
        if due {
            assert_eq!(bulk.list("due", "").count(), 1);
            for _ in 0..WINDOW {
                bulk.add(0, "day").unwrap();
                each.add(0, "day").unwrap();
            }
            assert_eq!(bulk.find("timed").unwrap().phase, Phase::Paid);
        }
        bulk.settle();
        each.settle();
        assert_eq!(bulk.claims(), each.claims());
        assert_eq!(bulk.usage("p"), each.usage("p"));
        for name in ["due", "of p", "of m", "offers", "mine p", "proof", "verify m"] {
            assert!(bulk.list(name, "").eq(each.list(name, "")), "{n} {left} {name}");
        }
        assert!(bulk.positions("offers", "").eq(each.positions("offers", "")));
    }
}

#[test]
fn ranked_proofs_match_a_full_sort_before_and_after_displacements() {
    use lines::Document;
    let mut ledger = Ledger::default();
    let x = format!("sha256-{}", check::hash(b"x"));
    let y = format!("sha256-{}", check::hash(b"y"));
    for line in ["deposit p 100000", &format!("offer src p 10 {x}"), "prove src m 78"] {
        ledger.add(0, line).unwrap();
    }
    for i in 0..257 {
        let gross = 400 - i / 3;
        let earned = if i < 100 { 1 + i % 9 } else { 30 + (i * 37) % 61 };
        let proof = if i % 13 == 0 { &y } else { &x };
        let by = if i % 2 == 0 { " m" } else { "" };
        for line in [
            format!("grant p{i} {}", gross - earned),
            format!("deposit p{i} {earned}"),
            format!("offer j{i:03} p{i} {gross}{by} {proof}"),
        ] {
            ledger.add(0, &line).unwrap();
        }
    }
    ledger.settle();
    for cost in [0, 8, 50, 90] {
        let mut reference: Vec<_> = ledger
            .proof_views("m", "")
            .filter_map(|(_, id, c)| {
                let earned = c.reward.split_fee().1.earned;
                (c.proof == x && earned > cost).then_some((Name::from("src"), id, earned, !c.by.is_empty()))
            })
            .collect();
        reference.sort_by_key(|row| std::cmp::Reverse(row.2));
        for limit in [0, 1, 2, 3, 7, 8, 16, 31, 32, 64, 128, 256, 257, usize::MAX] {
            let expected = &reference[..limit.min(reference.len())];
            let (scanned, mut matches) = ledger.exact_matches("m", cost, limit);
            let views: Vec<_> = ledger.proof_views("m", "").collect();
            assert_eq!(matches.len(), expected.len());
            for row in expected {
                let price = matches.prices().next().unwrap();
                let hit = matches.next().unwrap();
                assert_eq!(price, (hit.earned, hit.source.len() + hit.id.len()));
                assert_eq!(matches.prices().len(), matches.len());
                let (_, id, claim) = &views[hit.scanned - 1];
                assert!(hit.scanned <= scanned);
                assert_eq!(hit.id, *id);
                assert_eq!(hit.amount, claim.amount);
                assert_eq!((hit.source, hit.id, hit.earned), (row.0.clone(), row.1.clone(), row.2));
            }
            let amounts = ledger.exact_rewards("m", cost, limit);
            assert_eq!(amounts.len(), expected.len());
            assert!(amounts.eq(expected.iter().map(|row| row.2)), "cost={cost} limit={limit}");
            let (again, orders) = ledger.ranked_reuse("m", cost, limit);
            assert_eq!(scanned, again);
            assert_eq!(orders.collect::<Vec<_>>(), expected);
        }
    }
}

#[test]
fn exact_scan_bits_follow_each_maker_across_slot_reuse_and_density_changes() {
    use lines::Document;
    let mut ledger = Ledger::default();
    ledger.add(0, "deposit p 10000000").unwrap();
    let proof = |i: usize| format!("sha256-{}", check::hash(&[i as u8]));
    let compare = |ledger: &Ledger| {
        for maker in ["m", "n", "none"] {
            for (cost, limit) in [(0, 512), (0, 1), (19, 31), (200, 10)] {
                let expected: Vec<_> = ledger.exact_matches(maker, cost, limit).1.map(|job| job.earned).collect();
                let actual = ledger.scan_rewards(maker, cost, limit);
                assert!(actual.into_iter().map(|(std::cmp::Reverse(n), ())| n).eq(expected));
            }
        }
    };
    for i in [0, 7, 8, 63, 64, 93, 94, 103, 104, 128] {
        let maker = if i % 2 == 0 { "m" } else { "n" };
        ledger.add(0, &format!("offer s{i} p 10 {}", proof(i))).unwrap();
        ledger.add(0, &format!("prove s{i} {maker} {i:02x}")).unwrap();
    }
    for j in 0..6 {
        for i in 0..129 {
            ledger.add(0, &format!("offer j{i}.{j} p {} {}", 20 + i, proof(i))).unwrap();
        }
        if j == 1 || j == 5 {
            ledger.settle();
            assert_eq!(ledger.open.proofs.len(), 129);
            compare(&ledger);
            drop(ledger.parts());
        }
    }
    let old = ledger.open.rows.get("j128.5").unwrap().0.proof;
    for j in 0..6 {
        ledger.add(0, &format!("cancel j128.{j} p")).unwrap();
    }
    for j in 0..3 {
        ledger.add(0, &format!("offer new{j} p 250 {}", proof(200))).unwrap();
    }
    ledger.settle();
    assert_eq!(ledger.open.proofs.len(), 129);
    compare(&ledger);
    assert_eq!(ledger.open.rows.get("new2").unwrap().0.proof, old);
    ledger.add(0, "prove new1 n c8").unwrap();
    ledger.settle();
    compare(&ledger);
}

#[test]
fn sparse_amount_scan_matches_ordered_jobs_with_pending_edits() {
    use lines::Document;
    let hit = format!("sha256-{}", check::hash(b"x"));
    let miss = format!("sha256-{}", check::hash(b"y"));
    let mut ledger = Ledger::default();
    for line in ["deposit p 1000000", "deposit m 100000", &format!("offer src p 10 {hit}"), "prove src m 78"] {
        ledger.add(0, line).unwrap();
    }
    for i in 0..1024 {
        let proof = if i % 32 == 0 { &hit } else { &miss };
        ledger.add(0, &format!("offer j{i:04} p 100 {proof}")).unwrap();
    }
    ledger.settle();
    assert!(ledger.select_values("m", 0, 64, true, 256, |_, _, _, _| ()).is_none());
    drop(ledger.parts());
    for line in [
        "cancel j0000 p",
        &format!("offer self m 300 {hit}"),
        &format!("offer private p 300 other {hit}"),
        &format!("offer own p 200 m {hit}"),
        "offer manual p 300",
        "reuse j0032 m src",
    ] {
        ledger.add(0, line).unwrap();
    }
    ledger.settle();
    for cost in [0, 94, 95, 190] {
        for limit in [1, 8, 30, 31, 64, 512] {
            let expected: Vec<_> = ledger.exact_matches("m", cost, limit).1.map(|row| row.earned).collect();
            let scan = ledger.scan_rewards("m", cost, limit);
            assert!(scan.into_iter().map(|(std::cmp::Reverse(v), ())| v).eq(expected.iter().copied()));
            assert!(ledger.exact_rewards("m", cost, limit).eq(expected));
        }
    }
    assert_eq!(ledger.exact_rewards("m", 0, 512).count(), 31);
}

#[test]
fn merged_proof_keys_keep_ties_and_seek_across_dictionary_gaps() {
    use lines::Document;
    let hit = format!("sha256-{}", check::hash(b"x"));
    let miss = format!("sha256-{}", check::hash(b"y"));
    for shared in [false, true] {
        let mut ledger = Ledger::default();
        for line in ["deposit p 100000", "deposit m 100", &format!("offer src p 10 {hit}"), "prove src m 78"] {
            ledger.add(0, line).unwrap();
        }
        let id = |i| {
            if shared { format!("공유주문-긴이름-{i:04}") } else { format!("{i:04}-independent-order-name") }
        };
        for i in 0..1024 {
            let by = if i % 2 == 0 { " m" } else { "" };
            let proof = if i % 7 == 6 { &hit } else { &miss };
            ledger.add(0, &format!("offer {} p 20{by} {proof}", id(i))).unwrap();
        }
        ledger.settle();
        assert_eq!(ledger.ids.ranges.is_empty(), shared);
        assert!(!ledger.ids.plain());
        drop(ledger.parts());
        for extra in ["a".to_owned(), format!("{}a", id(5)), "후속".to_owned()] {
            ledger.add(0, &format!("offer {extra} p 20 m {hit}")).unwrap();
        }
        ledger.settle();
        let expected: Vec<_> = ledger
            .proof_views("m", "")
            .enumerate()
            .filter_map(|(i, (_, id, c))| (c.proof == hit).then_some((i, id, !c.by.is_empty())))
            .collect();
        for limit in [512, 1, 2, 7, 64, 512] {
            let (scanned, hits) = ledger.exact_matches("m", 0, limit);
            let ids = expected.iter().take(limit).map(|(_, id, _)| id.clone());
            assert!(hits.map(|hit| hit.id).eq(ids));
            let orders = ledger.ranked_reuse("m", 0, limit).1;
            assert_eq!(scanned, expected.get(limit - 1).map_or(1027, |(i, ..)| (i + 2).min(1027)));
            assert!(
                orders
                    .map(|(_, id, _, by)| (id, by))
                    .eq(expected.iter().take(limit).map(|(_, id, by)| (id.clone(), *by)))
            );
        }
    }
}

#[test]
fn borrowed_claim_matches_every_field_before_and_after_packing() {
    let mut open = Map::default();
    let mut claim = Claim {
        by: "판매자".repeat(40).into(),
        payer: "구매자".repeat(40).into(),
        amount: 123,
        paid_free: 15,
        disputed_by: "d".repeat(500).into(),
        judged_by: "j".repeat(500).into(),
        is_doubted: true,
        reward: Purse { free: 1, earned: 2 },
        bond: Purse { free: 3, earned: 4 },
        stake: Purse { free: 5, earned: 6 },
        proof: name!("sha256-{}", check::hash(b"x")),
        phase: Phase::Disputed,
        content: Some(u64::MAX),
        offered: 12345,
        since: 67890,
    };
    for i in 0..2 {
        claim.amount += i;
        open.insert("id".into(), claim.clone());
        assert_eq!(open.view("id", Claim::borrowed).unwrap(), Some(claim.borrowed()));
        open.parts();
        assert_eq!(open.view("id", Claim::borrowed).unwrap(), Some(claim.borrowed()));
    }
    open.remove("id");
    assert!(open.view("id", Claim::borrowed).unwrap().is_none());
}

#[test]
fn recurring_proofs_enter_after_unique_orders_and_never_alias() {
    let mut open = OpenClaims::default();
    let claim = |i| Claim { proof: name!("sha256-{i:064x}"), ..Claim::default() };
    for i in 0..OpenClaims::SLOTS {
        assert_eq!(open.pack(claim(i)), claim(i));
    }
    assert!(open.proofs.is_empty());
    assert_eq!(open.recent.len(), OpenClaims::SLOTS);
    open.recent.clear();
    open.recent.insert(open.hash.hash_one(&claim(OpenClaims::SLOTS).proof));
    let first = open.pack(claim(OpenClaims::SLOTS));
    assert_eq!(first.proof.len(), 1);
    for i in 1..OpenClaims::SLOTS {
        assert_eq!(open.pack(claim(i)), claim(i));
        let stored = open.pack(claim(i));
        assert_eq!(stored.proof.len(), if i < OpenClaims::RADIX { 1 } else { 2 });
        assert_eq!(OpenClaims::code(&stored.proof), Some(i));
        assert!(stored.proof.bytes().all(|b| b.is_ascii_graphic()));
        assert_ne!(stored.proof, first.proof);
        assert_eq!(open.expand(stored), claim(i));
    }
    assert_eq!(open.proofs.len(), OpenClaims::SLOTS);
    for _ in 0..2 {
        assert_eq!(open.pack(claim(OpenClaims::SLOTS + 1)), claim(OpenClaims::SLOTS + 1));
        assert_eq!(open.pack(claim(OpenClaims::SLOTS)), first);
    }
    open.tags.insert(open.hash.hash_one(&claim(OpenClaims::SLOTS + 1).proof), 0);
    assert_eq!(open.pack(claim(OpenClaims::SLOTS + 1)), claim(OpenClaims::SLOTS + 1));
    open.tags.clear();
    assert_eq!(open.pack(claim(OpenClaims::SLOTS)), first);
    assert_eq!(open.expand(first), claim(OpenClaims::SLOTS));
}

#[test]
fn proof_codes_stay_live_until_the_last_coded_order_leaves() {
    use lines::Document;
    let mut l = Ledger::default();
    let proof = |i: u8| format!("sha256-{}", check::hash(&[i]));
    l.add(0, "deposit p 100000").unwrap();
    for i in 0..64 {
        for j in 0..3 {
            l.add(0, &format!("offer old{i}.{j} p 20 {}", proof(i))).unwrap();
        }
    }
    l.settle();
    drop(l.parts());
    assert_eq!(l.open.proofs.len(), 64);
    for i in [0, 63] {
        let old = proof(i);
        let new = proof(i + 64);
        l.add(0, &format!("cancel old{i}.1 p")).unwrap();
        assert!(l.open.vacant.is_empty());
        l.add(0, &format!("offer early{i} p 20 {new}")).unwrap();
        assert_eq!(l.active_claim(&format!("old{i}.2")).unwrap().proof, old);
        l.add(0, &format!("prove old{i}.2 m {i:02x}")).unwrap();
        assert_eq!(l.open.vacant, [i as usize]);
        l.open.tags.clear();
        l.open.vacant.clear();
        for j in 0..2 {
            l.add(0, &format!("offer new{i}.{j} p 20 {new}")).unwrap();
        }
        assert!(l.open.vacant.is_empty());
        assert_eq!(l.open.rows.get(&format!("new{i}.1")).unwrap().0.proof.len(), 1);
        assert_eq!(l.active_claim(&format!("new{i}.1")).unwrap().proof, new);
        for j in 0..3 {
            assert_eq!(l.find(&format!("old{i}.{j}")).unwrap().proof, old);
        }
        l.add(0, &format!("reuse old{i}.0 m old{i}.2")).unwrap();
        assert!(l.open.vacant.is_empty());
    }
}

#[test]
fn active_claim_tracks_packed_offers_and_excludes_paid_jobs() {
    use lines::Document;
    let mut ledger = Ledger::default();
    let proof = format!("sha256-{}", check::hash(b"x"));
    ledger.add(0, "deposit p 100").unwrap();
    ledger.add(0, &format!("offer id p 20 m {proof}")).unwrap();
    let expected = ledger.find("id").unwrap();
    assert_eq!(ledger.active_claim("id"), Some(expected.borrowed()));
    ledger.open.rows.parts();
    assert_eq!(ledger.active_claim("id"), Some(expected.borrowed()));
    ledger.add(0, "prove id m 78").unwrap();
    assert!(ledger.active_claim("id").is_none());
    assert!(ledger.find("id").is_some());
    assert!(ledger.active_claim("missing").is_none());
}

#[test]
fn prefixed_watch_keeps_suffixes_and_matches_full_watch_tokens() {
    use lines::Document;
    let mut ledger = Ledger::default();
    for line in ["deposit p 1000", "offer 건-a p 10", "pay p m 20 건-old"] {
        ledger.add(0, line).unwrap();
    }
    let full = ledger.watch_prefixed_phases("", &["건-a", "건-old", "건-나", "건-a"], "rev");
    let packed = ledger.watch_prefixed_phases("건-", &["a", "old", "나", "a"], "rev");
    assert_eq!(packed, full);
    assert_eq!(ledger.watch.lock().unwrap().as_ref().unwrap().names, "a나");
    for line in ["offer 나 p 20", "offer other-나 p 20", "cancel 건-a p", "offer 건-나 p 20"] {
        ledger.add(0, line).unwrap();
    }
    let (_, changes) = ledger.phase_changes(&packed.0, "next").unwrap();
    assert_eq!(changes.len(), 2);
    assert_eq!(changes[ledger.find("건-a").unwrap().phase_name()], [0, 3]);
    assert_eq!(changes[ledger.find("건-나").unwrap().phase_name()], [2]);
}

#[test]
fn exact_marker_follows_maker_scope_and_offer_lifetime() {
    use lines::Document;
    let mut ledger = Ledger::default();
    let proof = format!("sha256-{}", check::hash(b"x"));
    let marker = ledger.exact_marker("m");
    for line in [
        "deposit p 1000",
        "deposit m 100",
        "offer manual p 20",
        &format!("offer own m 20 {proof}"),
        &format!("offer private p 20 rival {proof}"),
        "prove private rival 78",
    ] {
        ledger.add(0, line).unwrap();
        assert_eq!(marker, ledger.exact_marker("m"));
    }
    for line in
        [&format!("offer old p 20 {proof}"), &format!("offer src p 10 m {proof}"), "prove src m 78", "cancel old p"]
    {
        let before = ledger.exact_marker("m");
        ledger.add(0, line).unwrap();
        assert_ne!(before, ledger.exact_marker("m"));
    }
    let before = ledger.exact_marker("m");
    assert_ne!(before, ledger.exact_marker("rival"));
    assert_ne!(before, ledger.exact_marker("m"));
    assert_ne!(before, Ledger::default().exact_marker("m"));
}

#[test]
fn exact_history_rejects_gaps_and_never_crosses_makers() {
    use lines::Document;
    let mut l = Ledger::default();
    let proof = format!("sha256-{}", check::hash(b"x"));
    for line in ["deposit p 100000", &format!("offer src p 10 {proof}"), "prove src m 78"] {
        l.add(0, line).unwrap();
    }
    let start = l.exact_marker("m");
    l.add(0, &format!("offer first p 30 {proof}")).unwrap();
    let second = l.exact_marker("m");
    for i in 0..EXACT_HISTORY {
        l.add(0, &format!("offer j{i} p 20 {proof}")).unwrap();
    }
    assert!(l.exact_changes_since(&start).is_none());
    assert_eq!(
        l.exact_changes_since(&second).unwrap().collect::<Vec<_>>(),
        vec![ExactChange::Added(19); EXACT_HISTORY]
    );
    let rival = l.exact_marker("other");
    assert!(l.exact_changes_since(&second).is_none());
    l.add(0, &format!("offer last p 80 {proof}")).unwrap();
    assert_eq!(l.exact_changes_since(&rival).unwrap().collect::<Vec<_>>(), [ExactChange::Added(0)]);
    let back = l.exact_marker("m");
    l.add(0, &format!("offer new p 40 m {proof}")).unwrap();
    assert_eq!(l.exact_changes_since(&back).unwrap().collect::<Vec<_>>(), [ExactChange::Added(38)]);
    l.add(0, "cancel first p").unwrap();
    assert_eq!(
        l.exact_changes_since(&back).unwrap().collect::<Vec<_>>(),
        [ExactChange::Added(38), ExactChange::Removed(28)]
    );
    let before = l.exact_marker("m");
    l.add(0, "reuse new m src").unwrap();
    assert_eq!(l.exact_changes_since(&before).unwrap().collect::<Vec<_>>(), [ExactChange::Removed(38)]);
}
#[test]
fn compact_ranks_keep_decimal_cursors_and_page_byte_limits() {
    let mut ledger = Ledger::default();
    let mut offers = Vec::new();
    let mut mine = Vec::new();
    let amounts =
        [2, 9, 10, 11, 99, 100, 999, 1000, 10000, 100000, 1000000, 10000000, 100000000, 999999999, 1000000000];
    for (i, amount) in amounts.into_iter().enumerate() {
        for suffix in ["a", "aa", "한"] {
            let id = name!("order-{i}-{suffix}");
            let since = [0, 1, 92, 93, 99, 100, 999, 10000][i % 8];
            let c = Claim { amount, payer: "p".into(), since, ..Claim::default() };
            for key in c.lists(&id) {
                ledger.lists.insert(key, ());
            }
            offers.push((name!("{:010} {id}", 9_999_999_999u64 - amount), id.clone()));
            mine.push((name!("{:010} {id}", since + WINDOW), id));
        }
    }
    let all = mine.iter().map(|(key, id)| (name!("p {key}"), id.clone())).collect();
    for (list, mut rows) in [("offers", offers), ("mine p", mine), ("mine", all)] {
        rows.sort();
        let mut cursors = BTreeSet::new();
        for (place, _) in &rows {
            for (at, _) in place.char_indices() {
                cursors.insert(place[..at].to_owned());
            }
            cursors.insert(place.to_string());
            cursors.insert(format!("{place}\0"));
        }
        for cursor in ["9999999999", "9:", "9999x", "999999999:", "0", "00/", "00000000", "한"] {
            cursors.insert(cursor.to_owned());
        }
        for from in cursors {
            let start = rows.partition_point(|(place, _)| place.as_str() < from.as_str());
            assert!(ledger.positions(list, &from).eq(rows[start..].iter().cloned()), "{list} {from:?}");
        }
    }
    let rows: Vec<_> = ledger.positions("offers", "").collect();
    let size = rows[0].1.len() + 1 + rows[1].1.len();
    for (limit, bytes, taken) in [(0, size, 0), (10, 0, 0), (10, size - 1, 1), (10, size, 2), (2, 1000, 2)] {
        let (ids, next) = ledger.offer_page("", limit, bytes);
        assert!(ids.split_ascii_whitespace().eq(rows[..taken].iter().map(|(_, id)| id.as_str())));
        assert_eq!(next, Some(rows[taken].0.clone()));
    }
}

#[test]
fn watch_stores_one_state_per_live_id_and_replays_every_position() {
    use lines::Document;
    let mut ledger = Ledger::default();
    ledger.add(0, "deposit p 100").unwrap();
    ledger.add(0, "pay p m 10 archived").unwrap();
    let ids = ["xz", "archived", "x", "xx"].repeat(8192);
    let (token, counts) = ledger.watch_phase_block("", &ids, "start", 1, None).unwrap();
    assert_eq!(counts["missing"], 24576);
    {
        let guard = ledger.watch.lock().unwrap();
        let watch = guard.as_ref().unwrap();
        assert_eq!(watch.slots.len(), 3);
        assert_eq!(watch.names.len(), 5);
        assert_eq!((watch.order.len(), watch.width, watch.copies), (3, 4, 8192));
    }
    ledger.add(0, "offer xx p 10").unwrap();
    let (token, counts) = ledger.phase_counts(&token, "offered").unwrap();
    assert_eq!(counts["offered"], 8192);
    ledger.add(0, "cancel xx p").unwrap();
    let (_, changes) = ledger.phase_changes(&token, "closed").unwrap();
    assert!(changes["cancelled"].iter().copied().eq((3..ids.len()).step_by(4)));
}

#[test]
fn watch_identity_order_is_lazy_and_preserves_archived_gaps() {
    use lines::Document;
    for archived in [None, Some("a"), Some("b"), Some("d")] {
        let mut ledger = Ledger::default();
        ledger.add(0, "deposit p 100").unwrap();
        if let Some(id) = archived {
            ledger.add(0, &format!("pay p m 10 {id}")).unwrap();
        }
        let ids = ["a", "a", "b", "c", "c", "d"];
        let (token, phases) = ledger.watch_prefixed_phases("", &ids, "base");
        let expected: Vec<_> =
            ids.iter().enumerate().filter_map(|(i, &id)| (Some(id) != archived).then_some(i)).collect();
        assert_eq!(phases.iter().filter(|v| v.is_none()).count(), expected.len());
        {
            let guard = ledger.watch.lock().unwrap();
            let order = &guard.as_ref().unwrap().order;
            if matches!(archived, Some("a" | "b")) {
                assert_eq!(order, &expected);
            } else {
                assert_eq!(order.capacity(), 0);
            }
        }
        for id in ["d", "c", "b", "a"] {
            if Some(id) != archived {
                ledger.add(0, &format!("offer {id} p 10")).unwrap();
            }
        }
        assert_eq!(ledger.phase_changes(&token, "next").unwrap().1["offered"], expected);
    }
}

#[test]
fn watch_sorts_equal_leading_bytes_and_partial_utf8_by_full_id() {
    use lines::Document;
    let ids = ["한나", "한가", "한나", "가가", "한마", "하나"];
    let mut ledger = Ledger::default();
    ledger.add(0, "deposit p 100").unwrap();
    let (token, _) = ledger.watch_phase_block("job-", &ids, "base", 1, None).unwrap();
    ledger.add(0, "offer job-한나 p 10").unwrap();
    ledger.add(0, "offer job-한라 p 10").unwrap();
    let (token, changes) = ledger.phase_changes(&token, "next").unwrap();
    assert_eq!(changes["offered"], [0, 2]);
    ledger.add(0, "offer job-한가 p 10").unwrap();
    let counts = ledger.phase_counts(&token, "end").unwrap().1;
    assert_eq!((counts["missing"], counts["offered"]), (3, 3));
}

#[test]
fn watch_permutations_match_full_keys_for_mixed_width_and_colliding_ids() {
    let pool = ["aaaa20", "aaaa10", "zzzz00", "aaaa11", "한글", "한강", "", "a", "z9"];
    for width in [6, pool.len()] {
        for len in [0, 1, 2, 31, 255, 32768] {
            let ids: Vec<_> = (0..len).map(|i| pool[(i * 17 + i / 7) % width]).collect();
            let mut order = watch_order(&ids);
            if order.is_empty() {
                order.extend(0..len);
            }
            assert!(order.is_sorted_by(|&a, &b| watch_key(ids[a]) <= watch_key(ids[b])));
            order.sort_unstable();
            assert!(order.into_iter().eq(0..len));
        }
    }
}

#[test]
fn exact_watch_period_matches_exhaustive_binary_sequences() {
    assert_eq!(watch_period(&[]), 0);
    for n in 1..=13 {
        for bits in 0..1 << n {
            let ids: Vec<_> = (0..n).map(|i| if bits & (1 << i) == 0 { "a" } else { "b" }).collect();
            let expected = (1..=n).find(|&k| n % k == 0 && ids.chunks(k).all(|part| part == &ids[..k])).unwrap();
            assert_eq!(watch_period(&ids), expected);
        }
    }
}

#[test]
fn repeated_watch_preserves_tokens_phases_and_cursor_on_rejection() {
    use lines::Document;
    use sha2::{Digest, Sha256};
    let mut l = Ledger::default();
    l.add(0, "deposit p 100").unwrap();
    l.add(0, "pay p m 10 j-z").unwrap();
    for n in [1, 7, 101, 8192] {
        let ids = ["나", "a", "z", "나"];
        let mut hash = Sha256::new();
        hash.update("rev");
        for id in ids.repeat(n) {
            let full = format!("j-{id}");
            hash.update((full.len() as u64).to_le_bytes());
            hash.update(full);
        }
        let mut phases = vec![Some("old")];
        let (token, counts) = l.watch_phase_block("j-", &ids, "rev", n, Some(&mut phases)).unwrap();
        assert_eq!(token, lines::to_hex(&hash.finalize()));
        assert_eq!(phases, [None, None, Some("given"), None]);
        assert_eq!(counts["missing"], 3 * n);
        for invalid in [0, 8193, usize::MAX] {
            assert!(l.watch_phase_block("j-", &ids, "other", invalid, Some(&mut phases)).is_none());
            assert_eq!(phases.len(), 4);
            assert_eq!(l.phase_counts(&token, "rev").unwrap().1, counts);
        }
    }
}

#[test]
fn borrowed_claims_match_owned_across_coded_offers_and_paid_receipts() {
    use lines::Document;
    let mut ledger = Ledger::default();
    let proof = format!("sha256-{}", check::hash(b"x"));
    for line in [
        "deposit p 10000",
        &format!("offer src p 10 {proof}"),
        "prove src m 78",
        &format!("offer first p 20 {proof}"),
        &format!("offer second p 30 {proof}"),
        &format!("offer third p 40 {proof}"),
        "pay p m 20 gift",
    ] {
        ledger.add(0, line).unwrap();
    }
    assert_eq!(ledger.open.rows.get("second").unwrap().0.proof.len(), 1);
    let marker = ledger.exact_marker("m");
    ledger.add(0, "reuse second m src").unwrap();
    ledger.add(0, "cancel third p").unwrap();
    ledger.settle();
    let changes: Vec<_> = ledger.exact_changes_since(&marker).unwrap().collect();
    assert_eq!(changes, [ExactChange::Removed(28), ExactChange::Removed(38)]);
    let mut read = ledger.claim_views();
    for id in ["first", "second", "third", "gift", "absent", "src", "first", "first", "second", "absent"] {
        let full = ledger.find(id);
        let view = read(id);
        assert_eq!(view, full.as_ref().map(Claim::borrowed));
        assert_eq!(view.as_ref().and_then(|c| c.payout()), full.as_ref().and_then(|c| c.payout()));
    }
}

#[test]
fn paid_proof_storage_can_be_reused_after_mismatch_and_archive_failure() {
    use lines::Document;
    let mut ledger = Ledger::default();
    ledger.add(0, "deposit p 1000").unwrap();
    let proof = |byte: u8| format!("sha256-{}", check::hash(&[byte]));
    for byte in [1, 2] {
        for id in ["src", "a", "b"] {
            ledger.add(0, &format!("offer {id}{byte} p 20 {}", proof(byte))).unwrap();
        }
        ledger.add(byte as u64, &format!("prove src{byte} m {byte:02x}")).unwrap();
    }
    for id in ["a1", "a2", "b1", "b2"] {
        assert_eq!(ledger.open.rows.get(id).unwrap().0.proof.len(), 1);
    }
    let prior = ledger.find("a1").unwrap();
    assert!(ledger.add(0, "reuse a1 m src2").is_err());
    assert!(ledger.check("reuse a1 m src1").is_ok());
    FAIL_ARCHIVE.set(1);
    assert!(ledger.add(0, "reuse a1 m src1").is_err());
    assert_eq!(ledger.find("a1"), Some(prior));
    ledger.add(0, "reuse a1 m src1").unwrap();
    let storage = ledger.open.proof_buffer.as_ptr();
    for event in ["reuse a2 m src2", "prove b1 m 01", "reuse b2 m src2"] {
        ledger.add(3, event).unwrap();
        assert_eq!(ledger.open.proof_buffer.as_ptr(), storage);
    }
    for (id, byte, offset) in [("a1", 1, 1), ("a2", 2, 2), ("b1", 1, 3), ("b2", 2, 2)] {
        let claim = ledger.find(id).unwrap();
        assert_eq!(claim.proof, proof(byte));
        assert_eq!(claim.content, Some(offset));
        assert_eq!(claim.payout().unwrap().earned, 19);
    }
    assert_eq!(ledger.paid_source("m", &proof(1)).unwrap(), "b1");
    assert_eq!(ledger.paid_source("m", &proof(2)).unwrap(), "src2");
}

#[test]
fn demand_tracks_skipped_proofs_and_invalidates_on_text_changes() {
    use lines::Document;
    let mut l = Ledger::default();
    let rule = format!("check-{}", check::hash(b"has x"));
    let digest = format!("sha256-{}", check::hash(b"x"));
    for event in ["deposit p 500", "deposit m 100", "check 6861732078", &format!("offer existing p 20 {digest}")] {
        l.add(0, event).unwrap();
    }
    let initial = l.demand_marker("m");
    for (event, expected) in [
        ("cancel existing p".to_string(), -1),
        ("offer manual p 20".into(), -1),
        (format!("offer private p 20 other {rule}"), -1),
        (format!("offer self m 20 {rule}"), 0),
        (format!("offer hash p 30 m {digest}"), 1),
        ("prove hash m 78".into(), 0),
        ("cancel self m".into(), -1),
    ] {
        l.add(0, &event).unwrap();
        assert_eq!(l.demand_marker("m").skipped_since(&initial), Some(expected));
    }
    for line in [
        format!("offer one p 20 {rule}"),
        format!("offer two p 20 m {rule}"),
        "cancel one p".into(),
        "cancel two p".into(),
    ] {
        let before = l.demand_marker("m");
        l.add(0, &line).unwrap();
        assert_eq!(l.demand_marker("m").skipped_since(&before), None);
    }
    let end = l.demand_marker("m");
    assert_eq!(l.demand_marker("other").skipped_since(&end), None);
    assert_eq!(l.demand_marker("m").skipped_since(&end), None);
    assert_eq!(Ledger::default().demand_marker("m").skipped_since(&end), None);
}

#[test]
fn demand_ids_follow_compressed_runs_and_expire_as_a_unit() {
    use lines::Document;
    let mut l = Ledger::default();
    let proof = format!("check-{}", check::hash(b"has x"));
    l.add(0, "check 6861732078").unwrap();
    l.add(0, "deposit p 10000").unwrap();
    let start = l.demand_marker("m");
    for i in 0..DEMAND_IDS {
        l.add(0, &format!("offer j{i} p {} m {proof}", 10 + i % 2)).unwrap();
    }
    let mid = l.demand_marker("m");
    let edits = l.demand_edits_since(&start, &mid).unwrap();
    assert!(
        edits
            .map(|(id, c)| (id.to_owned(), c.reward.earned))
            .eq((0..DEMAND_IDS).map(|i| (format!("j{i}"), 10 + (i % 2) as u64)))
    );
    l.add(0, "cancel j3 p").unwrap();
    let end = l.demand_marker("m");
    assert!(l.demand_edits_since(&start, &end).is_none());
    assert!(l.demand_edits_since(&mid, &end).unwrap().map(|(id, c)| (id, c.added)).eq([("j3", false)]));
    assert!(l.demand_edits_since(&mid, &l.demand_marker("other")).is_none());
}

#[test]
fn demand_history_is_bounded_and_never_crosses_makers_or_expiry() {
    use lines::Document;
    let mut l = Ledger::default();
    let proof = format!("check-{}", check::hash(b"has x"));
    for line in ["check 6861732078", "grant p 10000"] {
        l.add(0, line).unwrap();
    }
    let start = l.demand_marker("m");
    for i in 0..DEMAND_HISTORY {
        l.add(0, &format!("offer j{i} p {} m {proof}", 10 + i % 3)).unwrap();
    }
    let middle = l.demand_marker("m");
    let (n, mut changes) = l.demand_changes_since(&start, &middle).unwrap();
    assert_eq!(n, 0);
    assert!(
        changes
            .by_ref()
            .enumerate()
            .all(|(i, c)| c.proof == proof && c.assigned && c.reward.free == 10 + (i % 3) as u64 && c.added)
    );
    drop(changes);
    l.add(0, "cancel j0 p").unwrap();
    let last = l.demand_marker("m");
    assert!(l.demand_changes_since(&start, &last).is_none());
    assert!(l.demand_changes_since(&start, &middle).is_none());
    let (_, mut removed) = l.demand_changes_since(&middle, &last).unwrap();
    let c = removed.next().unwrap();
    assert!(!c.added && c.reward.free == 10 && c.proof == proof);
    assert!(removed.next().is_none());
    drop(removed);
    l.add(0, "season").unwrap();
    let after = l.demand_marker("m");
    assert!(l.demand_changes_since(&last, &after).is_none());
    assert!(l.demand_changes_since(&after, &l.demand_marker("other")).is_none());
}

#[test]
fn demand_runs_resume_inside_repeated_changes_and_preserve_fee_inputs() {
    use lines::Document;
    let mut l = Ledger::default();
    let proof = format!("check-{}", check::hash(b"has x"));
    for line in ["check 6861732078", "grant p 21", "deposit p 100000", "deposit q 100"] {
        l.add(0, line).unwrap();
    }
    let start = l.demand_marker("m");
    for i in 0..1024 {
        l.add(0, &format!("offer x{i} p 21 m {proof}")).unwrap();
    }
    let mid = l.demand_marker("m");
    assert_eq!(l.demand_changes.len(), 2);
    let mut runs = l.demand_runs_since(&start, &mid).unwrap().1;
    assert_eq!(runs.next().map(|(c, n)| (c.reward.free, n)), Some((21, 1)));
    assert_eq!(runs.next().map(|(c, n)| (c.reward.earned, n)), Some((21, 1023)));
    drop(runs);
    for i in 1024..1100 {
        l.add(0, &format!("offer x{i} p 21 m {proof}")).unwrap();
    }
    for line in [format!("offer public p 21 {proof}"), format!("offer other q 21 {proof}"), "cancel other q".into()] {
        l.add(0, &line).unwrap();
    }
    let end = l.demand_marker("m");
    let runs = l.demand_runs_since(&mid, &end).unwrap().1.map(|(c, n)| (n, c.assigned, c.added)).collect::<Vec<_>>();
    assert_eq!(runs, [(76, true, true), (1, false, true), (1, false, true), (1, false, false)]);
    assert_eq!(l.demand_changes_since(&mid, &end).unwrap().1.count(), 79);
    assert_eq!(l.demand_runs_since(&end, &end).unwrap().1.count(), 0);
}

#[test]
fn alternating_demand_resumes_at_every_offset_without_reordering_withdrawals() {
    use lines::Document;
    let mut l = Ledger::default();
    let proof = format!("check-{}", check::hash(b"has x"));
    for line in ["check 6861732078", "deposit p 100000", "deposit q 100000"] {
        l.add(0, line).unwrap();
    }
    let mut markers = Vec::new();
    for i in 0..1025 {
        markers.push(l.demand_marker("m"));
        let offer = if i % 2 == 0 { "p 21 m" } else { "q 22" };
        l.add(0, &format!("offer x{i} {offer} {proof}")).unwrap();
    }
    let end = l.demand_marker("m");
    assert_eq!(l.demand_changes.len(), 1);
    for (i, marker) in markers.iter().enumerate() {
        let mut ordered = l.demand_changes_since(marker, &end).unwrap().1;
        for j in i..1025 {
            let c = ordered.next().unwrap();
            assert_eq!(
                (c.payer.as_str(), c.assigned, c.reward.earned),
                if j % 2 == 0 { ("p", true, 21) } else { ("q", false, 22) }
            );
        }
        assert!(ordered.next().is_none());
        let mut counts = [0, 0];
        for (c, n) in l.demand_totals_since(marker, &end).unwrap().1 {
            counts[usize::from(c.payer == "q")] += n as usize;
        }
        assert_eq!(counts, [(1025 - i).div_ceil(2), (1025 - i) / 2]);
    }
    for line in ["cancel x0 p".to_owned(), format!("offer again p 21 m {proof}"), "cancel again p".to_owned()] {
        l.add(0, &line).unwrap();
    }
    let last = l.demand_marker("m");
    let changes = l.demand_totals_since(&end, &last).unwrap().1.map(|(c, n)| (c.added, n)).collect::<Vec<_>>();
    assert_eq!(changes, [(false, 1), (true, 1), (false, 1)]);
}

#[test]
fn demand_views_agree_with_ranked_pages_in_dense_sparse_and_payer_scans() {
    use lines::Document;
    let x = format!("sha256-{}", check::hash(b"x"));
    let y = format!("sha256-{}", check::hash(b"y"));
    for (many, sparse) in [(false, false), (false, true), (true, false)] {
        let mut l = Ledger::default();
        let payer = |i: usize| if many { format!("payer{i:04}") } else { "single".to_owned() };
        let id = |i: usize| format!("공유-주문-긴식별자-{i:04}");
        for i in 0..1024 {
            let p = payer(i);
            let by = if sparse && i % 64 != 0 {
                " other"
            } else if i % 2 == 0 {
                " m"
            } else {
                ""
            };
            let proof = if i % 3 == 0 { &x } else { &y };
            l.add(0, &format!("deposit {p} 100")).unwrap();
            l.add(0, &format!("offer {} {p} {}{by} {proof}", id(i), 10 + i % 17)).unwrap();
        }
        for stage in 0..3 {
            if stage == 1 {
                drop(l.parts());
            }
            if stage == 2 {
                l.add(0, &format!("cancel {} {}", id(0), payer(0))).unwrap();
                l.add(0, &format!("offer extra {} 25 {x}", payer(0))).unwrap();
            }
            l.settle();
            let expected: Vec<_> = merge(l.index("verify m", ""), l.index("proof", ""), |a, b| a.0 <= b.0).collect();
            for most in [0, 9, 10, 19, 26, u64::MAX] {
                for assigned in [true, false] {
                    let want = expected
                        .iter()
                        .filter(|(_, _, c)| c.by.is_empty() != assigned && c.amount <= most && c.payer != "m")
                        .map(|(_, id, c)| (std::borrow::Cow::Borrowed(id.as_str()), c.proof.as_str()));
                    assert!(l.proof_ids("m", assigned, most).eq(want.clone()));
                    let payers = want.clone().map(|(id, _)| l.active_claim(&id).unwrap().payer);
                    assert!(l.proof_offers("m", assigned, most).map(|(_, c)| c.payer).eq(payers));
                    let rewards = want.map(|(id, proof)| {
                        let reward = l.active_claim(&id).unwrap().reward;
                        (id, proof, reward)
                    });
                    assert!(l.proof_rewards("m", assigned, most).eq(rewards));
                }
            }
            for (public, assigned) in [(true, false), (false, true), (true, true)] {
                for who in ["m", "single", "payer0001"] {
                    let mut want = [false, true]
                        .into_iter()
                        .filter(|&side| if side { assigned } else { public })
                        .flat_map(|side| l.proof_offers(who, side, u64::MAX))
                        .map(|(id, c)| (id.into_owned(), c))
                        .collect::<Vec<_>>();
                    want.sort_by(|a, b| a.0.cmp(&b.0));
                    let rows = l.dense_offers(who, public, assigned, Some(usize::MAX)).unwrap();
                    assert!(rows.map(|(id, c)| (id.to_owned(), c)).eq(want));
                }
                assert!(l.dense_offers("m", public, assigned, Some(0)).is_none());
                assert_eq!(l.dense_offers("m", public, assigned, None).is_some(), !sparse);
            }
            let (grouped, all) = l.demand_views("m");
            assert_eq!(grouped, many);
            let mut actual = all.collect::<Vec<_>>();
            if grouped {
                assert!(actual.windows(2).all(|w| w[0].payer <= w[1].payer));
            }
            let mut borrowed = expected.iter().map(|(_, _, c)| c.borrowed()).collect::<Vec<_>>();
            for rows in [&mut borrowed, &mut actual] {
                rows.sort_by_key(|c| (c.payer, c.by, c.amount, c.proof));
            }
            assert_eq!(actual, borrowed);
            for i in [0, expected.len() / 2, expected.len() - 1] {
                let want = expected[i..].iter().map(|(pos, id, c)| (pos.clone(), id.clone(), c.borrowed()));
                assert!(l.proof_views("m", &expected[i].0).eq(want));
            }
        }
    }
}

#[test]
fn two_byte_proof_slots_survive_reopen_and_reuse_only_after_last_release() {
    use lines::Document;
    let mut l = Ledger::default();
    let proof = |i: usize| format!("sha256-{}", check::hash(i.to_string().as_bytes()));
    l.add(0, "deposit p 1000000").unwrap();
    for i in 0..130 {
        for j in 0..3 {
            l.add(0, &format!("offer job{i}.{j} p 10 {}", proof(i))).unwrap();
        }
    }
    let scratch = l.open.proof_buffer.as_ptr();
    l.add(0, &format!("offer extra p 10 {}", proof(129))).unwrap();
    assert_eq!(scratch, l.open.proof_buffer.as_ptr());
    l.settle();
    drop(l.parts());
    let old = l.open.rows.get("job127.1").unwrap().0.proof;
    assert_eq!(old.len(), 2);
    l.open.tags.clear();
    l.open.vacant.clear();
    l.add(0, "cancel job127.1 p").unwrap();
    l.add(0, "prove job127.2 m 313237").unwrap();
    for j in 0..2 {
        l.add(0, &format!("offer next{j} p 10 {}", proof(9000))).unwrap();
    }
    assert_eq!(l.open.rows.get("next1").unwrap().0.proof, old);
    assert_eq!(l.active_claim("next1").unwrap().proof, proof(9000));
    for j in 0..3 {
        assert_eq!(l.find(&format!("job127.{j}")).unwrap().proof, proof(127));
    }
    assert!(l.add(0, "reuse next1 m job127.2").is_err());
    assert_eq!(l.active_claim("job128.2").unwrap().proof, proof(128));
}

#[test]
fn a_recycled_slot_keeps_the_exact_length_of_each_proof_scheme() {
    let mut open = OpenClaims::default();
    for scheme in ["sha256", "check", "sha256"] {
        let claim = Claim { proof: name!("{scheme}-{0:064x}", 7), ..Claim::default() };
        assert_eq!(open.pack(claim.clone()), claim);
        let row = open.pack(claim.clone());
        let other = open.pack(claim.clone());
        assert_eq!(OpenClaims::code(&row.proof), Some(0));
        open.release(&row);
        assert_eq!(open.counts[0], 1);
        assert_eq!(open.lookup(&other.proof), Some(claim.proof.as_str()));
        open.release(&other);
        assert_eq!(open.counts[0], 0);
        assert_eq!(open.proofs.len(), 1);
    }
}

#[test]
fn live_offer_packing_preserves_borrowed_and_owned_claims_and_every_exception() {
    let offer = Claim {
        by: "제작자".into(),
        payer: "p".into(),
        proof: "!".into(),
        offered: 128,
        since: 128,
        reward: Purse { free: 17, earned: 999 },
        amount: 1016,
        ..Claim::default()
    };
    let mut rows = Map::default();
    let mut full = Map::default();
    full.insert("j".into(), offer.clone());
    rows.insert("j".into(), OpenRow(offer.clone()));
    assert!(rows.parts()[0].minimum_bytes() < full.parts()[0].minimum_bytes());
    let exceptions: [fn(&mut Claim); 12] = [
        |_| {},
        |c| c.amount = 0,
        |c| c.paid_free = 1,
        |c| c.since = 0,
        |c| c.is_doubted = true,
        |c| c.content = Some(0),
        |c| c.disputed_by = "d".into(),
        |c| c.judged_by = "j".into(),
        |c| c.bond.earned = 1,
        |c| c.stake.free = 1,
        |c| c.phase = Phase::Open,
        |c| c.phase = Phase::Disputed,
    ];
    for change in exceptions {
        let mut claim = offer.clone();
        change(&mut claim);
        rows.insert("j".into(), OpenRow(claim.clone()));
        for _ in 0..2 {
            assert_eq!(rows.get("j").unwrap().0, claim);
            assert_eq!(rows.view("j", OpenRow::borrowed).unwrap().unwrap().0, claim.borrowed());
            rows.parts();
        }
    }
}

#[test]
fn short_order_groups_keep_public_pages_and_late_ids_in_order() {
    use lines::Document;
    let mut ledger = Ledger::default();
    ledger.add(0, "deposit p 1000000").unwrap();
    let mut names: Vec<_> = (0..32768).map(|i| format!("j{i:06}")).collect();
    for id in &names {
        ledger.add(0, &format!("offer {id} p 10")).unwrap();
    }
    ledger.settle();
    assert!(ledger.ids.dictionary.prefixes.len() > 48);
    drop(ledger.parts());
    for id in ["a", "j", "j000", "j000999한", "j015500a", "j032767z", "j040000", "한글"] {
        ledger.add(0, &format!("offer {id} p 10")).unwrap();
        names.push(id.into());
    }
    ledger.add(0, "cancel j000999 p").unwrap();
    names.retain(|s| s != "j000999");
    names.sort();
    ledger.settle();
    for _ in 0..2 {
        let mut cursor = None;
        let mut found = Vec::new();
        loop {
            let (ids, next) = ledger.offer_page(cursor.as_deref().unwrap_or(""), 511, 65536);
            found.extend(ids.split_ascii_whitespace().map(str::to_owned));
            if next.is_none() {
                break;
            }
            cursor = next;
        }
        assert_eq!(found, names);
        drop(ledger.parts());
    }
}

#[test]
fn short_price_ranks_seek_like_decimal_cursors_even_between_digits() {
    let mut public = Vec::new();
    let mut packed = Vec::new();
    for amount in (0..=110).chain([999, 1000, 9999, 10000, 999999999, 1000000000]).rev() {
        let rank = price_key(amount);
        assert_eq!(rank.len() == 1, amount < 80);
        for id in ["a", "ab", "한글"] {
            let cursor = name!("{} {id}", dear(amount));
            let key = name!("{rank} {id}");
            assert_eq!(price_cursor(&key, id, id), cursor);
            assert_eq!(packed_price(&cursor), key);
            public.push(cursor);
            packed.push(key);
        }
    }
    assert!(public.is_sorted() && packed.is_sorted());
    for cursor in &public {
        for end in 0..=10 {
            for suffix in ["", " ", "/", "0", "9", ":", "한글"] {
                let seek = name!("{}{suffix}", &cursor[..end]);
                let rank = packed_price(&seek);
                assert_eq!(public.partition_point(|x| x < &seek), packed.partition_point(|x| x < &rank), "{seek}");
            }
        }
    }
}

#[test]
fn dense_payments_keep_later_deadlines_live_until_indexes_are_rebuilt() {
    use lines::Document;
    for (left, later) in [(1, false), (128, true), (129, true)] {
        let mut ledger = Ledger::default();
        for line in ["deposit p 1000000", "deposit m 1000000"] {
            ledger.add(0, line).unwrap();
        }
        for i in 0..1024 + left {
            let id = format!("{i:05}-long-order-name-for-ranking");
            ledger.add(0, &format!("offer {id} p 20 m")).unwrap();
            if i >= left {
                ledger.add(0, &format!("claim {id} m")).unwrap();
            }
        }
        ledger.add(0, "day").unwrap();
        if later {
            ledger.add(0, "claim 00000-long-order-name-for-ranking m").unwrap();
        }
        ledger.settle();
        assert!(!ledger.ids.ranges.is_empty());
        drop(ledger.parts());
        for _ in 1..WINDOW {
            ledger.add(0, "day").unwrap();
        }
        assert_eq!(ledger.rebuild, left <= 128);
        assert_eq!(ledger.list("due", "").count(), usize::from(later));
        assert_eq!(ledger.find("01023-long-order-name-for-ranking").unwrap().phase, Phase::Paid);
        ledger.add(0, "offer extra p 20 m").unwrap();
        ledger.add(0, "claim extra m").unwrap();
        assert_eq!(ledger.list("due", "").count(), 1 + usize::from(later));
        ledger.add(0, "day").unwrap();
        ledger.settle();
        assert_eq!(
            ledger.find("00000-long-order-name-for-ranking").unwrap().phase,
            if later { Phase::Paid } else { Phase::Offered }
        );
        assert_eq!(ledger.list("due", "").count(), 1);
        assert_eq!(ledger.list("offers", "").count(), left - usize::from(later));
        for _ in 1..WINDOW {
            ledger.add(0, "day").unwrap();
        }
        ledger.settle();
        assert_eq!(ledger.find("extra").unwrap().phase, Phase::Paid);
        assert_eq!(ledger.list("due", "").count(), 0);
        assert_eq!(ledger.list("of p", "").count(), left - usize::from(later));
    }
}

#[test]
fn watch_range_rejects_alternate_spellings_and_overflow() {
    for reverse in [false, true] {
        let mut keys: Vec<_> = (0..257).map(|i| format!("주문-{:03}", 901 + 3 * i)).collect();
        if reverse {
            keys.reverse();
        }
        let mut ids: Vec<_> = keys.iter().map(String::as_str).collect();
        let range = WatchRange::detect(&ids).unwrap();
        for (i, key) in ids.iter().enumerate() {
            assert_eq!(range.position(key), Some(i));
        }
        for invalid in [
            "주문-0901",
            "주문-902",
            "주문-+901",
            "주문-1000x",
            "주문--901",
            "주문-９０１",
            "주문-09001",
            "주문-9223372036854775808",
            "주문-",
            "x901",
        ] {
            assert_eq!(range.position(invalid), None);
        }
        ids[255] = ids[12];
        assert!(WatchRange::detect(&ids).is_none());
    }
    let large: Vec<_> = (0..128).map(|i| format!("k{}", i64::MAX - i)).collect();
    let ids: Vec<_> = large.iter().map(String::as_str).collect();
    let range = WatchRange::detect(&ids).unwrap();
    assert_eq!(range.position(ids[127]), Some(127));
    assert_eq!(range.position("k9223372036854775808"), None);
}

#[test]
fn watch_range_matches_materialized_positions_and_releases_uniform_pages() {
    use lines::Document;
    let mut l = Ledger::default();
    l.add(0, "deposit p 100000").unwrap();
    let names: Vec<_> = (0..259).rev().map(|i| format!("{:03}", 700 + 3 * i)).collect();
    let suffixes: Vec<_> = names.iter().map(String::as_str).collect();
    let full: Vec<_> = names.iter().map(|s| format!("job-{s}")).collect();
    let ids: Vec<_> = full.iter().map(String::as_str).collect();
    let (token, labels) = l.watch_prefixed_phases("", &ids.repeat(3), "start");
    let mut out = Vec::new();
    let (again, counts) = l.watch_phase_block("job-", &suffixes, "start", 3, Some(&mut out)).unwrap();
    assert_eq!((again, out.repeat(3)), (token.clone(), labels));
    assert_eq!(counts["missing"], 777);
    let uniform = |l: &Ledger| {
        let guard = l.watch.lock().unwrap();
        let w = guard.as_ref().unwrap();
        assert!(w.order.is_empty() && w.slots.is_empty() && w.names.is_empty());
        let pages = &w.range.as_ref().unwrap().pages;
        if pages.is_empty() {
            return w.width.div_ceil(WATCH_PAGE);
        }
        pages.iter().filter(|page| matches!(page, WatchPage::Same(_))).count()
    };
    assert_eq!(uniform(&l), 3);
    for id in ["job-0700", "job-701", "job-697", "job-1477", "other-700"] {
        l.add(0, &format!("offer {id} p 10")).unwrap();
    }
    assert!(l.phase_changes(&token, "extra").unwrap().1.is_empty());
    assert_eq!(uniform(&l), 3);
    for i in [0, 127, 128, 258] {
        l.add(0, &format!("offer {} p 10", ids[i])).unwrap();
    }
    assert!(l.phase_changes("wrong", "bad").is_none());
    let (token, delta) = l.phase_changes(&token, "sparse").unwrap();
    assert_eq!(delta["offered"], [0, 127, 128, 258, 259, 386, 387, 517, 518, 645, 646, 776]);
    for (i, id) in ids.iter().enumerate() {
        if ![0, 127, 128, 258].contains(&i) {
            l.add(0, &format!("offer {id} p 10")).unwrap();
        }
    }
    let (token, counts) = l.phase_counts(&token, "filled").unwrap();
    assert_eq!(counts["offered"], 777);
    assert_eq!(uniform(&l), 3);
    for i in [128, 258, 0] {
        l.add(0, &format!("cancel {} p", ids[i])).unwrap();
    }
    let (token, changes) = l.phase_changes(&token, "cancel").unwrap();
    assert_eq!(changes["cancelled"], [0, 128, 258, 259, 387, 517, 518, 646, 776]);
    let counts = l.phase_counts(&token, "final").unwrap().1;
    assert_eq!((counts["cancelled"], counts["offered"]), (9, 768));
}

#[test]
fn watch_range_handles_mixed_initial_states_and_skips_an_archived_block() {
    use lines::Document;
    let mut l = Ledger::default();
    l.add(0, "deposit p 100000").unwrap();
    let keys: Vec<_> = (0..300).map(|i| format!("j{i}")).collect();
    let ids: Vec<_> = keys.iter().map(String::as_str).collect();
    for (i, id) in ids.iter().enumerate() {
        l.add(0, &format!("offer {id} p 10")).unwrap();
        if i % 2 == 0 {
            l.add(0, &format!("cancel {id} p")).unwrap();
        }
    }
    let (token, phases) = l.watch_prefixed_phases("", &ids, "t");
    for (i, label) in phases.into_iter().enumerate() {
        assert_eq!(label, Some(if i % 2 == 0 { "cancelled" } else { "offered" }));
    }
    for id in ids.iter().skip(1).step_by(2) {
        l.add(0, &format!("cancel {id} p")).unwrap();
    }
    assert_eq!(l.phase_changes(&token, "t2").unwrap().1["cancelled"], (1..300).step_by(2).collect::<Vec<_>>());
    let (_, totals) = l.watch_phase_block("", &ids, "t2", 1, None).unwrap();
    assert_eq!(totals["cancelled"], 300);
    assert!(l.watch.lock().unwrap().as_ref().unwrap().range.is_none());
}

#[test]
fn numbered_phase_watch_matches_explicit_ids_and_preserves_cursor_on_invalid_input() {
    use lines::Document;
    let mut ledger = Ledger::default();
    ledger.add(0, "deposit p 10000").unwrap();
    for n in [97, 101, 513] {
        ledger.add(0, &format!("offer 일-{n:02} p 10")).unwrap();
    }
    for (first, end, step, digits, repeat) in [(97, 641, 2, 2, 3), (97, 98, 999, 3, 2), (0, 32768, 1, 5, 1)] {
        let numbers = (first..end).step_by(step);
        let ids: Vec<_> = numbers.clone().map(|n| format!("일-{n:0digits$}")).collect();
        let keys: Vec<_> = ids.iter().map(String::as_str).collect();
        let (token, labels) = ledger.watch_prefixed_phases("", &keys.repeat(repeat), "start");
        let mut out = Vec::new();
        let (again, counts) =
            ledger.watch_numbered_phases("일-", digits, numbers, "start", repeat, |label| out.push(label)).unwrap();
        assert_eq!(again, token);
        assert_eq!(out.repeat(repeat), labels);
        assert_eq!(counts.values().sum::<usize>(), labels.len());
        for (prefix, digits, range, copies) in [
            ("", 1, 0..0, 1),
            ("", 1, 0..32769, 1),
            ("", 1, 0..2, 16385),
            ("", 0, 0..1, 1),
            ("", 9, 999999999..1000000001, 1),
            ("a".repeat(499).as_str(), 1, 9..11, 1),
        ] {
            assert!(
                ledger.watch_numbered_phases(prefix, digits, range.step_by(1), "bad", copies, |_| panic!()).is_none()
            );
        }
        assert_eq!(ledger.phase_counts(&token, "start").unwrap().1, counts);
    }
}

#[test]
fn watch_bits_promote_a_partial_tail_and_keep_dirty_pages_across_polls() {
    use lines::Document;
    let mut l = Ledger::default();
    l.add(0, "deposit p 100000").unwrap();
    let keys: Vec<_> = (0..32901).map(|i| format!("j{i:05}")).collect();
    let ids: Vec<_> = keys.iter().map(String::as_str).collect();
    let (mut token, _) = l.watch_prefixed_phases("", &ids, "0");
    for id in &ids[32896..] {
        l.add(0, &format!("offer {} p 10", id)).unwrap();
    }
    let (next, counts) = l.phase_counts(&token, "tail").unwrap();
    token = next;
    assert_eq!(counts["offered"], 5);
    assert_eq!(l.watch.lock().unwrap().as_ref().unwrap().range.as_ref().unwrap().pages.len(), 1);
    for round in 0..3 {
        let mut expected = Vec::new();
        for i in [32900, 127, 64, 63, 0, 128, 129, 32768] {
            if round == 0 && i != 32900 {
                l.add(0, &format!("offer {} p 10", ids[i])).unwrap();
            } else if (round == 0 && i == 32900) || (round == 1 && i == 64) || (round == 2 && i == 63) {
                l.add(0, &format!("cancel {} p", ids[i])).unwrap();
                expected.push(i);
            }
        }
        assert!(l.phase_changes("bad", "bad").is_none());
        let (next, delta) = l.phase_changes(&token, &round.to_string()).unwrap();
        assert_eq!(delta["cancelled"], expected);
        if round == 0 {
            assert_eq!(delta["offered"], [0, 63, 64, 127, 128, 129, 32768]);
        }
        token = next;
        assert!(l.phase_changes(&token, "same").unwrap().1.is_empty());
    }
    let counts = l.phase_counts(&token, "last").unwrap().1;
    assert_eq!((counts["offered"], counts["cancelled"], counts["missing"]), (9, 3, 32889));
}

#[test]
fn watch_bits_match_plain_slots_for_all_states_and_multiple_writes() {
    use lines::Document;
    let mut ledger = Ledger::default();
    ledger.add(0, "deposit p 100000").unwrap();
    let keys: Vec<_> = (0..385).map(|i| format!("j{i:03}")).collect();
    let ids: Vec<_> = keys.iter().map(String::as_str).collect();
    for i in (0..385).step_by(3) {
        ledger.add(0, &format!("offer {} p 10", ids[i])).unwrap();
    }
    let mut fast = ledger.start_watch("", &ids, "start", 2, None, Ledger::watch_token("", &ids, "start", 2));
    let mut plain = ledger.start_watch("", &ids, "start", 2, None, Ledger::watch_token("", &ids, "start", 2));
    plain.range = None;
    for (i, id) in ids.iter().enumerate() {
        plain.names.push_str(id);
        plain.slots.push(WatchSlot {
            end: plain.names.len(),
            through: i + 1,
            state: WatchState { last: i.is_multiple_of(3).then_some((Phase::Offered, false)), next: None },
        });
    }
    let phases = [
        Phase::Offered,
        Phase::Cancelled,
        Phase::Ignored,
        Phase::Open,
        Phase::Disputed,
        Phase::Paid,
        Phase::Refuted,
        Phase::Lapsed,
        Phase::Given,
    ];
    let mut seed = 55usize;
    for round in 0..75 {
        for n in 0..(round * 19 % 509) {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            let id = ids[seed % ids.len()];
            for watch in [&mut fast, &mut plain] {
                watch.record(id, Phase::Open, false);
                watch.record(id, phases[(round + n) % phases.len()], seed & 1 != 0);
            }
        }
        let poll = |watch: &mut PhaseWatch| {
            let mut changes = Vec::new();
            watch.advance(&round.to_string(), |label, _, range, _| changes.push((range.start, label)));
            changes.sort_unstable();
            (changes, watch.counts.clone(), watch.token.clone())
        };
        assert_eq!(poll(&mut fast), poll(&mut plain), "round {round}");
    }
}

#[test]
fn watch_pages_preserve_bit_boundaries_and_fifth_state() {
    let mut page = WatchPage::Same(None);
    let mut high = Vec::new();
    let states = [
        None,
        Some((Phase::Offered, false)),
        Some((Phase::Disputed, false)),
        Some((Phase::Disputed, true)),
        Some((Phase::Paid, false)),
    ];
    let mut expected = [None; WATCH_PAGE];
    for n in 2..=5 {
        for i in (0..WATCH_PAGE).map(|i| (i * 67) % WATCH_PAGE) {
            expected[i] = states[i % n];
            page.push(i, expected[i], &mut high, Some(1));
            assert_eq!(std::array::from_fn(|j| page.get(j, high.first())), expected);
        }
        assert!(matches!(
            (n, &page),
            (2, WatchPage::Pair { .. })
                | (3, WatchPage::Three { .. })
                | (4, WatchPage::Four { .. })
                | (5, WatchPage::Mixed(_))
        ));
    }
}

#[test]
fn watch_permutations_map_growth_and_padding_without_aliases() {
    for (first, width) in [(77, 2), (1, 5), (i64::MAX - 256, 1)] {
        let names: Vec<_> = (0..257).map(|i| format!("일-{:0width$}", first + (i * 97) % 257)).collect();
        let mut keys: Vec<_> = names.iter().map(String::as_str).collect();
        let range = WatchRange::detect(&keys).unwrap();
        assert!(matches!(&range.index,DecimalIndex::Permutation(p) if p.len()==keys.len()));
        for (i, key) in keys.iter().enumerate() {
            assert_eq!(range.position(key), Some(i));
        }
        for id in [
            "일-000001",
            "일-00000",
            "일-9223372036854775808",
            "일-+77",
            "일-9x",
            "일-１２",
            "일-077",
            "일-334",
            "일-76",
        ] {
            assert_eq!(range.position(id), keys.iter().position(|x| *x == id));
        }
        for bad in [keys[0], "일--1", "일-9223372036854775808", "일-00000000000002", "일-1x", "일-"] {
            keys[100] = bad;
            assert!(WatchRange::detect(&keys).is_none());
        }
    }
}

#[test]
fn watch_permutations_preserve_input_positions_across_repeats_and_cancellations() {
    use lines::Document;
    let mut ledger = Ledger::default();
    ledger.add(0, "deposit p 100000").unwrap();
    let names: Vec<_> = (0..513).map(|i| format!("{:04}", (i * 121) % 513)).collect();
    let keys: Vec<_> = names.iter().map(String::as_str).collect();
    let mut labels = Vec::new();
    let (mut token, _) = ledger.watch_phase_block("k7", &keys, "a", 3, Some(&mut labels)).unwrap();
    let positions = [0, 1, 63, 64, 127, 128, 255, 256, 511, 512];
    let expected: Vec<_> = (0..3).flat_map(|k| positions.map(|i| i + k * keys.len())).collect();
    for (cmd, phase) in [("offer", "offered"), ("cancel", "cancelled")] {
        for i in positions.into_iter().rev() {
            let reward = if cmd == "offer" { " 10" } else { "" };
            ledger.add(0, &format!("{cmd} k7{} p{reward}", keys[i])).unwrap();
        }
        assert!(ledger.phase_changes("stale", "x").is_none());
        let (new, delta) = ledger.phase_changes(&token, phase).unwrap();
        assert_eq!(delta[phase], expected);
        assert_eq!(ledger.phase_counts(&new, "again").unwrap().1[phase], expected.len());
        token = new;
    }
}

#[test]
fn watch_sparse_third_state_does_not_allocate_a_full_plane() {
    let mut page = WatchPage::Same(None);
    let mut high = Vec::new();
    let mut expected = [None; WATCH_PAGE];
    for (i, p) in
        [(63, Phase::Offered), (127, Phase::Cancelled), (127, Phase::Open), (64, Phase::Cancelled), (63, Phase::Paid)]
    {
        expected[i] = Some((p, false));
        page.push(i, expected[i], &mut high, None);
        assert_eq!(std::array::from_fn(|j| page.get(j, None)), expected);
    }
    assert!(high.is_empty());
}

#[test]
fn watch_literal_names_keep_duplicate_positions_and_skip_archived_groups() {
    use lines::Document;
    for sorted in [true, false] {
        let mut l = Ledger::default();
        l.add(0, "deposit p 500000").unwrap();
        let mut names = Vec::new();
        for n in 0..401 {
            let key = format!("공통-{:x}{}-값", n, if n % 2 == 0 { "가" } else { "각" });
            if n % 7 == 0 {
                l.add(0, &format!("pay p m 10 tx-{key}")).unwrap();
            }
            names.push(key.clone());
            if n % 11 == 0 {
                names.push(key);
            }
        }
        names.sort_unstable_by(|a, b| watch_key(a).cmp(&watch_key(b)));
        if !sorted {
            names.rotate_left(143);
            names.reverse();
        }
        let ids: Vec<_> = names.iter().map(String::as_str).collect();
        let mut labels = Vec::new();
        let (mut token, counts) = l.watch_phase_block("tx-", &ids, "a", 4, Some(&mut labels)).unwrap();
        assert_eq!(counts.values().sum::<usize>(), 4 * ids.len());
        let guard = l.watch.lock().unwrap();
        let watch = guard.as_ref().unwrap();
        let pages = watch.range.as_ref().unwrap();
        let WatchKeys::Literal(keys) = &pages.keys else { panic!() };
        assert_eq!(pages.len, 343);
        assert_eq!(watch.prefix, "tx-공통-");
        assert_eq!(keys.suffix, "-값");
        assert_eq!(keys.through.len(), pages.len);
        assert_eq!(keys.ends.len(), pages.len);
        drop(guard);
        for (cmd, label) in [("offer", "offered"), ("cancel", "cancelled")] {
            let mut changed = Vec::new();
            for n in (0..401).rev().filter(|n| n % 7 != 0 && n % 3 != 1) {
                let id = format!("공통-{:x}{}-값", n, if n % 2 == 0 { "가" } else { "각" });
                let amount = if cmd == "offer" { " 10" } else { "" };
                l.add(0, &format!("{cmd} tx-{id} p{amount}")).unwrap();
                changed.extend(
                    ids.iter().cycle().take(ids.len() * 4).enumerate().filter_map(|(i, &k)| (k == id).then_some(i)),
                );
            }
            changed.sort_unstable();
            assert!(l.phase_changes("bad", "bad").is_none());
            let (next, delta) = l.phase_changes(&token, label).unwrap();
            assert_eq!(delta[label], changed);
            token = next;
            assert_eq!(l.phase_counts(&token, "same").unwrap().1[label], changed.len());
        }
    }
}

#[test]
fn watch_literal_overlap_and_partial_utf8_never_alias() {
    use lines::Document;
    for key in ["aa", "가", "안끝"] {
        let mut l = Ledger::default();
        l.add(0, "deposit p 500000").unwrap();
        let mut names: Vec<_> = (0..256).map(|i| format!("{key}{i:x}{key}")).collect();
        names.push(key.to_owned());
        let ids: Vec<_> = names.iter().map(String::as_str).collect();
        let (token, _) = l.watch_phase_block("", &ids, "a", 1, None).unwrap();
        for name in ["a", "각", "안꼴", "aaba", "가b각", "안끝안끝"] {
            l.add(0, &format!("offer {name} p 10")).unwrap();
        }
        assert!(l.phase_changes(&token, "noise").unwrap().1.is_empty());
        l.add(0, &format!("offer {key} p 10")).unwrap();
        assert_eq!(l.phase_changes(&token, "b").unwrap().1["offered"], [256]);
    }
}

#[test]
fn watch_decimal_middle_matches_exact_trailer_and_width() {
    for shuffled in [false, true] {
        let names: Vec<_> =
            (0..257).map(|i| format!("일-{:02}-끝", 94 + if shuffled { (i * 73) % 257 } else { i })).collect();
        let keys: Vec<_> = names.iter().map(String::as_str).collect();
        let range = WatchRange::detect(&keys).unwrap();
        for (i, id) in keys.iter().enumerate() {
            assert_eq!(range.position(id), Some(i));
        }
        for bad in ["일-094-끝", "일-94", "일-94-끗", "일-94-끝0", "일--94-끝", "일-９４-끝"] {
            assert_eq!(range.position(bad), None);
        }
    }
}

#[test]
fn watch_retry_reuses_only_a_clean_matching_baseline() {
    use lines::Document;
    let mut l = Ledger::default();
    l.add(0, "deposit p 50000").unwrap();
    let names: Vec<_> = (0..259).map(|i| format!("q{i:x}x")).collect();
    let ids: Vec<_> = names.iter().map(String::as_str).collect();
    let (token, counts) = l.watch_phase_block("job-", &ids, "r", 1, None).unwrap();
    let ptr = || l.watch.lock().unwrap().as_ref().unwrap().names.as_ptr();
    let original = ptr();
    let full: Vec<_> = ids.iter().map(|id| format!("job-{id}")).collect();
    let keys: Vec<_> = full.iter().map(String::as_str).collect();
    assert_eq!(l.watch_phase_block("", &keys, "r", 1, None).unwrap(), (token.clone(), counts));
    assert_eq!(ptr(), original);
    l.add(0, "offer job-q0x p 10").unwrap();
    assert_eq!(l.watch_phase_block("job-", &ids, "r", 1, None).unwrap().1["offered"], 1);
    assert!(l.phase_changes(&token, "same").unwrap().1.is_empty());
    l.add(0, "cancel job-q0x p").unwrap();
    let (changed, delta) = l.phase_changes(&token, "c").unwrap();
    assert_eq!(delta["cancelled"], [0]);
    assert_ne!(changed, token);
    let (again, counts) = l.watch_phase_block("", &keys, "r", 1, None).unwrap();
    assert_eq!(again, token);
    assert_eq!(counts["cancelled"], 1);
    let mut labels = Vec::new();
    l.watch_phase_block("job-", &ids, "r", 1, Some(&mut labels)).unwrap();
    assert_eq!(labels[0], Some("cancelled"));
    assert_eq!(labels.len(), ids.len());
    let (t, _) = l.watch_phase_block("", &["a", "b"], "x", 1, None).unwrap();
    let (u, c) = l.watch_phase_block("", &["b"], "x\x01\0\0\0\0\0\0\0a", 1, None).unwrap();
    assert_eq!(t, u);
    assert_eq!(c["missing"], 1);
}

#[test]
fn watch_sparse_edits_overwrite_then_promote_without_dropping_positions() {
    use lines::Document;
    for count in 1..=6 {
        let mut l = Ledger::default();
        l.add(0, "deposit p 50000").unwrap();
        let names: Vec<_> = (0..259).map(|i| format!("q{i:03}-ok")).collect();
        let keys: Vec<_> = names.iter().map(String::as_str).collect();
        let (token, _) = l.watch_phase_block("", &keys, "a", 1, None).unwrap();
        let ids = &[127, 0, 64, 63, 1, 2][..count];
        for &i in ids {
            l.add(0, &format!("offer {} p 10", names[i])).unwrap();
        }
        l.add(0, &format!("cancel {} p", names[127])).unwrap();
        {
            let guard = l.watch.lock().unwrap();
            let w = guard.as_ref().unwrap();
            assert_eq!(w.pending, [0]);
            let page = &w.range.as_ref().unwrap().pages[0];
            assert_eq!(matches!(page, WatchPage::Few { .. }), count <= 4);
        }
        let (_, delta) = l.phase_changes(&token, "b").unwrap();
        assert_eq!(delta["cancelled"], [127]);
        let mut offered = ids[1..].to_vec();
        offered.sort_unstable();
        assert_eq!(delta.get("offered").cloned().unwrap_or_default(), offered);
    }
}

#[test]
fn watch_delta_keeps_one_block_and_one_consistent_set_of_counts() {
    use lines::Document;
    let mut ledger = Ledger::default();
    ledger.add(0, "deposit p 10000").unwrap();
    ledger.add(0, "offer b p 10").unwrap();
    let ids = ["b", "a", "a", "none"].repeat(8192);
    let (token, _) = ledger.watch_phase_block("", &ids, "r", 1, None).unwrap();
    ledger.add(0, "offer a p 10").unwrap();
    ledger.add(0, "cancel b p").unwrap();
    assert!(ledger.phase_delta("stale", "x", true).is_none());
    let mut delta = ledger.phase_delta(&token, "next", true).unwrap();
    assert_eq!((delta.width, delta.copies), (4, 8192));
    assert_eq!(delta.changes["offered"], [1, 2]);
    assert_eq!(delta.changes["cancelled"], [0]);
    assert_eq!(
        delta.counts.as_ref().unwrap(),
        &BTreeMap::from([("missing", 8192), ("offered", 16384), ("cancelled", 8192)])
    );
    assert!(ledger.phase_counts(&token, "stale").is_none());
    assert_eq!(ledger.phase_counts(&delta.watch, "same").unwrap().1, *delta.counts.as_ref().unwrap());
    delta.expand();
    delta.expand();
    assert_eq!((delta.width, delta.copies), (32768, 1));
    assert!(delta.changes["offered"].iter().copied().eq((0..32768).filter(|i| matches!(i % 4, 1 | 2))));
    assert!(delta.changes["cancelled"].iter().copied().eq((0..32768).step_by(4)));
    let empty = ledger.phase_delta(&delta.watch, "same", false).unwrap();
    assert!(empty.changes.is_empty() && empty.counts.is_none());
}

#[test]
fn watch_distinct_changes_keep_first_positions_and_full_counts_across_modes() {
    use lines::Document;
    for width in [4, 127, 128, 129, 1024, 32768] {
        let mut l = Ledger::default();
        l.add(0, "deposit p 50000").unwrap();
        l.add(0, "pay p m 10 old").unwrap();
        let mut ids = vec!["b"; width];
        ids[0] = "old";
        ids[2] = "a";
        ids[width - 1] = "a";
        let copies = 32768 / width;
        let (token, _) = l.watch_phase_block("", &ids, "start", copies, None).unwrap();
        l.add(0, "offer a p 10").unwrap();
        l.add(0, "offer b p 10").unwrap();
        assert!(l.distinct_phase_delta("bad", "bad", true).is_none());
        let mut delta = l.distinct_phase_delta(&token, "added", true).unwrap();
        delta.expand();
        assert_eq!((delta.width, delta.copies), (width * copies, 1));
        assert_eq!(delta.changes["offered"], [1, 2]);
        assert_eq!(delta.counts.unwrap()["offered"], (width - 1) * copies);
        assert!(l.phase_delta(&token, "old", false).is_none());
        let same = l.distinct_phase_delta(&delta.watch, "same", false).unwrap();
        assert!(same.changes.is_empty() && same.counts.is_none());
        l.add(0, "cancel a p").unwrap();
        let (_, all) = l.phase_changes(&same.watch, "cancelled").unwrap();
        assert!(all["cancelled"].iter().copied().eq((0..width * copies).filter(|i| ids[i % width] == "a")));
    }
}

#[test]
fn watch_by_id_resolves_slots_literals_and_decimal_permutations() {
    use lines::Document;
    for mode in 0..6 {
        let mut l = Ledger::default();
        l.add(0, "deposit p 50000").unwrap();
        let names: Vec<_> = (0..if mode == 0 { 7 } else { 257 })
            .map(|i| match mode {
                0 | 1 => format!("중{}끝", i % 5),
                2 => format!("단어{}끝", "x".repeat(i % 15 + 1)),
                3 => format!("k{:03}원", (i * 31) % 257),
                4 => format!("k{:03}원", 1024 - i * 2),
                _ => format!("k{:02}원", 90 + i * 3),
            })
            .collect();
        let keys: Vec<_> = names.iter().map(String::as_str).collect();
        let (token, _) = l.watch_phase_block("job-", &keys, "start", 3, None).unwrap();
        let mut expected = BTreeSet::new();
        for key in keys.iter().step_by(3) {
            let id = format!("job-{key}");
            if expected.insert(id.clone()) {
                l.add(0, &format!("offer {id} p 10")).unwrap();
            }
        }
        assert!(l.phase_id_delta("stale", "x", true).is_none());
        let delta = l.phase_id_delta(&token, "next", true).unwrap();
        assert_eq!(
            delta.counts.unwrap()["offered"],
            3 * keys.iter().filter(|k| expected.contains(&format!("job-{k}"))).count()
        );
        assert_eq!(delta.changes["offered"], expected.into_iter().collect::<Vec<_>>());
        assert!(l.phase_delta(&token, "stale", false).is_none());
        let empty = l.phase_id_delta(&delta.watch, "same", false).unwrap();
        assert!(empty.changes.is_empty() && empty.counts.is_none());
        l.add(0, &format!("cancel job-{} p", keys[0])).unwrap();
        let (_, all) = l.phase_changes(&empty.watch, "end").unwrap();
        assert_eq!(
            all["cancelled"],
            (0..keys.len() * 3).filter(|i| keys[i % keys.len()] == keys[0]).collect::<Vec<_>>()
        );
    }
}

#[test]
fn watch_packed_id_groups_recover_original_names_for_permutations_and_literals() {
    use lines::Document;
    for mode in 0..6 {
        let mut ledger = Ledger::default();
        ledger.add(0, "deposit p 50000").unwrap();
        let names: Vec<_> = (0..257)
            .map(|i| match mode {
                0 => format!("k{:02}", 90 + i * 3),
                1 => format!("k{:03}", (i * 31) % 257),
                2 => format!("k{:03}", 600 - i * 2),
                3 => format!("k{:03}원", i),
                4 => format!("k{:03}", i % 11),
                _ => format!("k{}", 999999950_i64 + i),
            })
            .collect();
        let keys: Vec<_> = names.iter().map(String::as_str).collect();
        let (token, _) = ledger.watch_phase_block("주문-", &keys, "r", 2, None).unwrap();
        let mut expected = BTreeMap::<_, BTreeSet<_>>::new();
        for (i, k) in keys.iter().take(if mode == 4 { 11 } else { 257 }).enumerate().step_by(2) {
            let id = format!("주문-{k}");
            ledger.add(0, &format!("offer {id} p 10")).unwrap();
            let label = if i % 4 == 0 {
                ledger.add(0, &format!("cancel {id} p")).unwrap();
                "cancelled"
            } else {
                "offered"
            };
            expected.entry(label).or_default().insert(id);
        }
        assert!(ledger.packed_phase_ids("bad", "x", true).is_none());
        let result = ledger.packed_phase_ids(&token, "n", true).unwrap();
        assert_eq!(result.counts.unwrap().values().sum::<usize>(), 514);
        assert_eq!(result.changes.len(), expected.len());
        for (label, group) in result.changes {
            let ids: Vec<_> = match group {
                PhaseIds::Numbers { prefix, first, step, ranks } => {
                    assert!(mode < 2);
                    ranks
                        .into_iter()
                        .map(|rank| {
                            format!(
                                "{prefix}{:0width$}",
                                first.parse::<i64>().unwrap() + step * rank as i64,
                                width = first.len()
                            )
                        })
                        .collect()
                }
                PhaseIds::Names { prefix, tails } => tails.into_iter().map(|tail| prefix.clone() + &tail).collect(),
            };
            assert_eq!(ids.len(), expected[label].len());
            assert_eq!(ids.into_iter().collect::<BTreeSet<_>>(), expected[label]);
        }
        assert!(ledger.phase_id_delta(&result.watch, "n", false).unwrap().changes.is_empty());
    }
}

#[test]
fn watch_sparse_numbers_preserve_tokens_positions_and_packed_ranks() {
    use lines::Document;
    for values in [vec![8, 10, 12], vec![8, 11, 200, 999999999], (0..32768).map(|i| i * 2 + i % 2).collect()] {
        let mut ledger = Ledger::default();
        ledger.add(0, "deposit p 5000").unwrap();
        let copies = 32768 / values.len();
        let names: Vec<_> = values.iter().map(|i| format!("집-{i:02}")).collect();
        let keys: Vec<_> = names.iter().map(String::as_str).collect();
        let expected = ledger.watch_phase_block("", &keys, "r", copies, None).unwrap();
        let mut baseline = Vec::new();
        let actual = ledger.watch_sparse_phases("집-", 2, values.clone(), "r", copies, |x| baseline.push(x)).unwrap();
        assert_eq!(actual, expected);
        assert_eq!(baseline, vec![None; keys.len()]);
        for bad in [vec![], vec![1, 1], vec![2, 1], vec![0, 1000000000]] {
            assert!(ledger.watch_sparse_phases("집-", 2, bad, "r", 1, |_| panic!()).is_none());
        }
        ledger.add(0, "offer 집-09 p 10").unwrap();
        ledger.add(0, &format!("offer {} p 10", keys[1])).unwrap();
        ledger.add(0, &format!("offer {} p 10", keys.last().unwrap())).unwrap();
        let delta = ledger.packed_phase_ids(&actual.0, "s", true).unwrap();
        assert_eq!(delta.counts.unwrap()["offered"], 2 * copies);
        let PhaseIds::Numbers { first, step, ranks, .. } = &delta.changes["offered"] else { panic!() };
        assert_eq!(
            ranks.iter().map(|i| first.parse::<i64>().unwrap() + step * (*i as i64)).collect::<Vec<_>>(),
            [values[1] as i64, *values.last().unwrap() as i64]
        );
        ledger.add(0, &format!("cancel {} p", keys[1])).unwrap();
        let (_, changes) = ledger.phase_changes(&delta.watch, "t").unwrap();
        assert_eq!(changes["cancelled"], (0..copies).map(|i| i * keys.len() + 1).collect::<Vec<_>>());
    }
}

#[test]
fn peer_refresh_preserves_pending_phase_and_activity_baselines() {
    use lines::Document;
    for mode in 0..5 {
        let values: Vec<u32> = (0..257).map(|i| i * 3 + i % 2).collect();
        let names: Vec<_> = match mode {
            0 => vec!["a".into(), "b".into(), "a".into()],
            1 => (0..257).map(|i| format!("{}-tail", i % 193)).collect(),
            2 => (0..257).map(|i| format!("{:03}", i * 11 % 257)).collect(),
            3 => values.iter().map(|n| format!("{n:03}")).collect(),
            _ => (0..257).rev().map(|i| format!("{i:03}")).collect(),
        };
        let ids: Vec<_> = names.iter().map(String::as_str).collect();
        let mut previous = Ledger::default();
        let mut peer = Ledger::default();
        let mut replay = Ledger::default();
        let register = |l: &Ledger| {
            let token = if mode == 3 {
                l.watch_sparse_phases("j", 3, values.clone(), "a", 2, |_| {}).unwrap().0
            } else {
                l.watch_phase_block("j", &ids, "a", 2, None).unwrap().0
            };
            (token, l.watch_activity(&["p", "m", "p", "m"], "a").0)
        };
        let (token, activity) = register(&previous);
        assert_eq!(register(&replay), (token.clone(), activity.clone()));
        for ledger in [&mut previous, &mut peer, &mut replay] {
            ledger.add(0, "deposit p 10000").unwrap();
            ledger.add(0, &format!("offer j{} p 20", ids[0])).unwrap();
        }
        for ledger in [&mut peer, &mut replay] {
            ledger.add(0, &format!("cancel j{} p", ids[0])).unwrap();
            ledger.add(0, &format!("pay p m 10 j{}", ids[1])).unwrap();
            ledger.settle();
        }
        assert!(peer.resume_from(&mut previous));
        let changes = |l: &Ledger| {
            let mut d = l.phase_delta(&token, "b", true).unwrap();
            d.expand();
            assert!(!d.changes.is_empty());
            (d.changes, d.counts, d.watch, l.activity_changes(&activity, "b").unwrap())
        };
        assert_eq!(changes(&peer), changes(&replay));
    }
}

#[test]
fn peer_refresh_declines_an_open_offer_stream_without_consuming_watches() {
    use lines::Document;
    let mut reader = Ledger::default();
    let token = reader.watch_prefixed_phases("", &["job"], "old").0;
    reader.offer_changes(None, "old").unwrap();
    assert!(!Ledger::default().resume_from(&mut reader));
    reader.add(0, "deposit p 100").unwrap();
    reader.add(0, "offer job p 10").unwrap();
    assert_eq!(reader.phase_counts(&token, "new").unwrap().1["offered"], 1);
    assert!(reader.offer_changes(Some("old"), "new").unwrap().0.contains("job"));
}

#[test]
fn proof_edits_preserve_public_and_restricted_targets_before_payment() {
    use lines::Document;
    let mut l = Ledger::default();
    let proof = format!("sha256-{}", check::hash(b"x"));
    l.add(0, "deposit p 100").unwrap();
    l.add(0, &format!("offer j0 p 10 {proof}")).unwrap();
    l.add(0, &format!("offer j1 p 10 m {proof}")).unwrap();
    let mut marker = l.track_claims("j", 1, (0..3).step_by(1)).unwrap();
    assert!(l.add(0, "prove j1 other 78").is_err());
    assert!(l.edits(&mut marker).unwrap().is_empty());
    l.add(10, "prove j0 m 78").unwrap();
    l.add(20, "reuse j1 m j0").unwrap();
    l.add(30, &format!("offer j2 p 10 m {proof}")).unwrap();
    l.add(40, "reuse j2 m j0").unwrap();
    let before = l.edits(&mut marker).unwrap();
    assert_eq!(before["j0"], Some((Phase::Offered, "".into())));
    assert_eq!(before["j1"], Some((Phase::Offered, "m".into())));
    assert_eq!(before["j2"], None);
}

#[test]
fn dense_claim_edits_stream_beyond_the_map_limit_without_retaining_more_runs() {
    use lines::Document;
    let mut l = Ledger::default();
    l.add(0, "deposit p 100000").unwrap();
    let first = u32::MAX - 4096;
    let range = (first..u32::MAX).step_by(2);
    let mut marker = l.track_claims("가", 11, range.clone()).unwrap();
    for n in range.clone().rev() {
        l.add(0, &format!("offer 가{n:011} p 10")).unwrap();
    }
    assert_eq!(l.tracked.lock().unwrap().as_ref().unwrap().runs.len(), 1);
    let mut expected = range;
    l.visit_claim_changes(&mut marker, |n, id, prior| {
        assert_eq!(expected.next(), Some(n));
        assert_eq!(id, format!("가{n:011}"));
        assert_eq!(prior, None);
        Some(())
    })
    .unwrap();
    assert_eq!(expected.next(), None);
    assert!(l.edits(&mut marker).unwrap().is_empty());
}

#[test]
fn tracked_runs_bridge_reverse_edits_and_preserve_makers() {
    use lines::Document;
    let mut l = Ledger::default();
    l.add(0, "deposit p 100000").unwrap();
    l.add(0, "deposit a 1000").unwrap();
    l.add(0, "deposit b 1000").unwrap();
    for (n, by) in [(997, "a"), (999, "b"), (1001, "b")] {
        l.add(0, &format!("offer 가{n} p 10 {by}")).unwrap();
    }
    let mut marker = l.track_claims("가", 3, (1..40001).step_by(2)).unwrap();
    for n in [997, 1001, 999] {
        l.add(0, &format!("claim 가{n} {}", if n == 997 { "a" } else { "b" })).unwrap();
    }
    for n in [5, 1, 3].into_iter().chain((3..100).rev().map(|i| 2 * i + 1)) {
        l.add(0, &format!("offer 가{n:03} p 10")).unwrap();
    }
    assert_eq!(l.tracked.lock().unwrap().as_ref().unwrap().runs.len(), 3);
    let edits = l.edits(&mut marker).unwrap();
    assert_eq!(edits.len(), 103);
    for i in 0..100 {
        assert_eq!(edits[format!("가{:03}", 2 * i + 1).as_str()], None);
    }
    for (id, by) in [("가997", "a"), ("가999", "b"), ("가1001", "b")] {
        assert_eq!(edits[id], Some((Phase::Offered, by.into())));
    }
    for i in 0..65 {
        l.add(0, &format!("offer 가{} p 10", 2001 + 4 * i)).unwrap();
    }
    assert_eq!(l.edits(&mut marker).unwrap().len(), 65);
}

#[test]
fn tracked_edits_keep_the_first_state_and_expire_on_replacement() {
    use lines::Document;
    let mut l = Ledger::default();
    for line in ["deposit p 10000", "deposit m 1000", "offer 가001 p 20 m"] {
        l.add(0, line).unwrap();
    }
    let mut marker = l.track_claims("가", 3, (1..300).step_by(2)).unwrap();
    for line in [
        "claim 가001 m",
        "accept 가001 p",
        "offer 가003 p 10",
        "claim 가003 m",
        "offer 가1 p 10",
        "offer 가0001 p 10",
        "offer 가002 p 10",
        "offer 가301 p 10",
    ] {
        l.add(0, line).unwrap();
    }
    let edits = l.edits(&mut marker).unwrap();
    assert_eq!(edits.len(), 2);
    assert_eq!(edits["가001"], Some((Phase::Offered, "m".into())));
    assert_eq!(edits["가003"], None);
    assert!(l.edits(&mut marker).unwrap().is_empty());
    let mut next = l.track_claims("x", 3, (0..256).step_by(1)).unwrap();
    assert!(l.edits(&mut marker).is_none());
    assert!(Ledger::default().edits(&mut next).is_none());
    for i in 0..64 {
        l.add(0, &format!("offer x{i:03} p 10")).unwrap();
    }
    assert_eq!(l.edits(&mut next).unwrap().len(), 64);
    for i in 64..129 {
        l.add(0, &format!("offer x{i:03} p 10")).unwrap();
    }
    assert_eq!(l.edits(&mut next).unwrap().len(), 65);
}

#[test]
fn watches_in_other_sessions_accumulate_edits_and_drain_independently() {
    use lines::Document;
    let mut l = Ledger::default();
    l.add(0, "deposit p 50000").unwrap();
    l.add(0, "deposit m 100").unwrap();
    let mut tokens = Vec::new();
    for i in [0, 1, 255] {
        l.select_watches(i, true);
        let (phase, _) = l.watch_prefixed_phases("", &["x", "y"], "start");
        let (activity, _) = l.watch_activity(&["p", "m"], "start");
        l.offer_changes(None, "start").unwrap();
        tokens.push((i, phase, activity));
    }
    assert!(!Ledger::default().resume_from(&mut l));
    for event in ["offer x p 20", "claim x m", "accept x p", "offer y p 20"] {
        l.add(0, event).unwrap();
    }
    l.select_watches(1, true);
    for (i, phase, activity) in tokens {
        l.select_watches(i, false);
        let phases = l.phase_changes(&phase, "after");
        let rows = l.activity_changes(&activity, "after");
        let offers = l.offer_changes(Some("start"), "after");
        if i == 1 {
            assert!(phases.is_none() && rows.is_none() && offers.is_none());
        } else {
            let (token, changes) = phases.unwrap();
            assert_eq!(changes["paid"], [0]);
            assert_eq!(changes["offered"], [1]);
            assert!(l.phase_changes(&token, "later").unwrap().1.is_empty());
            assert_eq!(rows.unwrap().1.len(), 2);
            let (added, removed) = offers.unwrap();
            assert!(added.contains("y") && added.len() == 1 && removed.is_empty());
        }
    }
}

#[test]
fn an_idle_offer_watch_expires_without_discarding_a_recent_poll() {
    use lines::Document;
    let mut l = Ledger::default();
    l.add(0, "deposit p 50000").unwrap();
    l.offer_changes(None, "start").unwrap();
    l.select_watches(9, true);
    l.offer_changes(None, "start").unwrap();
    for i in 0..1024 {
        l.add(0, &format!("offer x{i} p 10")).unwrap();
    }
    assert_eq!(l.offer_changes(Some("start"), "middle").unwrap().0.len(), 1024);
    l.add(0, "offer y p 10").unwrap();
    l.select_watches(0, false);
    assert_eq!(l.offer_alerts()[0], None);
    assert_eq!(l.offer_alerts()[9], Some((true, false)));
    assert!(l.offer_changes(Some("start"), "end").is_none());
    l.select_watches(9, false);
    assert!(l.offer_changes(Some("middle"), "end").unwrap().0.contains("y"));
}

#[test]
fn parked_cursors_start_at_the_tail_and_release_the_last_unread_edit() {
    let mut l = Ledger::default();
    let (a, _) = l.watch_prefixed_phases("", &["x", "y"], "start");
    l.select_watches(1, false);
    let (b, _) = l.watch_prefixed_phases("", &["x", "y"], "start");
    l.select_watches(2, false);
    l.record_phase("x", Phase::Offered, false);
    assert_eq!(l.sessions.get_mut().unwrap().edits.len(), 1);
    l.select_watches(0, false);
    let (a, edits) = l.phase_changes(&a, "first").unwrap();
    assert_eq!(edits["offered"], [0]);
    l.select_watches(2, false);
    l.record_phase("y", Phase::Offered, false);
    l.select_watches(1, false);
    assert_eq!(l.phase_changes(&b, "second").unwrap().1["offered"], [0, 1]);
    assert_eq!(l.sessions.get_mut().unwrap().unread, 1);
    l.select_watches(0, false);
    assert_eq!(l.phase_changes(&a, "second").unwrap().1["offered"], [1]);
    assert!(l.sessions.get_mut().unwrap().edits.is_empty());
    l.record_phase("x", Phase::Paid, false);
    l.select_watches(1, true);
    assert!(l.sessions.get_mut().unwrap().edits.is_empty());
}

#[test]
fn parked_edits_survive_both_journal_limits_and_continue_after_recycling() {
    for (count, width) in [(8192, 1), (256, 1024)] {
        let mut l = Ledger::default();
        let (token, _) = l.watch_prefixed_phases("", &["x", "y", "z"], "start");
        l.select_watches(255, false);
        let id = "x".repeat(width);
        l.record_phase("y", Phase::Paid, false);
        for _ in 1..count {
            l.record_phase(&id, Phase::Offered, false);
        }
        assert_eq!(l.sessions.get_mut().unwrap().edits.len(), if width == 1 { 0 } else { count });
        if width > 1 {
            l.record_phase(&id, Phase::Offered, false);
        }
        assert!(l.sessions.get_mut().unwrap().edits.is_empty());
        l.record_phase("z", Phase::Paid, false);
        l.select_watches(0, false);
        let (next, edits) = l.phase_changes(&token, "after").unwrap();
        assert_eq!(edits["paid"], [1, 2]);
        assert!(l.phase_changes(&next, "again").unwrap().1.is_empty());
    }
}

#[test]
fn consecutive_phase_runs_keep_late_registrations_and_overwrites_independent() {
    let mut l = Ledger::default();
    let start = |l: &Ledger| l.watch_numbered_phases("가", 4, (0..385).step_by(1), "init", 2, |_| {}).unwrap().0;
    let first = start(&l);
    l.select_watches(1, false);
    for i in 0..128 {
        l.record_phase(&format!("가{i:04}"), Phase::Offered, false);
    }
    let second = start(&l);
    l.select_watches(2, false);
    for i in 128..385 {
        l.record_phase(&format!("가{i:04}"), Phase::Offered, false);
    }
    assert_eq!(l.sessions.get_mut().unwrap().edits.len(), 2);
    l.record_phase("가0200", Phase::Paid, false);
    l.select_watches(0, false);
    let delta = l.distinct_phase_delta(&first, "now", true).unwrap();
    assert_eq!(delta.changes["paid"], [200]);
    assert_eq!(delta.changes["offered"], (0..385).filter(|&n| n != 200).collect::<Vec<_>>());
    assert_eq!(delta.counts.unwrap()["offered"], 768);
    assert!(l.phase_changes(&delta.watch, "later").unwrap().1.is_empty());
    l.select_watches(1, false);
    let delta = l.phase_id_delta(&second, "now", true).unwrap();
    assert_eq!(delta.changes["paid"], ["가0200"]);
    assert_eq!(
        delta.changes["offered"],
        (128..385).filter(|&n| n != 200).map(|i| format!("가{i:04}")).collect::<Vec<_>>()
    );
    assert_eq!(delta.counts.unwrap()["missing"], 256);
}

#[test]
fn compressed_phase_runs_match_direct_delivery_across_id_formats() {
    let mut l = Ledger::default();
    let names = (0..385).map(|i| format!("업무{:03}", (i * 83) % 385)).collect::<Vec<_>>();
    let permuted = names.iter().map(String::as_str).collect::<Vec<_>>();
    let literals =
        ["업무000", "업무001", "업무001", "업무01", "업무99", "업무099", "업무100", "업무999", "업무1000", "다른001"];
    for ids in [&permuted[..], &literals[..]] {
        l.select_watches(0, true);
        let (token, _) = l.watch_prefixed_phases("", ids, "init");
        l.select_watches(1, true);
        l.watch_prefixed_phases("", ids, "init");
        for n in 0..=1000 {
            l.record_phase(&format!("업무{n:03}"), Phase::Offered, false);
        }
        for n in 80..=100 {
            l.record_phase(&format!("업무{n:02}"), Phase::Paid, false);
        }
        for n in 0..3 {
            l.record_phase(&format!("다른{n:03}"), Phase::Open, false);
        }
        let direct = l.phase_delta(&token, "end", true).unwrap();
        l.select_watches(0, false);
        let deferred = l.phase_delta(&token, "end", true).unwrap();
        assert_eq!(direct.changes, deferred.changes);
        assert_eq!(direct.counts, deferred.counts);
        assert_eq!(direct.watch, deferred.watch);
    }
}

#[test]
fn compressed_phase_history_still_bounds_replay_work() {
    let mut l = Ledger::default();
    let (token, _) = l.watch_prefixed_phases("", &["j00000", "j32767", "j32768"], "start");
    l.select_watches(1, false);
    for i in 0..32768 {
        l.record_phase(&format!("j{i:05}"), Phase::Offered, false);
    }
    assert!(l.sessions.get_mut().unwrap().edits.is_empty());
    l.record_phase("j32768", Phase::Paid, false);
    l.select_watches(0, false);
    let (_, edits) = l.phase_changes(&token, "after").unwrap();
    assert_eq!(edits["offered"], [0, 1]);
    assert_eq!(edits["paid"], [2]);
}

#[test]
fn compressed_phase_runs_clip_strides_and_preserve_packed_positions() {
    for (prefix, digits, start, step) in [("k", 4, 3, 2), ("k", 4, 45, 7), ("k0", 3, 1, 3), ("k", 3, 999, 2)] {
        let mut l = Ledger::default();
        let watch = |l: &Ledger| {
            l.watch_numbered_phases(
                prefix,
                digits,
                (start..start + 257 * step).step_by(step as usize),
                "start",
                2,
                |_| {},
            )
            .unwrap()
            .0
        };
        let token = watch(&l);
        l.select_watches(1, false);
        watch(&l);
        for (lo, hi, phase) in [(7, 715, Phase::Offered), (123, 548, Phase::Open), (1000, 1240, Phase::Paid)] {
            for n in lo..hi {
                l.record_phase(&format!("k{n:04}"), phase, false);
            }
        }
        let direct = l.phase_delta(&token, "end", true).unwrap();
        l.select_watches(0, false);
        let deferred = l.packed_phase_ids(&token, "end", true).unwrap();
        assert_eq!(direct.counts, deferred.counts);
        assert_eq!(direct.changes.len(), deferred.changes.len());
        for (label, group) in deferred.changes {
            let PhaseIds::Numbers { ranks, .. } = group else { panic!() };
            assert_eq!(direct.changes[label], ranks);
        }
    }
}

#[test]
fn phase_alerts_are_repeatable_and_inspect_only_net_changes() {
    let mut l = Ledger::default();
    assert_eq!(l.phase_alerts(), [None; 256]);
    let (a, _) = l.watch_prefixed_phases("", &["j001", "j002", "j001"], "a");
    l.select_watches(255, false);
    let (b, _) = l.watch_numbered_phases("j", 3, (0..512).step_by(1), "a", 1, |_| {}).unwrap();
    l.select_watches(7, false);
    let (c, _) = l.watch_prefixed_phases("", &["other"], "a");
    for i in 0..256 {
        l.record_phase(&format!("j{i:03}"), Phase::Offered, false);
    }
    let mut expected = [None; 256];
    expected[0] = Some(true);
    expected[255] = Some(true);
    expected[7] = Some(false);
    assert_eq!(l.phase_alerts(), expected);
    assert_eq!(l.phase_alerts(), expected);
    l.select_watches(0, false);
    let (a, edits) = l.phase_changes(&a, "b").unwrap();
    assert_eq!(edits["offered"], [0, 1, 2]);
    expected[0] = Some(false);
    assert_eq!(l.phase_alerts(), expected);
    l.select_watches(255, false);
    let (b, edits) = l.phase_changes(&b, "b").unwrap();
    assert_eq!(edits["offered"].len(), 256);
    expected[255] = Some(false);
    for i in 0..8 {
        let id = format!("j{i:03}");
        l.record_phase(&id, Phase::Open, false);
        assert_eq!(l.phase_alerts()[255], Some(true));
        l.record_phase(&id, Phase::Offered, false);
        assert_eq!(l.phase_alerts(), expected);
    }
    assert_eq!(l.phase_changes(&b, "c").unwrap().0, b);
    l.select_watches(0, false);
    assert_eq!(l.phase_changes(&a, "c").unwrap().0, a);
    l.select_watches(7, false);
    assert_eq!(l.phase_changes(&c, "c").unwrap().0, c);
    l.select_watches(255, true);
    assert_eq!(l.phase_alerts()[255], None);
}

#[test]
fn market_alerts_compare_net_activity_and_membership_without_moving_cursors() {
    use lines::Document;
    let mut l = Ledger::default();
    for line in ["deposit p 50000", "deposit m 100", "offer old p 10"] {
        l.add(0, line).unwrap();
    }
    let mut tokens = Vec::new();
    for i in [0, 255] {
        l.select_watches(i, true);
        tokens.push(l.watch_activity(&["p", "p", "m"], "start").0);
        l.offer_changes(None, "start").unwrap();
    }
    l.mark_activity("p");
    assert_eq!(l.activity_alerts()[0], Some(false));
    assert_eq!(l.activity_alerts()[255], Some(false));
    for line in ["offer short p 10", "claim short m", "accept short p"] {
        l.add(0, line).unwrap();
    }
    assert_eq!(l.offer_alerts()[0], Some((false, false)));
    assert_eq!(l.activity_alerts()[0], Some(true));
    l.add(0, "claim old m").unwrap();
    assert_eq!(l.offer_alerts()[255], Some((false, true)));
    l.add(0, "offer fresh p 10").unwrap();
    for _ in 0..2 {
        for i in [0, 255] {
            assert_eq!(l.offer_alerts()[i], Some((true, true)));
            assert_eq!(l.activity_alerts()[i], Some(true));
        }
    }
    assert!(l.offer_changes(Some("stale"), "now").is_none());
    assert!(l.activity_changes("stale", "now").is_none());
    for (slot, token) in [0, 255].into_iter().zip(tokens) {
        l.select_watches(slot, false);
        let (added, removed) = l.offer_changes(Some("start"), "now").unwrap();
        assert!(added.len() == 1 && added.contains("fresh"));
        assert!(removed.len() == 1 && removed.contains("old"));
        assert_eq!(l.activity_changes(&token, "now").unwrap().1.len(), 3);
        assert_eq!(l.activity_alerts()[slot as usize], Some(false));
        assert_eq!(l.offer_alerts()[slot as usize], Some((false, false)));
    }
    l.select_watches(0, true);
    assert_eq!(l.offer_alerts()[0], None);
    assert_eq!(l.activity_alerts()[0], None);
}

#[test]
fn paid_sources_keep_hits_and_misses_local_to_one_maker_and_snapshot() {
    use lines::Document;
    let mut ledger = Ledger::default();
    let proofs: Vec<_> = (0..7u8).map(|i| format!("sha256-{}", check::hash(&[i]))).collect();
    ledger.add(0, "deposit payer 1000").unwrap();
    for (i, proof) in proofs.iter().take(6).enumerate() {
        ledger.add(0, &format!("offer src{i} payer 10 {proof}")).unwrap();
        ledger.add(i as u64 + 1, &format!("prove src{i} m {i:02x}")).unwrap();
    }
    {
        let mut mine = ledger.paid_sources("m");
        let mut other = ledger.paid_sources("n");
        for i in [0, 1, 0, 2, 6, 1, 3, 4, 5, 0, 6, 0] {
            assert_eq!(mine.lookup(&proofs[i]), ledger.paid_source("m", &proofs[i]).as_ref());
            assert!(other.lookup(&proofs[i]).is_none());
        }
        assert_eq!(mine.lookup(&proofs[0]).unwrap(), "src0");
        assert!(mine.lookup(&proofs[6]).is_none());
    }
    for i in [0, 6] {
        ledger.add(0, &format!("offer new{i} payer 10 {}", proofs[i])).unwrap();
        ledger.add(10 + i as u64, &format!("prove new{i} m {i:02x}")).unwrap();
    }
    let mut fresh = ledger.paid_sources("m");
    assert_eq!(fresh.lookup(&proofs[0]).unwrap(), "new0");
    assert_eq!(fresh.lookup(&proofs[6]).unwrap(), "new6");
}

#[test]
fn scattered_claim_edits_keep_first_state_and_release_storage_after_streaming() {
    let mut ledger = Ledger::default();
    let start = u32::MAX - 65536;
    let mut marker = ledger.track_claims("주문", 11, (start..u32::MAX).step_by(2)).unwrap();
    let name = |i: u32| -> Name { format!("주문{:011}", start + 2 * i).as_str().into() };
    for i in [0, 1, 2].into_iter().chain((4..32768).step_by(2).rev()) {
        let target = (i > 2).then(|| if i % 4 == 0 { "a".into() } else { "b".into() });
        ledger.track_edits(std::iter::once((&name(i), target)));
        ledger.track_edits(std::iter::once((&name(i), Some("other".into()))));
    }
    ledger.track_edits(std::iter::once((&name(32767), Some("last".into()))));
    {
        let guard = ledger.tracked.lock().unwrap();
        let tracked = guard.as_ref().unwrap();
        assert!(tracked.runs.is_empty());
        let edits = tracked.scattered.as_ref().unwrap();
        assert!(matches!(&edits.codes, ClaimCodes::Mixed(bytes) if bytes.len() == 32768));
        assert_eq!(edits.priors.len(), 4);
    }
    let mut expected = [0, 1, 2].into_iter().chain((4..32768).step_by(2)).chain([32767]);
    ledger
        .visit_claim_changes(&mut marker, |number, id, prior| {
            assert!(ledger.tracked.try_lock().is_ok());
            let i = expected.next().unwrap();
            assert_eq!(number, start + 2 * i);
            assert_eq!(id, name(i).as_str());
            let maker = if i == 32767 {
                "last"
            } else if i % 4 == 0 {
                "a"
            } else {
                "b"
            };
            assert_eq!(prior, (i > 2).then_some((Phase::Offered, maker)));
            Some(())
        })
        .unwrap();
    assert!(expected.next().is_none());
    assert!(ledger.tracked.lock().unwrap().as_ref().unwrap().scattered.is_none());
    ledger.track_edits(std::iter::once((&name(0), Some("fresh".into()))));
    assert_eq!(ledger.edits(&mut marker).unwrap()[&name(0)], Some((Phase::Offered, "fresh".into())));
}

#[test]
fn scattered_claim_edits_bound_positions_and_original_states_before_visiting() {
    for (count, makers) in [(32768, 64), (32768, 65), (32769, 1)] {
        let mut ledger = Ledger::default();
        let mut marker = ledger.track_claims("x", 1, (0..count).step_by(1)).unwrap();
        for i in 0..65 {
            let id: Name = format!("x{}", i * 2).as_str().into();
            let maker: Name = format!("m{}", i % makers).as_str().into();
            ledger.track_edits(std::iter::once((&id, Some(maker))));
        }
        let mut visited = 0;
        let result = ledger.visit_claim_changes(&mut marker, |number, _, prior| {
            assert_eq!(number, visited * 2);
            assert_eq!(prior.unwrap().1, format!("m{}", visited % makers));
            visited += 1;
            Some(())
        });
        let active = count == 32768 && makers == 64;
        assert_eq!(result.is_some(), active);
        assert_eq!(visited, if active { 65 } else { 0 });
    }
}

#[test]
fn scattered_claim_bitmap_grows_then_promotes_without_losing_first_edits() {
    for promote in [false, true] {
        let mut ledger = Ledger::default();
        let mut marker = ledger.track_claims("x", 1, (0..32768).step_by(1)).unwrap();
        let mut expected = BTreeMap::new();
        for i in (0..=128).step_by(2).chain([63, 127, 255, 256, 16385, 32766, 0, 63]) {
            let id: Name = format!("x{i}").as_str().into();
            ledger.track_edits(std::iter::once((&id, None)));
            expected.insert(i, None);
            if i == 128 || i == 32766 {
                let guard = ledger.tracked.lock().unwrap();
                let edits = guard.as_ref().unwrap().scattered.as_ref().unwrap();
                let ClaimCodes::Single(words) = &edits.codes else { panic!() };
                let bytes = words.capacity() * size_of::<u64>();
                eprintln!("last={i} bitmap_bytes={bytes}");
                assert!(bytes <= if i == 128 { 32 } else { 4096 });
            }
        }
        if promote {
            for i in [63, 32765, 256, 129, 32766] {
                let id: Name = format!("x{i}").as_str().into();
                ledger.track_edits(std::iter::once((&id, Some("m".into()))));
                expected.entry(i).or_insert(Some((Phase::Offered, "m")));
            }
        }
        let mut expected = expected.into_iter();
        ledger
            .visit_claim_changes(&mut marker, |number, _, prior| {
                assert_eq!(expected.next(), Some((number, prior)));
                Some(())
            })
            .unwrap();
        assert_eq!(expected.next(), None);
    }
}

#[test]
fn releasing_a_claim_range_cannot_cancel_its_replacement() {
    let mut ledger = Ledger::default();
    let start = |l: &Ledger| l.track_claims("x", 1, (0..32768).step_by(1)).unwrap();
    let old = start(&ledger);
    let mut active = start(&ledger);
    ledger.track_edits(std::iter::once((&"x1".into(), None)));
    ledger.release_claims(old);
    assert_eq!(ledger.edits(&mut active).unwrap().len(), 1);
    for i in 0..65 {
        let id: Name = format!("x{}", i * 2).as_str().into();
        ledger.track_edits(std::iter::once((&id, None)));
    }
    assert!(ledger.tracked.lock().unwrap().as_ref().unwrap().scattered.is_some());
    ledger.release_claims(active);
    ledger.track_edits(std::iter::once((&"x2".into(), None)));
    assert!(ledger.tracked.lock().unwrap().is_none());
}

#[test]
fn watch_block_retains_only_input_labels_even_for_periodic_ids() {
    use lines::Document;
    let mut ledger = Ledger::default();
    ledger.add(0, "deposit p 100").unwrap();
    ledger.add(0, "offer 가-a p 10").unwrap();
    let mut labels = Vec::new();
    for width in [1, 2, 170, 171, 205] {
        let ids = ["a", "b"].repeat(width);
        for copies in [1, 7, 8, 13, 32768 / ids.len()] {
            let full = ids.repeat(copies);
            let (expected, expanded) = ledger.watch_prefixed_phases("가-", &full, "revision");
            let (token, counts) = ledger.watch_phase_block("가-", &ids, "revision", copies, Some(&mut labels)).unwrap();
            assert_eq!(token, expected);
            assert_eq!(labels.len(), ids.len());
            assert_eq!(labels.repeat(copies), expanded);
            assert_eq!(counts["offered"], width * copies);
            assert_eq!(counts["missing"], width * copies);
        }
    }
}

#[test]
fn phase_markers_respect_width_stride_and_history_loss() {
    use lines::Document;
    let mut l = Ledger::default();
    l.add(0, "deposit p 1000").unwrap();
    assert!(l.sessions.lock().unwrap().history.is_none());
    let marker = l.phase_marker();
    let clean = |l: &Ledger, m: &PhaseMarker| l.phase_range_unchanged(m, "한", 3, (998..1005).step_by(2));
    for id in ["한999", "한0998", "한1006", "other998", "한1000.suffix", "한01000"] {
        l.add(0, &format!("offer {id} p 10")).unwrap();
        assert!(clean(&l, &marker));
    }
    assert!(!clean(&Ledger::default(), &marker));
    assert!(Ledger::default().phase_ids_since(&marker).is_none());
    l.add(0, "offer 한1004 p 10").unwrap();
    assert!(!clean(&l, &marker));
    assert!(!clean(&l, &marker));
    let next = l.phase_marker();
    assert!(clean(&l, &next));
    l.add(0, "cancel 한1004 p").unwrap();
    assert!(!clean(&l, &next));
    assert_eq!(l.phase_ids_since(&next).unwrap(), ["한1004"]);
    assert_eq!(l.phase_ids_since(&marker).unwrap()[6..], ["한1004", "한1004"]);
    let old = l.phase_marker();
    for _ in 0..256 {
        l.record_phase("other", Phase::Paid, false);
    }
    assert!(clean(&l, &old));
    let recent = l.phase_marker();
    l.record_phase("other", Phase::Paid, false);
    assert!(!clean(&l, &old));
    assert!(l.phase_ids_since(&old).is_none());
    assert!(clean(&l, &recent));
    for _ in 0..66 {
        l.record_phase(&"x".repeat(500), Phase::Paid, false);
    }
    assert!(!clean(&l, &recent));
    assert!(l.phase_ids_since(&recent).is_none());
    drop((old, recent, next, marker));
    l.record_phase("other", Phase::Paid, false);
    assert!(l.sessions.lock().unwrap().history.is_none());
}

#[test]
fn phase_positions_are_unique_sorted_and_bounded_by_history() {
    let mut ledger = Ledger::default();
    let marker = ledger.phase_marker();
    let changes = |l: &Ledger| l.phase_range_changes(&marker, "한", 3, (998..1005).step_by(2));
    assert_eq!(changes(&ledger), Some(vec![]));
    assert_eq!(changes(&Ledger::default()), None);
    for id in ["한1000", "한1004", "한998", "한1004", "한999", "한01000", "한1006", "한996", "a1002"] {
        ledger.record_phase(id, Phase::Paid, false);
    }
    for _ in 9..256 {
        ledger.record_phase("한1000", Phase::Paid, false);
    }
    assert_eq!(changes(&ledger), Some(vec![0, 1, 3]));
    ledger.record_phase("x", Phase::Paid, false);
    assert_eq!(changes(&ledger), None);
}
