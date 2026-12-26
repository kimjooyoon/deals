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

#[cfg(test)]
#[path = "ledger_archive_tests.rs"]
mod archive_tests;

#[cfg(test)]
#[path = "ledger_demand_tests.rs"]
mod demand_tests;

#[cfg(test)]
#[path = "ledger_dictionary_tests.rs"]
mod dictionary_tests;

#[cfg(test)]
#[path = "ledger_history_tests.rs"]
mod history_tests;

#[cfg(test)]
#[path = "ledger_index_tests.rs"]
mod index_tests;

#[cfg(test)]
#[path = "ledger_packing_tests.rs"]
mod packing_tests;

#[cfg(test)]
#[path = "ledger_reuse_tests.rs"]
mod reuse_tests;

#[cfg(test)]
#[path = "ledger_session_tests.rs"]
mod session_tests;

#[cfg(test)]
#[path = "ledger_tracking_tests.rs"]
mod tracking_tests;

#[cfg(test)]
#[path = "ledger_watch_delta_tests.rs"]
mod watch_delta_tests;

#[cfg(test)]
#[path = "ledger_watch_order_tests.rs"]
mod watch_order_tests;

#[cfg(test)]
#[path = "ledger_watch_page_tests.rs"]
mod watch_page_tests;
