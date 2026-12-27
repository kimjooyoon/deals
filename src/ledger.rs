#[path = "ledger_activity.rs"]
mod activity;
#[path = "ledger_claims.rs"]
mod claims;
#[path = "ledger_deltas.rs"]
mod deltas;
#[path = "ledger_demand.rs"]
mod demand;
#[path = "ledger_dictionary.rs"]
mod dictionary;
#[path = "ledger_document.rs"]
mod document;
#[path = "ledger_drafts.rs"]
mod drafts;
#[path = "ledger_evidence.rs"]
mod evidence;
pub use evidence::{InputChecks, InputState};
#[cfg(test)]
#[path = "ledger_fixtures.rs"]
mod fixtures;
#[path = "ledger_lookup.rs"]
mod lookup;
#[path = "ledger_offer_watch.rs"]
mod offer_watch;
#[path = "ledger_offers.rs"]
mod offers;
#[path = "ledger_open.rs"]
mod open;
#[path = "ledger_ranking.rs"]
mod ranking;
#[path = "ledger_receipts.rs"]
mod receipts;
#[path = "ledger_registration.rs"]
mod registration;
#[path = "ledger_sessions.rs"]
mod sessions;
#[path = "ledger_settlement.rs"]
mod settlement;
#[path = "ledger_statements.rs"]
mod statements;
#[path = "ledger_tracking.rs"]
mod tracking;
#[path = "ledger_watch_edits.rs"]
mod watch_edits;
#[path = "ledger_watch_keys.rs"]
mod watch_keys;
#[path = "ledger_watch_pages.rs"]
mod watch_pages;

use crate::check;
use crate::fund::{Fund, Funded};
use crate::pool::{DemandGroup, Pool, Shared};
use crate::rule::{Rules, Work};
use crate::rules::{BOND_MULTIPLE, FEE_PERCENT, JUDGE_WINDOW, WINDOW};
use activity::{ActivityWatch, Purchases};
pub(crate) use claims::amount;
pub use claims::{bond, fee, is_proof, least};
use demand::DemandRun;
use dictionary::ListIds;
#[cfg(test)]
use fixtures::archive_fault;
use lines::events::{self, By, Event};
use lines::{Log, Map, Name, Part, Prior, Signer, Text, Whole, name};
use lookup::Origin;
use offer_watch::{OfferWatch, Skipped};
use offers::{first, merge, price_key};
use open::{OpenClaims, OpenRow};
use receipts::{Archived, Ending, Payment, Receipt};
use serde::{Deserialize, Serialize};
use sessions::{WatchEdit, WatchSessions, Watches};
pub use statements::EVENTS;
use statements::{add, refute};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::hash::{BuildHasher, RandomState};
use tracking::TrackedClaims;
use watch_edits::{PhaseWatch, WatchOrder, WatchSlot, WatchState};
use watch_keys::{
    DecimalIndex, WatchKeys, WatchNames, WatchRange, numbered_tail, watch_index, watch_order, watch_period,
};
use watch_pages::{WATCH_PAGE, WatchPage, WatchPages, WatchedPhase};

pub struct ExactMatch {
    pub source: Name,
    pub id: Name,
    pub earned: u64,
    pub amount: u64,
    pub scanned: usize,
}

type RankedMatch = (std::cmp::Reverse<u64>, (usize, Name, Name, u64));

pub struct ExactMatches(std::vec::IntoIter<RankedMatch>);

#[derive(Debug, Default, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct Purse {
    pub free: u64,
    pub earned: u64,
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

pub type Activity = (u64, u64, Option<u64>, u64, u64);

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

pub struct ClaimMarker(std::sync::Arc<()>);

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

pub struct DemandChange {
    pub proof: Name,
    pub payer: Name,
    pub reward: Purse,
    pub assigned: bool,
    pub added: bool,
}

#[derive(Clone, Debug)]
pub struct ExactMarker(std::sync::Arc<str>, u64);

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum ExactChange {
    Added(u32),
    Removed(u32),
}

pub struct PhaseMarker(std::sync::Arc<()>, u64);

pub struct PaidSources<'a> {
    ledger: &'a Ledger,
    maker: &'a str,
    recent: [Option<(&'a str, Option<Name>)>; 4],
    key: String,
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

#[cfg(test)]
thread_local! {
    pub(crate) static FAIL_ARCHIVE: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// Takes each key from the lists by itself, as the reference for taking many at once.
    pub(crate) static ONE_BY_ONE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// How often many keys were taken from the lists at once.
    pub(crate) static SWEPT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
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
