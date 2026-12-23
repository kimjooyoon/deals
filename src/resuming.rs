//! What the watches of every slot say after an append that failed: the same as if it had never been tried.
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::path::PathBuf;

use lines::dice::{Dice, rounds};
use lines::{Name, Store};

use crate::ledger::{ClaimMarker, Ledger, Phase};
use crate::tests::sha;
use crate::watching::{register, shape};

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> Self {
        let folder = std::env::temp_dir().join(format!("deals-resuming-{name}-{}", std::process::id()));
        _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(&folder).unwrap();
        Folder(folder)
    }

    fn store(&self, file: &str) -> Store<Ledger> {
        Store::with_keys(self.0.join(file).to_str().unwrap(), "nowhere".into())
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        _ = std::fs::remove_dir_all(&self.0);
    }
}

const SLOTS: [u8; 3] = [0, 1, 255];
const START: &str = "judge u3\njudge u4\ndeposit u0 9000000\ndeposit u1 9000000\ndeposit u2 9000000";
const PAYERS: [&str; 4] = ["u0", "u1", "u2", "u0"];

type Visited = BTreeMap<String, Option<(Phase, String)>>;

fn visited(ledger: &Ledger, marker: &mut ClaimMarker) -> Option<Visited> {
    let mut all = Visited::new();
    ledger.visit_claim_changes(marker, |_, id, before| {
        assert!(all.insert(id.into(), before.map(|(phase, by)| (phase, by.into()))).is_none(), "{id} twice");
        Some(())
    })?;
    Some(all)
}

fn state(ledger: &Ledger, id: &str) -> Option<(Phase, String)> {
    ledger.find(id).map(|claim| (claim.phase, claim.by.to_string()))
}

/// The tokens that a slot polls with.
struct Slot {
    phases: String,
    activity: String,
    offers: String,
}

struct Pair {
    /// Appends to the first fail at times. To the second they are not even tried.
    stores: [Store<Ledger>; 2],
    slots: Vec<Slot>,
    claims: [ClaimMarker; 2],
    expired: u64,
}

impl Pair {
    fn both<T>(&mut self, mut ask: impl FnMut(&Ledger, &str) -> T) -> [T; 2] {
        self.stores.each_mut().map(|store| {
            let (ledger, revision) = store.read_versioned().unwrap();
            ask(ledger, &revision)
        })
    }

    fn same<T: PartialEq + std::fmt::Debug>(&mut self, what: &str, ask: impl FnMut(&Ledger, &str) -> T) -> T {
        let [got, want] = self.both(ask);
        assert_eq!(got, want, "{what}");
        got
    }

    fn poll(&mut self, at: usize) -> bool {
        let slot = SLOTS[at];
        self.same("alerts", |l, _| (l.phase_alerts(), l.activity_alerts(), l.offer_alerts()));
        self.same("select", |l, _| l.select_watches(slot, false));
        let old = self.slots[at].phases.clone();
        let phases = self.same("phases", |l, revision| {
            l.phase_delta(&old, revision, true).map(|delta| (delta.watch, delta.changes, delta.counts))
        });
        let (token, changes, _) = phases.expect("a watch of phases never ends by itself");
        self.slots[at].phases = token;
        let old = self.slots[at].activity.clone();
        let (token, rows) = self.same("activity", |l, revision| l.activity_changes(&old, revision)).unwrap();
        self.slots[at].activity = token;
        let old = self.slots[at].offers.clone();
        let offers = self.same("offers", |l, revision| l.offer_changes(Some(&old), revision));
        let news = offers.as_ref().is_some_and(|(added, removed)| added.len() + removed.len() > 0);
        if offers.is_none() {
            self.expired += 1;
            self.same("restart", |l, revision| l.offer_changes(None, revision));
        }
        self.slots[at].offers = self.same("revision", |_, revision| revision.to_string());
        !changes.is_empty() || !rows.is_empty() || news
    }

    fn visit(&mut self) {
        let [one, two] = &mut self.stores;
        let ledger = one.read().unwrap();
        let mut got = visited(ledger, &mut self.claims[0]).expect("few makers and claims never end it");
        let want = visited(two.read().unwrap(), &mut self.claims[1]).unwrap();
        // What only a failed append changed may be visited, and is found as it was.
        got.retain(|id, before| want.contains_key(id) || state(ledger, id) != *before);
        assert_eq!(got, want);
    }
}

const RESUME_ROUNDS: u64 = 120;

fn resume_round(round: u64, dice: &mut Dice) -> [u64; 4] {
    let folder = Folder::new(&format!("round-{round}"));
    let big = round.is_multiple_of(12).then_some((round / 12 % 8) as usize);
    let mut stores = ["tried", "plain"].map(|file| folder.store(file));
    let mut names = (0..50).map(|i| format!("t{i:02}")).collect::<Vec<_>>();
    let mut slots = Vec::new();
    stores.iter_mut().for_each(|store| _ = store.add(START).unwrap());
    for slot in SLOTS {
        let (setup, more, _) = shape(dice, big);
        names.extend(more.into_iter().filter(|name| !name.contains('~')).take(300));
        let mut tokens = stores.iter_mut().map(|store| {
            let (ledger, revision) = store.read_versioned().unwrap();
            ledger.select_watches(slot, true);
            ledger.offer_changes(None, &revision).unwrap();
            let activity = ledger.watch_activity(&PAYERS, &revision).0;
            Slot { phases: register(ledger, &setup, &revision).unwrap().token, activity, offers: revision }
        });
        slots.push(tokens.next().unwrap());
        assert_eq!(slots.last().unwrap().phases, tokens.next().unwrap().phases);
    }
    let claims = stores.each_mut().map(|store| store.read().unwrap().track_claims("t", 2, (0..50).step_by(1)).unwrap());
    let mut pair = Pair { stores, slots, claims, expired: 0 };
    let mut recent = vec![names[0].clone()];
    let mut line = |dice: &mut Dice| {
        let (a, b, judge) = (dice.roll(3), dice.roll(3), 3 + dice.roll(2));
        let old = recent[recent.len() - 1 - dice.roll(recent.len().min(9) as u64) as usize].clone();
        let new = names[dice.roll(names.len() as u64) as usize].clone();
        match dice.roll(15) {
            0..5 => {
                recent.push(new.clone());
                format!("offer {new} u{a} {}", 1 + dice.roll(40))
            }
            5..8 => format!("claim {old} u{b}"),
            8 | 9 => format!("cancel {old} u{a}"),
            10 => format!("accept {old} u{a}"),
            11 => format!("dispute {old} u{a}"),
            12 => format!("clear {old} u{judge}"),
            13 => format!("pay u{a} u{b} 3 {new}"),
            _ => "day".into(),
        }
    };
    let [mut failed, mut long, mut told] = [0; 3];
    for step in 0..80 {
        match dice.roll(5) {
            0 | 1 => {
                let next = line(dice);
                let [got, want] = pair.stores.each_mut().map(|store| store.add(&next));
                assert_eq!(got, want, "{next}");
            }
            2 | 3 => {
                let mut batch = "deposit u0 1\n".to_string();
                for _ in 0..dice.roll(6) {
                    batch += &format!("{}\n", line(dice));
                }
                if dice.roll(8) == 0 {
                    // More than a watch of offers holds.
                    (0..1100).for_each(|i| batch += &format!("offer long-{step}-{i} u1 1\n"));
                    long += 1;
                }
                batch += "nonsense";
                let error = pair.stores[0].add(&batch).unwrap_err();
                assert!(error.ends_with("nothing was added"), "{error}");
                failed += 1;
            }
            _ => {
                told += u64::from(pair.poll(dice.roll(3) as usize));
                pair.visit();
            }
        }
    }
    for at in 0..SLOTS.len() {
        pair.poll(at);
        assert!(!pair.poll(at), "news is told once");
    }
    pair.visit();
    assert_eq!(pair.expired, 0, "too few offers are made to end a watch");
    [failed, long, told, 1]
}

#[test]
#[ignore]
fn replay_resume_round() {
    lines::dice::replay("DEALS_RESUME_ROUND", RESUME_ROUNDS, resume_round);
}

#[test]
fn a_refused_append_changes_nothing_that_any_watch_of_any_slot_says() {
    let counts = rounds(RESUME_ROUNDS, resume_round);
    assert!(counts[0] > 2000 && counts[1] > 100 && counts[2] > 500, "{counts:?}");
}

/// Each slot watches the phases of a and b, who pays, and the offers.
fn watching(store: &mut Store<Ledger>) -> Vec<Slot> {
    SLOTS
        .into_iter()
        .map(|slot| {
            let (ledger, offers) = store.read_versioned().unwrap();
            ledger.select_watches(slot, true);
            let phases = ledger.watch_prefixed_phases("", &["a", "b"], &offers).0;
            let activity = ledger.watch_activity(&["p"], &offers).0;
            ledger.offer_changes(None, &offers).unwrap();
            Slot { phases, activity, offers }
        })
        .collect()
}

type Told = (Option<BTreeMap<&'static str, Vec<usize>>>, Option<usize>, Option<[Vec<String>; 2]>);

/// What a slot is told, and by asking again that this was the one time.
fn told(store: &mut Store<Ledger>, slot: u8, tokens: &Slot) -> Told {
    let (ledger, revision) = store.read_versioned().unwrap();
    ledger.select_watches(slot, false);
    let phases = ledger.phase_delta(&tokens.phases, &revision, false);
    let activity = ledger.activity_changes(&tokens.activity, &revision);
    let offers = ledger.offer_changes(Some(&tokens.offers), &revision);
    if let Some(delta) = &phases {
        assert!(ledger.phase_delta(&delta.watch, &revision, false).unwrap().changes.is_empty());
    }
    if let Some((token, _)) = &activity {
        assert!(ledger.activity_changes(token, &revision).unwrap().1.is_empty());
    }
    if offers.is_some() {
        assert_eq!(ledger.offer_changes(Some(&revision), &revision), Some(Default::default()));
    }
    let names = |set: BTreeSet<Name>| set.iter().map(Name::to_string).collect::<Vec<_>>();
    (
        phases.map(|delta| delta.changes),
        activity.map(|(_, rows)| rows.len()),
        offers.map(|(added, removed)| [names(added), names(removed)]),
    )
}

#[test]
fn an_append_with_more_news_than_a_watch_holds_ends_it_only_if_it_does_not_fail() {
    let folder = Folder::new("outgrown");
    let mut store = folder.store("ledger");
    store.add("deposit p 1000000\noffer a p 5\noffer c p 5").unwrap();
    let slots = watching(&mut store);
    // News from before: b, which the failing append takes back, and c, which it brings back under no name.
    store.add("offer b p 5\ncancel c p").unwrap();
    // Too far apart, and too many, to be kept but as 64 runs.
    let numbers = (0..80_000).step_by(2);
    let mut marker = store.read().unwrap().track_claims("n", 5, numbers.clone()).unwrap();
    store.add("offer n00002 p 5").unwrap();
    // Also past the edits that slots wait with before each takes them in.
    let many: String = (0..9000).map(|i| format!("offer n{:05} p 5\n", 4 * i + 4)).collect();
    let batch = format!("cancel b p\ncancel a p\n{many}");
    for _ in 0..3 {
        store.add(&format!("{batch}nonsense")).unwrap_err();
        assert_eq!(store.read().unwrap().offer_alerts()[1], Some((true, true)));
    }
    store.add("cancel a p").unwrap();
    let news = [("cancelled", vec![0]), ("offered", vec![1])].into_iter().collect::<BTreeMap<_, _>>();
    let offers = [vec!["b".into(), "n00002".into()], vec!["a".into(), "c".into()]];
    for (slot, tokens) in SLOTS.into_iter().zip(&slots) {
        let (phases, activity, seen) = told(&mut store, slot, tokens);
        assert_eq!((phases, activity.is_some(), seen), (Some(news.clone()), true, Some(offers.clone())), "{slot}");
    }
    let ledger = store.read().unwrap();
    let mut seen = visited(ledger, &mut marker).expect("the failed append did not end it");
    seen.retain(|id, before| state(ledger, id) != *before);
    assert_eq!(seen.into_keys().collect::<Vec<_>>(), ["n00002"]);
    // The same append, but not refused: now it does end both, and a refused one after it brings none back.
    let slots = watching(&mut store);
    store.add("offer b2 p 5").unwrap();
    store.add(&many).unwrap();
    store.add("offer b3 p 5\ncancel b2 p\nnonsense").unwrap_err();
    store.add("deposit p 1\nnonsense").unwrap_err();
    for (slot, tokens) in SLOTS.into_iter().zip(&slots) {
        let (phases, _, offers) = told(&mut store, slot, tokens);
        assert_eq!((phases.map(|p| p.len()), offers), (Some(0), None), "{slot}");
    }
    assert!(visited(store.read().unwrap(), &mut marker).is_none());
}

const FAILING_CHILD: &str = "DEALS_FAILING_CHILD";

fn largest_file(bytes: libc::rlim_t) {
    let mut limit = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
    unsafe {
        libc::signal(libc::SIGXFSZ, libc::SIG_IGN);
        assert_eq!(libc::getrlimit(libc::RLIMIT_FSIZE, &raw mut limit), 0);
        limit.rlim_cur = bytes.min(limit.rlim_max);
        assert_eq!(libc::setrlimit(libc::RLIMIT_FSIZE, &raw const limit), 0);
    }
}

fn fail_to_write(folder: &Folder) {
    let mut store = folder.store("ledger");
    let text = "y".repeat(2000);
    let proof = format!("sha256-{}", sha(text.as_bytes()));
    let many: String = (0..64).map(|i| format!("offer w{i} p 10 {proof}\n")).collect();
    store.add(&format!("deposit p 100000\ndeposit m 1000\noffer a p 10 {proof}\noffer c p 5\n{many}")).unwrap();
    let before = std::fs::read(folder.0.join("ledger")).unwrap();
    // Longer than the whole ledger, since macOS counts an append from 0. Each text is there as hex.
    let hex = "79".repeat(2000);
    let batch: String = (0..64).map(|i| format!("prove w{i} m {hex}\n")).collect();
    let batch = format!("prove a m {hex}\noffer b p 5\n{batch}");
    for _ in 0..3 {
        let slots = watching(&mut store);
        largest_file(before.len() as libc::rlim_t + 5000);
        for _ in 0..3 {
            let error = store.add(&batch).unwrap_err();
            assert!(error.contains(&format!("os error {}", libc::EFBIG)), "{error}");
            assert_eq!(std::fs::read(folder.0.join("ledger")).unwrap(), before);
        }
        largest_file(libc::RLIM_INFINITY);
        for (slot, tokens) in SLOTS.into_iter().zip(&slots) {
            assert_eq!(told(&mut store, slot, tokens), (Some([].into()), Some(0), Some(Default::default())), "{slot}");
        }
    }
    let slots = watching(&mut store);
    largest_file(before.len() as libc::rlim_t + 5000);
    store.add(&batch).unwrap_err();
    largest_file(libc::RLIM_INFINITY);
    store.add("offer b p 5\ncancel c p").unwrap();
    for (slot, tokens) in SLOTS.into_iter().zip(&slots) {
        let (phases, activity, offers) = told(&mut store, slot, tokens);
        assert_eq!(phases, Some([("offered", vec![1])].into()), "{slot}");
        assert_eq!((activity, offers), (Some(0), Some([vec!["b".into()], vec!["c".into()]])), "{slot}");
    }
}

#[test]
fn a_write_that_fails_halfway_ends_no_watch_of_any_slot() {
    if let Ok(folder) = std::env::var(FAILING_CHILD) {
        return fail_to_write(&Folder(folder.into()));
    }
    let folder = Folder::new("halfway");
    // The limit is for a whole process.
    let done = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "resuming::a_write_that_fails_halfway_ends_no_watch_of_any_slot"])
        .env(FAILING_CHILD, &folder.0)
        .output()
        .unwrap();
    assert!(done.status.success(), "{}", String::from_utf8_lossy(&done.stdout));
}

// The ledger is moved away while an append is tried, so it cannot be read again when that is refused.
#[test]
fn watches_go_on_after_a_failed_append_only_if_nobody_else_has_written() {
    for others in ["", "offer b p 5\n"] {
        let folder = Folder::new(&format!("between-{}", others.len()));
        let (path, aside) = (folder.0.join("ledger"), folder.0.join("aside"));
        let mut store = folder.store("ledger");
        store.add("deposit p 1000\noffer a p 5").unwrap();
        let slots = watching(&mut store);
        store.add("offer c p 5").unwrap();
        let revision = store.read_versioned().unwrap().1;
        let move_away = |_: &Ledger| _ = std::fs::rename(&path, &aside);
        let parts = ["offer d p 5\ncancel a p\ncancel c p", "nonsense"];
        store.add_parts_observed(&parts, &revision, move_away, |_, _| ()).unwrap_err();
        assert!(store.read().is_err());
        std::fs::rename(&aside, &path).unwrap();
        std::fs::OpenOptions::new().append(true).open(&path).unwrap().write_all(others.as_bytes()).unwrap();
        store.add("cancel a p").unwrap();
        for (slot, tokens) in SLOTS.into_iter().zip(&slots) {
            let news = told(&mut store, slot, tokens);
            if others.is_empty() {
                let offers = [vec!["c".into()], vec!["a".into()]];
                assert_eq!((news.0, news.2), (Some([("cancelled", vec![0])].into()), Some(offers)), "{slot}");
                assert!(news.1.is_some());
            } else {
                assert_eq!(news, (None, None, None), "{slot}");
            }
        }
    }
}
