use std::collections::BTreeSet;
use std::path::PathBuf;

#[path = "funding_reservations.rs"]
mod reservations;
#[path = "funding_simulation.rs"]
mod simulation;
#[path = "funding_snapshots.rs"]
mod snapshots;

use lines::dice::{Dice, rounds};
use lines::{Document, Store, json};

use crate::ledger::{ExactChange, Ledger, Phase, Purse, fee};
use crate::tests::{add, ask, fail_everywhere, has, hex, ledger, lists_are_right, run, saved, sha};

fn code(result: Result<(), String>) -> String {
    result.unwrap_err().split_once(": ").unwrap().0.into()
}

fn refusal(ledger: &Ledger, line: &str) -> String {
    code(ledger.check(line))
}

fn earned_and_free_kept(ledger: &Ledger, line: &str) {
    let sum = |part: fn(&Purse) -> u64| ledger.places().map(|(_, purse)| part(&purse)).sum::<u64>();
    assert_eq!((sum(|p| p.free), sum(|p| p.earned)), (ledger.issued.free, ledger.issued.earned), "{line}");
    assert_eq!(ask(ledger, "audit", "")["adds_up"], true, "{line}");
}

fn start() -> String {
    let proof = sha(b"x");
    let payers = ["a", "b", "c"];
    let mut text: String =
        payers.map(|who| format!("deposit {who} 60\noffer o{who} {who} 60 sha256-{proof}\n")).concat();
    text += "deposit z 100\n";
    text
}

struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> Self {
        let folder = std::env::temp_dir().join(format!("deals-{name}-{}", std::process::id()));
        std::fs::create_dir(&folder).unwrap();
        Folder(folder)
    }

    fn open(&self, name: &str) -> Store<Ledger> {
        let file = self.0.join(name);
        Store::with_keys(file.to_str().unwrap(), self.0.join("keys")).with_cache(self.0.join("cache"))
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Offers of 1 free token and 10 others, each of its own payer. `joined` of them are in funds of 100.
fn cost_input(n: usize, joined: usize, is_reserved: bool) -> String {
    let proof = sha(b"x");
    let mut text = String::new();
    for i in 0..n {
        text += &format!("deposit u{i} 10\ngrant u{i} 1\noffer o{i} u{i} 11 sha256-{proof}\n");
    }
    // Spread over all offers, so that those in funds don't lie next to each other.
    for at in 0..joined {
        let i = at * (n / joined);
        text += &format!("join o{i} u{i} f{} 9 2 3 10\n", at / 100);
    }
    let funds = if is_reserved { joined.div_ceil(100) } else { 0 };
    (0..funds).for_each(|f| text += &format!("reserve f{f} m r{f}\n"));
    text
}

#[test]
fn lists_stay_right_when_a_season_or_a_day_ends_most_offers_at_once() {
    for (joined, is_reserved) in [(0, false), (100, false), (1100, false), (100, true), (1100, true)] {
        // Some offers outlive it, as they hold no free tokens or are in no fund.
        let mut text = cost_input(1100, joined, is_reserved);
        (0..300).for_each(|i| text += &format!("deposit v{i} 9\noffer k{i} v{i} 9\n"));
        for event in ["season", "day\nday\nday"] {
            let mut l = ledger();
            text.lines().for_each(|line| l.add(0, line).unwrap());
            l.settle();
            // A change that the lists don't show yet.
            l.add(0, "cancel k7 v7").unwrap();
            event.lines().for_each(|line| l.add(0, line).unwrap());
            l.settle();
            lists_are_right(&l, event);
            earned_and_free_kept(&l, event);
            let open = l.claims().values().filter(|claim| claim.phase == Phase::Offered).count();
            let expected = match event {
                "season" if is_reserved => 299 + joined,
                "season" => 299,
                _ => 299 + 1100 - joined,
            };
            assert_eq!(open, expected, "{joined} {is_reserved} {event}");
            for line in ["offer z v7 5", "deposit m 100", "claim k8 m", "day", "cancel k9 v9"] {
                add(&mut l, line).unwrap();
                lists_are_right(&l, line);
            }
        }
    }
}

#[test]
fn taking_many_orders_at_once_leaves_what_taking_each_by_itself_leaves() {
    use crate::ledger::{ONE_BY_ONE, SWEPT};
    for ends in [50, 1023, 1024, 1025] {
        for (joined, is_reserved) in [(0, false), (ends / 2, false), (ends, false), (ends / 2, true), (ends, true)] {
            for kept in [0, 100, ends - 1, ends, ends + 1] {
                let mut text = cost_input(ends, joined, is_reserved);
                (0..kept).for_each(|i| text += &format!("deposit v{i} 9\noffer k{i} v{i} 9\n"));
                // With the lists as they are after the events, and as a snapshot packs them.
                for (event, is_packed) in [("season", false), ("season", true), ("day\nday\nday", false)] {
                    let gone = match event {
                        "season" if is_reserved => ends - joined,
                        "season" => ends,
                        _ => joined,
                    };
                    let after = |one_by_one: bool| {
                        ONE_BY_ONE.set(one_by_one);
                        SWEPT.set(0);
                        let mut l = ledger();
                        text.lines().for_each(|line| l.add(0, line).unwrap());
                        l.settle();
                        if is_packed {
                            l.fields();
                        }
                        event.lines().for_each(|line| l.add(0, line).unwrap());
                        let swept = usize::from(!one_by_one && gone >= 1024);
                        assert_eq!(SWEPT.get(), swept, "{ends} {joined} {is_reserved} {kept} {event:?}");
                        l
                    };
                    // What comes later is the same too, whether or not something was saved in between.
                    for later in ["", "deposit x 99\noffer a0 x 5\noffer z x 4\nday\ncancel k2 v2\noffer k x 9"] {
                        let [mut many, mut each] = [false, true].map(|one_by_one| {
                            let mut l = after(one_by_one);
                            later.lines().filter(|_| kept > 99).for_each(|line| l.add(0, line).unwrap());
                            l
                        });
                        ONE_BY_ONE.set(false);
                        let case =
                            format!("{ends} {joined} {is_reserved} {kept} {event:?} {is_packed} {}", later.len());
                        for ((name, many), (_, each)) in many.fields().into_iter().zip(each.fields()) {
                            assert!(many == each, "{case}: {name}");
                        }
                        assert!(many.listed() == each.listed(), "{case}");
                        assert!(all_of(&many) == all_of(&each), "{case}");
                    }
                }
            }
        }
    }
}

#[test]
fn a_failed_batch_that_takes_many_orders_at_once_leaves_the_saved_bytes_and_can_be_retried() {
    use crate::ledger::{ONE_BY_ONE, SWEPT};
    for (joined, before, event) in [(0, "", "season"), (1100, "", "season"), (1100, "day", "day")] {
        let mut text = cost_input(1100, joined, false);
        (0..300).for_each(|i| text += &format!("deposit v{i} 9\noffer k{i} v{i} 9\n"));
        text += before;
        let [mut tried, mut plain] = [(); 2].map(|()| {
            let mut l = ledger();
            text.lines().for_each(|line| l.add(0, line).unwrap());
            l
        });
        SWEPT.set(0);
        assert_eq!(fail_everywhere(&mut tried, event, 73, true), 1100_u64.div_ceil(73), "{joined} {event}");
        assert_eq!(SWEPT.get(), 1, "{joined} {event}");
        saved(&mut plain);
        ONE_BY_ONE.set(true);
        plain.add(0, event).unwrap();
        ONE_BY_ONE.set(false);
        assert!(saved(&mut tried) == saved(&mut plain), "{joined} {event}");
        assert!(all_of(&tried) == all_of(&plain), "{joined} {event}");
    }
}

#[test]
#[ignore = "a measurement"]
fn fund_cost() {
    use crate::ledger::FAIL_ARCHIVE;
    use crate::weigh::{Row, alone, cost, heap};
    let states = ["0.none", "10.waiting", "100.waiting", "10.reserved", "100.reserved"];
    let cases: Vec<_> = [1000, 100_000].iter().flat_map(|n| states.map(|state| format!("{n}.{state}"))).collect();
    fn spent<T>(row: &mut Vec<Row>, name: &'static str, work: impl FnOnce() -> T) -> T {
        let names = ["work", "allocations", "held"].map(|what| &*format!("{name}.{what}").leak());
        row.reserve(4);
        let (made, [held, _, allocations]) = heap(|| cost(row, [name, names[0]], work));
        row.extend([(names[1], allocations as f64, "allocations"), (names[2], held as f64, "bytes")]);
        made
    }
    alone("funding::fund_cost", &cases, |case| {
        let [n, share, state] = case.split('.').collect::<Vec<_>>()[..] else { panic!("{case}") };
        let (n, is_reserved) = (n.parse::<usize>().unwrap(), state == "reserved");
        let joined = n * share.parse::<usize>().unwrap() / 100;
        let text = cost_input(n, joined, is_reserved);
        let built = || {
            let mut market = ledger();
            text.lines().for_each(|line| market.add(0, line).unwrap_or_else(|e| panic!("{line}: {e}")));
            market.settle();
            market
        };
        let mut row = Vec::new();
        let mut seasoned = spent(&mut row, "build", built);
        let mut ended = built();
        spent(&mut row, "season", || add(&mut seasoned, "season").unwrap());
        spent(&mut row, "day", || add(&mut ended, "day").unwrap());
        (0..usize::from(is_reserved)).for_each(|_| add(&mut ended, "day").unwrap());
        let reserved = if is_reserved { joined } else { 0 };
        for (event, archived, names) in
            [("season", n - reserved, ["season.fail", "season.retry"]), ("day", joined, ["end.fail", "end.retry"])]
        {
            if archived == 0 {
                continue;
            }
            let mut again = (event == "season").then(built);
            let failed = again.as_mut().unwrap_or(&mut ended);
            FAIL_ARCHIVE.set(archived);
            spent(&mut row, names[0], || failed.add(0, event).unwrap_err());
            assert_eq!(FAIL_ARCHIVE.get(), 0);
            spent(&mut row, names[1], || add(failed, event).unwrap());
            if let Some(mut again) = again {
                assert_eq!(saved(&mut again), saved(&mut seasoned));
            }
        }
        if !is_reserved {
            assert!(seasoned.claims().values().all(|claim| claim.phase == Phase::Cancelled));
        }
        assert_eq!(ended.claims().values().filter(|claim| claim.phase.is_over()).count(), joined);

        let folder = Folder::new("fund-cost");
        std::fs::write(folder.0.join("a.deals"), &text).unwrap();
        spent(&mut row, "replay", || _ = folder.open("a.deals").read().unwrap());
        let mut store = folder.open("a.deals");
        spent(&mut row, "reopen", || _ = store.read().unwrap());
        spent(&mut row, "write", || _ = store.add("deposit m 1").unwrap());
        // What was applied before the refusal goes, and with it the ledger in memory.
        spent(&mut row, "write.fail", || _ = store.add("deposit m 1\nreserve none m r").unwrap_err());
        spent(&mut row, "write.retry", || _ = store.add("deposit m 1").unwrap());
        assert_eq!(has(store.read().unwrap(), "m"), (0, 2));
        row
    });
}

fn all_of(ledger: &Ledger) -> impl PartialEq + std::fmt::Debug + use<> {
    let funds: Vec<_> = ledger.live_funds("").map(|(_, name)| (ledger.fund(&name), ledger.raised(&name))).collect();
    let lists = ["offers", "proof", "work", "mine", "due", "of"].map(|list| ledger.list(list, "").collect::<Vec<_>>());
    let told = ["audit", "funds"].map(|question| ask(ledger, question, ""));
    (ledger.claims(), ledger.places().collect::<Vec<_>>(), ledger.phase_totals(), funds, lists, told)
}
