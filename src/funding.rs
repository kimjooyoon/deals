use std::collections::BTreeSet;
use std::path::PathBuf;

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

#[test]
fn only_what_is_earned_and_left_after_each_fee_reaches_the_target() {
    let mut l = run(&start());
    for who in ["a", "b"] {
        add(&mut l, &format!("join o{who} {who} f 150 5 9 60")).unwrap();
    }
    assert_eq!(l.check("reserve f m r").unwrap_err(), "below_target: f counts 114 of 150");
    for line in ["grant z 5000", &format!("offer free z 5000 sha256-{}", sha(b"x"))] {
        add(&mut l, line).unwrap();
    }
    assert_eq!(refusal(&l, "join free z f 150 5 9 0"), "no_earned");
    assert_eq!(refusal(&l, "reserve f m r"), "below_target");
    add(&mut l, "join oc c f 150 5 9 60").unwrap();
    assert_eq!(ask(&l, "fund", "f")["counted"], 171);
    add(&mut l, "reserve f m r").unwrap();
    let shown = ask(&l, "fund", "f");
    assert_eq!(shown["reserved"], json!({"by": "m", "request": "r", "day": 0}));
    assert_eq!((&shown["counted"], &shown["orders"], &shown["state"]), (&json!(171), &json!(3), &json!("reserved")));
}

#[test]
fn more_free_tokens_count_nothing_and_a_season_takes_nothing_from_what_was_counted() {
    for free in [0, 1, 3, 40, 900] {
        let grant = if free > 0 { format!("grant a {free}\n") } else { String::new() };
        let proof = sha(b"x");
        let mut l = run(&format!(
            "{grant}deposit a 60\noffer o a {} sha256-{proof}\njoin o a f 57 5 9 60\nreserve f m r",
            60 + free
        ));
        assert_eq!(l.fund("f").unwrap().right.unwrap().counted, 57);
        add(&mut l, "season").unwrap();
        lists_are_right(&l, "season");
        assert_eq!(l.find("o").unwrap().amount, 60);
        add(&mut l, "prove o m 78").unwrap();
        assert_eq!(has(&l, "m"), (0, 57));
        assert_eq!(l.expired.free, free);
        earned_and_free_kept(&l, "season");
    }
}

#[test]
fn a_fund_refuses_with_a_code_and_changes_nothing() {
    let mut l = run(&format!("{}offer judged z 10\noffer own z 20 q sha256-{}", start(), sha(b"x")));
    add(&mut l, "join oa a f 57 5 9 60").unwrap();
    for (line, wanted) in [
        ("join none b f 57 5 9 60", "order_unknown"),
        ("join ob a f 57 5 9 60", "not_payer"),
        ("join oa a g 57 5 9 60", "order_joined"),
        ("join judged z f 57 5 9 10", "order_unproved"),
        ("join own z f 57 5 9 20", "terms_differ"),
        ("join ob b f 58 5 9 60", "terms_differ"),
        ("join ob b f 57 6 9 60", "terms_differ"),
        ("join ob b f 57 5 8 60", "terms_differ"),
        ("join ob b g 57 0 9 60", "bad_terms"),
        ("join ob b g 57 9 9 60", "bad_terms"),
        ("join ob b g 0 5 9 60", "bad_terms"),
        ("join ob b f 57 5 9 59", "split_changed"),
        ("reserve g m r", "fund_unknown"),
        ("reserve f a r", "maker_refused"),
    ] {
        assert_eq!(refusal(&l, line), wanted, "{line}");
    }
    for line in ["prove oa m 78", "reuse oa m oa", "claim oa m", "cancel oa m"] {
        assert!(l.check(line).is_err(), "{line}: nobody has reserved it");
    }
    assert!(l.offers("m", true, 100).all(|(id, _)| id != "oa"), "nobody is sent to an offer they can't prove");
    add(&mut l, "reserve f m r").unwrap();
    add(&mut l, "join ob b g 57 5 9 60").unwrap();
    for (line, wanted) in [
        ("reserve f m r", "done"),
        ("reserve g m r", "request_reused"),
        ("reserve none m r", "request_reused"),
        ("reserve f m s", "fund_reserved"),
        ("reserve f n r", "fund_reserved"),
        ("join oc c f 57 5 9 60", "fund_reserved"),
        ("cancel oa a", "order_reserved"),
    ] {
        assert_eq!(refusal(&l, line), wanted, "{line}");
    }
    assert!(l.check("prove oa n 78").is_err() && l.check("prove oa m 78").is_ok());
    assert!(l.offers("m", true, 100).any(|(id, _)| id == "oa") && l.offers("n", true, 100).all(|(id, _)| id != "oa"));
    let mut only = run(&format!("deposit a 60\noffer o a 60 m sha256-{}\njoin o a f 57 5 9 60", sha(b"x")));
    assert_eq!(refusal(&only, "reserve f n r"), "maker_refused");
    add(&mut only, "day").unwrap();
    add(&mut only, "cancel o a").unwrap();
    assert_eq!((only.find("o").unwrap().phase, only.failed("m", "")), (Phase::Cancelled, 0), "m was never late");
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

#[test]
fn of_reservations_at_the_same_time_one_wins() {
    let folder = Folder::new("fund-race");
    for round in 0..40 {
        let name = format!("{round}.deals");
        let text = start() + "join oa a f 150 5 9 60\njoin ob b f 150 5 9 60\njoin oc c f 150 5 9 60";
        folder.open(&name).add(&text).unwrap();
        let gate = std::sync::Barrier::new(4);
        let results: Vec<_> = std::thread::scope(|scope| {
            let each = |i: usize| {
                let (folder, gate, name) = (&folder, &gate, &name);
                scope.spawn(move || {
                    let mut store = folder.open(name);
                    store.read().unwrap();
                    gate.wait();
                    store.add(&format!("reserve f m{} r{}", i / 2, i % 2)).map(|_| ())
                })
            };
            let threads: Vec<_> = (0..4).map(each).collect();
            threads.into_iter().map(|thread| thread.join().unwrap()).collect()
        });
        assert_eq!(results.iter().filter(|result| result.is_ok()).count(), 1, "{results:?}");
        assert!(results.into_iter().filter(Result::is_err).all(|result| code(result) == "fund_reserved"));
    }
}

/// What happens to a fund of three offers of 60 that closes on day 1 and is due on day 2.
#[derive(Default)]
struct Expected {
    day: u64,
    left: bool,
    reserved: bool,
    paid: [bool; 2],
}

impl Expected {
    fn step(&mut self, step: usize) -> bool {
        let is_open = self.day < 1 && !self.reserved && !self.left;
        let is_due = self.reserved && self.day < 2;
        let (can, done) = match step {
            0 => (is_open, &mut self.left),
            1 => (is_open, &mut self.reserved),
            2 | 4 => (is_due, &mut self.paid[0]),
            3 => (is_due, &mut self.paid[1]),
            _ => {
                self.day += 1;
                return true;
            }
        };
        can && !std::mem::replace(done, true)
    }
}

fn orders(steps: &mut Vec<usize>, from: usize, see: &mut dyn FnMut(&[usize])) {
    if from == steps.len() {
        return see(steps);
    }
    for i in from..steps.len() {
        // The days are alike, so only their first order counts.
        if steps[from..i].contains(&steps[i]) {
            continue;
        }
        steps[from..=i].rotate_right(1);
        orders(steps, from + 1, see);
        steps[from..=i].rotate_left(1);
    }
}

#[test]
fn every_order_of_leaving_reserving_paying_expiring_and_restarting_pays_once_and_holds_nothing_at_the_end() {
    let folder = Folder::new("fund-orders");
    let x = hex(b"x");
    let lines = [
        "cancel oa a".to_string(),
        "reserve f m r".into(),
        format!("prove oa m {x}"),
        format!("prove ob m {x}"),
        format!("prove oa m {x}"),
        "day".into(),
    ];
    let text = start() + "join oa a f 150 1 2 60\njoin ob b f 150 1 2 60\njoin oc c f 150 1 2 60";
    let (mut seen, mut outcomes) = (0, std::collections::BTreeMap::new());
    orders(&mut vec![0, 1, 2, 3, 4, 5, 5], 0, &mut |steps| {
        let name = format!("{seen}.deals");
        seen += 1;
        let mut store = folder.open(&name);
        store.add(&text).unwrap();
        let mut expected = Expected::default();
        for (at, &step) in steps.iter().enumerate() {
            // Restarts before, at and after each deadline: after each step in some of the orders.
            if (seen >> at) & 1 == 1 {
                store = folder.open(&name);
            }
            assert_eq!(store.add(&lines[step]).is_ok(), expected.step(step), "{steps:?} at {at}");
            earned_and_free_kept(store.read().unwrap(), &lines[step]);
        }
        let ledger = store.read().unwrap();
        let paid = expected.paid.iter().filter(|paid| **paid).count() as u64;
        assert_eq!(has(ledger, "m"), (0, 57 * paid), "{steps:?}");
        let back = [("a", !expected.paid[0]), ("b", !expected.paid[1]), ("c", true)];
        assert!(back.iter().all(|&(who, back)| has(ledger, who) == (0, 60 * u64::from(back))), "{steps:?}");
        assert_eq!(ledger.audited_balances().1, 0, "{steps:?}: nothing is held");
        assert_eq!(folder.open(&name).read().unwrap().claims(), ledger.claims());
        *outcomes.entry((expected.left, expected.reserved, paid)).or_insert(0) += 1;
        std::fs::remove_file(folder.0.join(&name)).unwrap();
    });
    assert_eq!(seen, 2520);
    assert_eq!(outcomes.len(), 5, "left, closed, and reserved with none, one or two paid: {outcomes:?}");
}

const ROUNDS: u64 = 3000;

fn fund_round(round: u64, dice: &mut Dice) -> [u64; 5] {
    let (mut l, mut plain) = (ledger(), ledger());
    let (x, proof) = (hex(b"x"), format!("sha256-{}", sha(b"x")));
    let [mut reserved, mut paid, mut ignored, mut seasons, mut shrunk] = [0; 5];
    for who in ["u0", "u1", "u2", "u3", "u4"] {
        _ = [&mut l, &mut plain].map(|l| add(l, &format!("deposit {who} 300")).unwrap());
    }
    let open_offers = |l: &Ledger| l.list("offers", "").map(|(_, id, _)| id).collect::<BTreeSet<_>>();
    let step_of = |step: u64| step.to_string();
    l.offer_changes(None, "0").unwrap();
    let (mut offers, mut seen) = (BTreeSet::new(), 0);
    let (mut marker, mut rewards) = (l.exact_marker("u3"), Vec::<u64>::new());
    for step in 0..100 {
        let (payer, maker, order, fund) =
            (dice.roll(3), 3 + dice.roll(2), step - dice.roll(12).min(step), dice.roll(6));
        let line = match dice.roll(24) {
            0 | 1 => format!("grant u{payer} {}", 1 + dice.roll(8)),
            2..6 => format!("offer o{step} u{payer} {} {proof}", 2 + dice.roll(40)),
            6 => format!("offer o{step} u{payer} {} u{maker} {proof}", 2 + dice.roll(40)),
            7..14 => {
                let Some(claim) = l.find(&format!("o{order}")) else { continue };
                let there = l.fund(&format!("f{fund}")).filter(|_| dice.roll(8) > 0);
                let [target, closes, due] = there.map_or_else(
                    || [1 + dice.roll(40), l.day + dice.roll(5), l.day + 3 + dice.roll(5)],
                    |there| [there.target, there.closes, there.due],
                );
                format!("join o{order} {} f{fund} {target} {closes} {due} {}", claim.payer, claim.reward.earned)
            }
            14..17 => format!("reserve f{fund} u{maker} r{}", dice.roll(12)),
            17..20 => format!("prove o{order} u{maker} {x}"),
            20 => format!("cancel o{order} u{payer}"),
            21 if dice.roll(3) == 0 => "season".into(),
            21 => format!("prove o{order} u{maker} {x}"),
            _ => "day".into(),
        };
        let before = l.claims();
        if round.is_multiple_of(4) && (line == "day" || line == "season") {
            fail_everywhere(&mut l, &line, 1, true);
            add(&mut plain, &line).unwrap();
        } else {
            let result = l.add(0, &line);
            assert_eq!(result, plain.add(0, &line), "{line}");
            if result.is_err() {
                assert!(l.claims() == before, "{line}");
                continue;
            }
        }
        if round.is_multiple_of(3) {
            saved(&mut l);
        }
        l.settle();
        let now = open_offers(&l);
        let (added, removed) = l.offer_changes(Some(&step_of(seen)), &step_of(step)).unwrap();
        assert!(added.iter().eq(now.difference(&offers)) && removed.iter().eq(offers.difference(&now)), "{line}");
        (offers, seen) = (now, step);
        if let Some(changes) = l.exact_changes_since(&marker) {
            for change in changes {
                match change {
                    ExactChange::Added(0) | ExactChange::Removed(0) => {}
                    ExactChange::Added(net) => rewards.push(net.into()),
                    ExactChange::Removed(net) => {
                        let at = rewards.iter().position(|reward| *reward == u64::from(net));
                        rewards.swap_remove(at.unwrap_or_else(|| panic!("{net} was not there before {line}")));
                    }
                }
            }
            rewards.sort_by(|a, b| b.cmp(a));
            assert!(l.exact_rewards("u3", 0, usize::MAX).eq(rewards.iter().copied()), "{line}");
        } else {
            rewards = l.exact_rewards("u3", 0, usize::MAX).collect();
        }
        marker = l.exact_marker("u3");
        let after = l.claims();
        for (id, was) in &before {
            let is = &after[id];
            assert!(!was.phase.is_over() || was == is, "{id} was over before {line}");
            paid += u64::from(was.phase != Phase::Paid && is.phase == Phase::Paid);
            ignored += u64::from(was.phase == Phase::Offered && is.phase == Phase::Ignored && line == "day");
            if was.phase == Phase::Funding && is.phase != Phase::Funding {
                assert!(is.phase == Phase::Cancelled || line.starts_with("reserve "), "{id} after {line}");
            }
            let right = l.fund_of(id).and_then(|fund| l.fund(&fund)?.right);
            if let Some(right) = right.filter(|_| was.phase == Phase::Offered) {
                assert_eq!(is.by, right.maker, "{line}");
                assert!(is.phase != Phase::Cancelled, "{line}");
                shrunk += u64::from(is.amount < was.amount);
            }
            if is.phase == Phase::Paid && was.phase != Phase::Paid {
                assert!(l.fund_of(id).is_none() || was.phase == Phase::Offered, "{line}");
            }
        }
        reserved += u64::from(line.starts_with("reserve "));
        seasons += u64::from(line == "season");
        for name in (0..6).map(|n| format!("f{n}")) {
            let Some(fund) = l.fund(&name) else { continue };
            let orders: Vec<_> = l.fund_orders(&name, "").collect();
            let is_over = ["closed", "ended"].contains(&fund.state(l.day));
            assert!(!is_over || orders.iter().all(|(_, claim)| claim.phase.is_over()), "{name} after {line}");
            assert_eq!(l.live_funds("").any(|(_, live)| live == name), !is_over, "{name} after {line}");
            assert!(orders.iter().all(|(_, claim)| claim.proof == fund.proof));
            if line.starts_with(&format!("reserve {name} ")) {
                let nets = orders.iter().filter(|(_, claim)| claim.phase == Phase::Offered);
                let sum: u64 = nets.map(|(_, claim)| claim.reward.earned - fee(claim.reward.earned)).sum();
                assert!(sum >= fund.target && fund.right.unwrap().counted == sum, "{line}");
            }
        }
        earned_and_free_kept(&l, &line);
        l.settle();
        lists_are_right(&l, &line);
    }
    plain.settle();
    assert!(l.places().eq(plain.places()) && l.claims() == plain.claims());
    [reserved, paid, ignored, seasons, shrunk]
}

#[test]
fn no_order_of_events_pays_a_fund_twice_or_leaves_something_in_it() {
    let [reserved, paid, ignored, seasons, shrunk] = rounds(ROUNDS, fund_round);
    assert!(
        reserved > 500 && paid > 500 && ignored > 200 && seasons > 500 && shrunk > 30,
        "{reserved} {paid} {ignored} {seasons} {shrunk}"
    );
}

#[test]
#[ignore]
fn replay_fund_round() {
    lines::dice::replay("DEALS_FUND_ROUND", ROUNDS, fund_round);
}

#[test]
fn large_funds_keep_the_lists_through_bulk_changes_and_a_restart() {
    let folder = Folder::new("fund-large");
    let proof = sha(b"x");
    let mut text = "deposit p 100000\ngrant p 1500\n".to_string();
    (0..1500).for_each(|i| text += &format!("offer j{i:04} p {} sha256-{proof}\n", 10 + i % 7));
    let mut store = folder.open("a.deals");
    store.add(&text).unwrap();
    let free: Vec<_> = store.read().unwrap().claims().into_iter().collect();
    let joins = free.iter().filter(|(_, claim)| claim.reward.earned > 0);
    let joins: String = joins.map(|(id, c)| format!("join {id} p f 9000 3 5 {}\n", c.reward.earned)).collect();
    let count = joins.lines().count() as u64;
    store.add(&joins).unwrap();
    for lines in ["reserve f m r", "season", "prove j1400 m 78\nreuse j1401 m j1400", "day\nday\nday\nday\nday"] {
        store.add(lines).unwrap();
        let ledger = store.read().unwrap();
        lists_are_right(ledger, lines);
        earned_and_free_kept(ledger, lines);
        assert_eq!(folder.open("a.deals").read().unwrap().claims(), ledger.claims(), "{lines}");
    }
    let ledger = store.read().unwrap();
    assert_eq!(ledger.fund("f").unwrap().right.unwrap().orders, count);
    assert_eq!((ledger.phase_totals()["ignored"], ledger.phase_totals()["paid"]), (count - 2, 2));
    assert_eq!(ledger.audited_balances().1, 0);
}
