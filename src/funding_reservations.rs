use super::*;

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
