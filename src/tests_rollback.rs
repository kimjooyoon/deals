use super::*;

#[test]
fn a_failed_archive_never_commits_part_of_an_event() {
    use crate::ledger::FAIL_ARCHIVE;
    let folder = std::env::temp_dir().join(format!("deals-archive-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let file = folder.join("market.deals").display().to_string();
    let open = || Store::<Ledger>::with_keys(&file, folder.join("keys")).with_cache(folder.join("cache"));
    let same = |left: &Ledger, right: &Ledger| {
        assert_eq!(left.day, right.day);
        assert_eq!(left.claims(), right.claims());
        assert_eq!(all(left.places()), all(right.places()));
        for list in ["due", "offers"] {
            assert!(left.list(list, "").eq(right.list(list, "")));
        }
        assert_eq!(ask(left, "audit", "")["adds_up"], true);
        for l in [left, right] {
            let sum = l
                .places()
                .fold(Purse::default(), |p, (_, q)| Purse { free: p.free + q.free, earned: p.earned + q.earned });
            assert_eq!(sum, l.issued);
        }
    };
    for (event, short, ends) in [("day", 0, 6), ("season", 6, 6), ("season", 3, 3), ("cancel c0 ann", 0, 1)] {
        let text = settlement_input(6, event, short);
        let replay = |s: &str| {
            let mut l = ledger();
            for line in s.lines() {
                l.add(0, line).unwrap();
            }
            l.settle();
            l
        };
        let before = replay(&text);
        let after = replay(&format!("{text}{event}\n"));
        for at in 1..=ends {
            std::fs::write(&file, &text).unwrap();
            let mut store = open();
            same(store.read().unwrap(), &before);
            FAIL_ARCHIVE.set(at);
            assert!(store.add(&format!("deposit ann 1\n{event}\nday")).unwrap_err().ends_with("; nothing was added"));
            same(store.read().unwrap(), &before);
            FAIL_ARCHIVE.set(at);
            assert!(store.add(event).unwrap_err().contains("injected archive error"));
            assert_eq!(std::fs::read_to_string(&file).unwrap(), text);
            same(store.read().unwrap(), &before);
            same(open().read().unwrap(), &before);
            store.add(event).unwrap();
            same(store.read().unwrap(), &after);
            same(open().read().unwrap(), &after);
            if event != "cancel c0 ann" {
                let left = after.list("due", "").count() + after.list("offers", "").count();
                assert_eq!(left, if event == "day" { 0 } else { 6 - ends });
                store.add(event).unwrap();
                let again = open();
                assert!(all({ again }.read().unwrap().places()).iter().eq(&all(after.places())), "paid once");
            }
            let mut direct = replay(&text);
            FAIL_ARCHIVE.set(at);
            assert_eq!(add(&mut direct, event).unwrap_err(), "injected archive error");
            direct.settle();
            same(&direct, &before);
            add(&mut direct, event).unwrap();
            same(&direct, &after);
        }
    }
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn a_batch_that_fails_anywhere_leaves_the_saved_bytes_and_can_be_retried() {
    for (n, event, short, step) in
        [(6, "day", 0, 1), (6, "season", 6, 1), (6, "season", 3, 1), (1100, "day", 0, 73), (1100, "season", 1100, 73)]
    {
        let text = settlement_input(n, event, short);
        let (mut tried, mut plain) = (run(&text), run(&text));
        let ends = if event == "day" { n } else { short };
        assert_eq!(fail_everywhere(&mut tried, event, step, true), ends.div_ceil(step) as u64);
        saved(&mut plain);
        plain.add(0, event).unwrap();
        assert!(saved(&mut tried) == saved(&mut plain), "{event} {n}");
    }
}

#[test]
fn no_order_of_events_lets_a_failed_batch_leave_a_trace() {
    let [days, seasons, several] = rounds(100, |round, dice| {
        let [mut days, mut seasons, mut several] = [0; 3];
        let (mut tried, mut plain) = (ledger(), ledger());
        let look = round.is_multiple_of(2);
        for step in 0..150 {
            let (a, b, c) = (dice.roll(4), dice.roll(4), step - dice.roll(12).min(step));
            let line = match (step, dice.roll(18)) {
                (0 | 1, _) => format!("judge u{}", step + 3),
                (2..6, _) => format!("deposit u{} 5000", step - 2),
                (_, 0) => format!("grant u{a} {}", 1 + dice.roll(90)),
                (_, 1..6) => format!("offer c{step} u{a} {}", 1 + dice.roll(40)),
                (_, 6..12) => format!("claim c{c} u{b}"),
                (_, 12) => format!("dispute c{c} u{a}"),
                (_, 13) => format!("refute c{c} u{}", 3 + a % 2),
                (_, 14) => format!("clear c{c} u{}", 3 + a % 2),
                (_, 15) => "season".into(),
                _ => "day".into(),
            };
            if line == "day" || line == "season" {
                let failures = fail_everywhere(&mut tried, &line, 1, look);
                *if line == "day" { &mut days } else { &mut seasons } += failures;
                several += u64::from(failures > 1);
                if look {
                    saved(&mut plain);
                }
                plain.add(0, &line).unwrap();
                assert!(saved(&mut tried) == saved(&mut plain), "{step} {line}");
            } else {
                assert_eq!(tried.add(0, &line), plain.add(0, &line), "{line}");
            }
        }
        [days, seasons, several]
    });
    assert!(days > 200 && seasons > 50 && several > 50, "{days} {seasons} {several}");
}

#[test]
fn a_season_only_expires_new_grants_and_returns_the_earned_part_once() {
    let mut l = run("deposit ann 100\noffer saved ann 10 bob\nseason\ngrant ann 4\noffer mixed ann 10 bob");
    crate::ledger::FAIL_ARCHIVE.set(1);
    assert!(add(&mut l, "season").is_err());
    assert_eq!(has(&l, "ann"), (0, 84));
    assert_eq!(l.expired.free, 0);
    for _ in 0..2 {
        add(&mut l, "season").unwrap();
        assert_eq!(l.expired.free, 4);
        assert_eq!(has(&l, "ann"), (0, 90));
        assert_eq!(l.find("mixed").unwrap().phase, Phase::Cancelled);
        assert_eq!(l.find("saved").unwrap().phase, Phase::Offered);
        assert_eq!(l.list("offers", "").count(), 1);
    }
    add(&mut l, "grant bob 12").unwrap();
    add(&mut l, "season").unwrap();
    assert_eq!(l.expired.free, 16);
    assert_eq!(has(&l, "bob"), (0, 0));
    assert_eq!(ask(&l, "audit", "")["adds_up"], true);
}

#[test]
fn dense_payments_match_replay_across_the_cutoff_and_preserve_other_claims() {
    use crate::ledger::FAIL_ARCHIVE;
    for (n, disputed) in [(1023, false), (1024, false), (1025, false), (1025, true)] {
        let mut text = settlement_input(n, "day", 0);
        text += "deposit ann 100000\ndeposit bob 100000\ndeposit dan 100000\noffer c10x ann 10 bob\nclaim c10x bob\noffer c0.p ann 10\noffer z ann 10\n";
        if disputed {
            text += "dispute c0 dan\n";
        }
        let replay = |text: &str| {
            let mut l = ledger();
            for line in text.lines() {
                l.add(0, line).unwrap();
            }
            l
        };
        let mut indexed = replay(&text);
        indexed.settle();
        drop(indexed.parts());
        let before = indexed.claims();
        FAIL_ARCHIVE.set(n - usize::from(disputed));
        assert!(indexed.add(0, "day").unwrap_err().contains("injected archive error"));
        assert_eq!(indexed.claims(), before);
        assert_eq!(indexed.day, WINDOW - 1);
        add(&mut indexed, "day").unwrap();
        let mut reference = replay(&text);
        drop(reference.parts());
        FAIL_ARCHIVE.set(n - usize::from(disputed));
        assert!(reference.add(0, "day").unwrap_err().contains("injected archive error"));
        assert_eq!(reference.day, WINDOW - 1);
        assert_eq!(reference.claims(), before);
        reference.add(0, "day").unwrap();
        assert!(indexed.list("due", "").eq(reference.list("due", "")));
        reference.settle();
        assert_eq!(indexed.claims(), reference.claims());
        assert_eq!(all(indexed.places()), all(reference.places()));
        assert_eq!(ask(&indexed, "audit", ""), ask(&reference, "audit", ""));
        for list in ["due", "offers", "work", "of bob", "of ann", "mine ann", "disputes", "in dan"] {
            assert!(indexed.list(list, "").eq(reference.list(list, "")), "{list} {n}");
        }
        assert_eq!(indexed.find("c10x").unwrap().phase, Phase::Open);
        assert_eq!(indexed.find("c0.p").unwrap().phase, Phase::Offered);
    }
}

#[test]
fn dense_deadlines_match_sparse_lookups_with_disputes_and_mixed_balances() {
    use crate::ledger::FAIL_ARCHIVE;
    let mut text = String::from(
        "grant payer 103\ndeposit payer 50000\ngrant maker 77\ndeposit maker 100000\ndeposit rival 1000\n",
    );
    for (id, who) in [("self", "payer"), ("outside", "rival")] {
        text += &format!("offer {id} payer 21 maker\nclaim {id} maker\ndispute {id} {who}\n");
    }
    text += &"day\n".repeat((JUDGE_WINDOW - WINDOW) as usize);
    for i in 0..1024 {
        text += &format!("offer task.{i} payer 21 maker\nclaim task.{i} maker\n");
    }
    text += &"day\n".repeat(WINDOW as usize - 1);
    let mut dense = run(&text);
    text += "deposit other 50000\n";
    for i in 0..1100 {
        text += &format!("offer waiting{i} other 10\n");
    }
    let mut sparse = run(&text);
    for l in [&mut dense, &mut sparse] {
        drop(l.parts());
        let before = all(l.places());
        FAIL_ARCHIVE.set(1025);
        assert!(l.add(0, "day").unwrap_err().contains("injected archive error"));
        assert_eq!(all(l.places()), before);
        assert_eq!(l.day, JUDGE_WINDOW - 1);
        add(l, "day").unwrap();
        assert_eq!(l.find("self").unwrap().phase, Phase::Lapsed);
        assert_eq!(l.find("outside").unwrap().phase, Phase::Open);
        assert_eq!(l.list("due", "").count(), 1);
        assert_eq!(ask(l, "audit", "")["adds_up"], true);
    }
    for who in ["maker", "payer", "rival"] {
        assert_eq!(has(&dense, who), has(&sparse, who));
    }
    assert_eq!(dense.fees, sparse.fees);
    assert_eq!(dense.usage("payer"), sparse.usage("payer"));
    for i in 0..1024 {
        let id = format!("task.{i}");
        assert_eq!(dense.find(&id), sparse.find(&id));
        assert_eq!(dense.find(&id).unwrap().phase, Phase::Paid);
    }
}

#[test]
fn a_fully_paid_batch_releases_mixed_bonds_once_and_accepts_new_work() {
    use crate::ledger::FAIL_ARCHIVE;
    let n = 1024;
    let reward = 21;
    let bond = reward * BOND_MULTIPLE;
    let mut l = run(&format!("grant p 8\ndeposit p {}\ngrant m 19\ndeposit m {}", n * reward - 8, n * bond - 19));
    for i in 0..n {
        add(&mut l, &format!("offer job{i} p {reward} m")).unwrap();
        add(&mut l, &format!("claim job{i} m")).unwrap();
    }
    for _ in 1..WINDOW {
        add(&mut l, "day").unwrap();
    }
    drop(l.parts());
    FAIL_ARCHIVE.set(n as usize);
    assert!(l.add(0, "day").is_err());
    assert_eq!(l.list("due", "").count(), n as usize);
    assert_eq!(has(&l, "m"), (0, 0));
    assert_eq!(l.fees, Purse::default());
    add(&mut l, "day").unwrap();
    let free = 19 + 8 - fee(reward);
    let maker = (free, n * (reward + bond - fee(reward)) - free);
    assert_eq!(has(&l, "m"), maker);
    assert_eq!(l.fees, Purse { free: fee(reward), earned: (n - 1) * fee(reward) });
    assert_eq!(l.find("job0").unwrap().payout(), Some(Purse { free: 8 - fee(reward), earned: 13 }));
    for list in ["due", "of p", "of m", "mine p", "offers"] {
        assert_eq!(l.list(list, "").count(), 0);
    }
    drop(l.parts());
    add(&mut l, "day").unwrap();
    assert_eq!(has(&l, "m"), maker);
    for line in ["deposit p 21", "offer again p 21 m", "claim again m"] {
        add(&mut l, line).unwrap();
    }
    assert_eq!(l.list("due", "").next().unwrap().1, "again");
    assert_eq!(ask(&l, "audit", "")["adds_up"], true);
}

#[test]
fn staged_payments_keep_full_receipts_and_dont_count_expired_rewards() {
    use crate::ledger::FAIL_ARCHIVE;
    let mut l = run(
        "grant p 10\ndeposit p 100\ndeposit m 500\noffer old.a p 10 m\nclaim old.a m 61\nseason\noffer new.b p 21 m\nclaim new.b m 62\ndispute new.b dan\nclear new.b carl",
    );
    let (watch, _) = l.watch_prefixed_phases("", &["old.a", "new.b", "old.a"], "before");
    for _ in 1..WINDOW {
        add(&mut l, "day").unwrap();
    }
    let before = all(l.places());
    FAIL_ARCHIVE.set(2);
    assert!(l.add(0, "day").unwrap_err().contains("injected archive error"));
    assert_eq!(before, all(l.places()));
    assert_eq!(l.phase_changes(&watch, "failed").unwrap().1.len(), 0);
    assert_eq!(l.usage("p")["paid_jobs"], 0);
    add(&mut l, "day").unwrap();
    assert_eq!(l.phase_changes(&watch, "after").unwrap().1["paid"], [0, 1, 2]);
    drop(l.parts());
    let receipt = l.find("new.b").unwrap();
    assert_eq!(receipt.judged_by, "carl");
    assert_eq!(receipt.disputed_by, "dan");
    assert_eq!(receipt.content, Some(0));
    assert_eq!(receipt.payout(), Some(Purse { free: 0, earned: 21 - fee(21) }));
    assert_eq!(l.find("old.a").unwrap().payout(), Some(Purse::default()));
    assert_eq!(l.usage("p"), json!({"payer":"p","day":WINDOW,"paid_jobs":1,"gross_rewards":21,"last_paid_day":WINDOW}));
    assert_eq!(ask(&l, "audit", "")["adds_up"], true);
}
