use super::*;

#[test]
fn phase_watch_coalesces_transitions_and_preserves_duplicate_positions() {
    let mut l = run("deposit ann 1000\ndeposit bob 1000\noffer a ann 10 bob\nclaim a bob");
    let (token, phases) = l.watch_prefixed_phases("", &["b", "a", "b", "ab", "a"], "initial");
    assert_eq!(phases, [None, Some("open"), None, None, Some("open")]);
    for line in ["dispute a dan", "clear a carl", "offer b ann 10", "claim b bob", "pay ann bob 10 other"] {
        add(&mut l, line).unwrap();
    }
    assert!(l.phase_changes("wrong", "second").is_none());
    let (next, changes) = l.phase_changes(&token, "second").unwrap();
    assert_eq!(json!(changes), json!({"open":[0,2]}));
    assert_ne!(token, next);
    assert!(l.phase_changes(&token, "second").is_none());
    assert_eq!(l.phase_changes(&next, "second").unwrap(), (next.clone(), Default::default()));
    for _ in 0..WINDOW {
        add(&mut l, "day").unwrap();
    }
    let (last, changes) = l.phase_changes(&next, "third").unwrap();
    assert_eq!(json!(changes), json!({"paid":[0,1,2,4]}));
    l.watch_prefixed_phases("", &["b"], "third");
    assert!(l.phase_changes(&last, "third").is_none());
}

#[test]
fn phase_watch_survives_failed_bulk_settlement_without_partial_updates() {
    let mut l = run(&settlement_input(1024, "day", 0));
    let (token, _) = l.watch_prefixed_phases("", &["c1023", "c0", "unknown"], "before");
    crate::ledger::FAIL_ARCHIVE.set(1024);
    assert!(l.add(0, "day").is_err());
    assert!(l.phase_changes(&token, "before").unwrap().1.is_empty());
    add(&mut l, "day").unwrap();
    assert_eq!(json!(l.phase_changes(&token, "after").unwrap().1), json!({"paid":[0,1]}));
}

#[test]
fn offer_changes_match_set_differences_through_settlement_and_season() {
    let mut l =
        run("grant eve 50\noffer free eve 20\ndeposit p 5000\ndeposit m 5000\noffer old p 10\noffer assigned p 10 m");
    let proof = crate::hash(b"x");
    add(&mut l, &format!("offer original p 10 sha256-{proof}")).unwrap();
    let ids = |l: &Ledger| l.list("offers", "").map(|(_, id, _)| id).collect::<std::collections::BTreeSet<_>>();
    let mut prior = ids(&l);
    assert!(l.offer_changes(Some("missing"), "a").is_none());
    l.offer_changes(None, "a").unwrap();
    for batch in [
        format!(
            "offer transient p 10\ncancel transient p\nclaim old m\noffer keep p 20\nprove original m 78\noffer copy p 10 sha256-{proof}"
        ),
        "season\nreuse copy m original\ncancel assigned p\noffer new p 5".into(),
        "accept old p\nday".into(),
    ] {
        for line in batch.lines() {
            l.add(0, line).unwrap();
        }
        l.settle();
        assert!(add(&mut l, "cancel keep m").is_err());
        let now = ids(&l);
        assert!(l.offer_changes(Some("wrong"), "b").is_none());
        let delta = l.offer_changes(Some("a"), "b").unwrap();
        assert_eq!(delta, (now.difference(&prior).cloned().collect(), prior.difference(&now).cloned().collect()));
        assert!(l.offer_changes(Some("a"), "b").is_none());
        assert_eq!(l.offer_changes(Some("b"), "a").unwrap(), Default::default());
        prior = now;
    }
}

#[test]
fn overflow_discards_the_whole_offer_watch_and_allows_a_clean_restart() {
    let mut l = run("deposit p 1000000");
    l.offer_changes(None, "a").unwrap();
    for i in 0..1024 {
        l.add(0, &format!("offer a{i} p 10")).unwrap();
    }
    l.settle();
    assert_eq!(l.offer_changes(Some("a"), "b").unwrap().0.len(), 1024);
    for i in 0..1024 {
        l.add(0, &format!("cancel a{i} p")).unwrap();
    }
    l.add(0, "offer b p 10").unwrap();
    l.settle();
    assert!(l.offer_changes(Some("b"), "c").is_none());
    l.offer_changes(None, "c").unwrap();
    add(&mut l, "cancel b p").unwrap();
    assert_eq!(l.offer_changes(Some("c"), "d").unwrap().1.len(), 1);
}

#[test]
fn watch_counts_survive_switching_between_positions_and_totals() {
    let mut l = run("deposit ann 1000\ndeposit bob 1000\noffer r-a ann 10 bob\npay ann bob 5 r-old");
    let ids = ["a", "b", "a", "old", "b", "b"];
    let (initial, counts) = l.watch_phase_block("r-", &ids, "first", 1, None).unwrap();
    assert_eq!(json!(counts), json!({"missing":3,"offered":2,"given":1}));
    for line in ["offer r-b ann 10", "claim r-b bob", "claim r-a bob", "dispute r-b dan", "clear r-b carl"] {
        add(&mut l, line).unwrap();
    }
    assert!(l.phase_counts("wrong", "second").is_none());
    let (next, counts) = l.phase_counts(&initial, "second").unwrap();
    assert_eq!(json!(counts), json!({"open":5,"given":1}));
    assert!(l.phase_changes(&initial, "second").is_none());
    assert_eq!(l.phase_counts(&next, "second").unwrap(), (next.clone(), counts));
    add(&mut l, "accept r-a ann").unwrap();
    let (third, changes) = l.phase_changes(&next, "third").unwrap();
    assert_eq!(json!(changes), json!({"paid":[0,2]}));
    assert_eq!(json!(l.phase_counts(&third, "third").unwrap().1), json!({"open":3,"paid":2,"given":1}));
    for _ in 0..WINDOW {
        add(&mut l, "day").unwrap();
    }
    let (last, counts) = l.phase_counts(&third, "last").unwrap();
    assert_eq!(json!(counts), json!({"paid":5,"given":1}));
    assert!(l.phase_changes(&last, "last").unwrap().1.is_empty());
}

#[test]
fn activity_watch_tracks_paid_receipts_and_net_balances_independently() {
    let mut l = run("deposit m 500\noffer a dan 20 m\nclaim a m");
    let (token, mut rows) = l.watch_activity(&["dan", "unknown", "m", "dan"], "start");
    for line in ["offer b dan 10", "cancel b dan", "deposit other 40"] {
        add(&mut l, line).unwrap();
    }
    assert_eq!(l.activity_changes(&token, "cancel"), Some((token.clone(), vec![])));
    for _ in 0..WINDOW {
        add(&mut l, "day").unwrap();
    }
    assert!(l.activity_changes("wrong", "end").is_none());
    let (next, changes) = l.activity_changes(&token, "end").unwrap();
    assert_eq!(changes.iter().map(|v| v.0).collect::<Vec<_>>(), [0, 2, 3]);
    for (i, row) in changes {
        rows[i] = row;
    }
    assert_eq!(rows[0], (1, 20, Some(WINDOW), 0, 980));
    assert_eq!(rows[2], l.activity("m"));
    assert_eq!(rows[0], rows[3]);
    assert!(l.activity_changes(&token, "end").is_none());
    assert!(l.activity_changes(&next, "end").unwrap().1.is_empty());
    l.watch_activity(&["m"], "end");
    assert!(l.activity_changes(&next, "end").is_none());
}

#[test]
fn activity_watch_expands_reordered_and_repeated_payers_once_per_position() {
    for (block, copies) in [
        (vec![], 1),
        (vec!["하나"], 1000),
        (vec!["z", "가", "a", "가", "나다", "z", "aa", "0"], 125),
        (vec!["xyz1", "abc2", "xyz1", "abc1", "xyz2"], 199),
        (vec!["가나", "가다", "다나", "다나", "가나", "가다", "다나"], 1),
    ] {
        let payers = block.repeat(copies);
        let mut l = ledger();
        for line in ["deposit z 11", "grant 가 10", "deposit abc2 2"] {
            add(&mut l, line).unwrap();
        }
        let (mut token, mut rows) = l.watch_activity(&payers, "start");
        let all = |l: &Ledger| payers.iter().map(|p| l.activity(p)).collect::<Vec<_>>();
        assert_eq!(rows, all(&l));
        for (i, events) in [
            "deposit a 12\ndeposit 가 1\ndeposit 가 2\ndeposit 하나 1\ndeposit xyz1 1\ndeposit 다나 1",
            "season\ndeposit 0 1\ndeposit aa 1\ndeposit 나다 1\ndeposit xyz2 2\ndeposit 가나 2",
            "deposit xyz1 4\ndeposit abc1 1\ndeposit 하나 3\ndeposit 가다 4\ndeposit z 2",
            "deposit absent 10",
        ]
        .iter()
        .enumerate()
        {
            for line in events.lines() {
                add(&mut l, line).unwrap();
            }
            let expected = all(&l);
            let delta =
                expected.iter().enumerate().filter(|(i, v)| rows[*i] != **v).map(|(i, &v)| (i, v)).collect::<Vec<_>>();
            let (next, changes) = l.activity_changes(&token, &i.to_string()).unwrap();
            assert_eq!(changes, delta);
            assert_eq!(next == token, changes.is_empty());
            assert!(l.activity_changes(&next, "again").unwrap().1.is_empty());
            token = next;
            rows = expected;
        }
    }
}
