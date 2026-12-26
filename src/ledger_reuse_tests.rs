use super::offer_watch::EXACT_HISTORY;
use super::*;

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
