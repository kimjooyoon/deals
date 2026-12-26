use super::*;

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
