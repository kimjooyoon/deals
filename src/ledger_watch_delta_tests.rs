use super::*;

#[test]
fn watch_retry_reuses_only_a_clean_matching_baseline() {
    use lines::Document;
    let mut l = Ledger::default();
    l.add(0, "deposit p 50000").unwrap();
    let names: Vec<_> = (0..259).map(|i| format!("q{i:x}x")).collect();
    let ids: Vec<_> = names.iter().map(String::as_str).collect();
    let (token, counts) = l.watch_phase_block("job-", &ids, "r", 1, None).unwrap();
    let ptr = || l.watch.lock().unwrap().as_ref().unwrap().names.as_ptr();
    let original = ptr();
    let full: Vec<_> = ids.iter().map(|id| format!("job-{id}")).collect();
    let keys: Vec<_> = full.iter().map(String::as_str).collect();
    assert_eq!(l.watch_phase_block("", &keys, "r", 1, None).unwrap(), (token.clone(), counts));
    assert_eq!(ptr(), original);
    l.add(0, "offer job-q0x p 10").unwrap();
    assert_eq!(l.watch_phase_block("job-", &ids, "r", 1, None).unwrap().1["offered"], 1);
    assert!(l.phase_changes(&token, "same").unwrap().1.is_empty());
    l.add(0, "cancel job-q0x p").unwrap();
    let (changed, delta) = l.phase_changes(&token, "c").unwrap();
    assert_eq!(delta["cancelled"], [0]);
    assert_ne!(changed, token);
    let (again, counts) = l.watch_phase_block("", &keys, "r", 1, None).unwrap();
    assert_eq!(again, token);
    assert_eq!(counts["cancelled"], 1);
    let mut labels = Vec::new();
    l.watch_phase_block("job-", &ids, "r", 1, Some(&mut labels)).unwrap();
    assert_eq!(labels[0], Some("cancelled"));
    assert_eq!(labels.len(), ids.len());
    let (t, _) = l.watch_phase_block("", &["a", "b"], "x", 1, None).unwrap();
    let (u, c) = l.watch_phase_block("", &["b"], "x\x01\0\0\0\0\0\0\0a", 1, None).unwrap();
    assert_eq!(t, u);
    assert_eq!(c["missing"], 1);
}

#[test]
fn watch_delta_keeps_one_block_and_one_consistent_set_of_counts() {
    use lines::Document;
    let mut ledger = Ledger::default();
    ledger.add(0, "deposit p 10000").unwrap();
    ledger.add(0, "offer b p 10").unwrap();
    let ids = ["b", "a", "a", "none"].repeat(8192);
    let (token, _) = ledger.watch_phase_block("", &ids, "r", 1, None).unwrap();
    ledger.add(0, "offer a p 10").unwrap();
    ledger.add(0, "cancel b p").unwrap();
    assert!(ledger.phase_delta("stale", "x", true).is_none());
    let mut delta = ledger.phase_delta(&token, "next", true).unwrap();
    assert_eq!((delta.width, delta.copies), (4, 8192));
    assert_eq!(delta.changes["offered"], [1, 2]);
    assert_eq!(delta.changes["cancelled"], [0]);
    assert_eq!(
        delta.counts.as_ref().unwrap(),
        &BTreeMap::from([("missing", 8192), ("offered", 16384), ("cancelled", 8192)])
    );
    assert!(ledger.phase_counts(&token, "stale").is_none());
    assert_eq!(ledger.phase_counts(&delta.watch, "same").unwrap().1, *delta.counts.as_ref().unwrap());
    delta.expand();
    delta.expand();
    assert_eq!((delta.width, delta.copies), (32768, 1));
    assert!(delta.changes["offered"].iter().copied().eq((0..32768).filter(|i| matches!(i % 4, 1 | 2))));
    assert!(delta.changes["cancelled"].iter().copied().eq((0..32768).step_by(4)));
    let empty = ledger.phase_delta(&delta.watch, "same", false).unwrap();
    assert!(empty.changes.is_empty() && empty.counts.is_none());
}

#[test]
fn watch_distinct_changes_keep_first_positions_and_full_counts_across_modes() {
    use lines::Document;
    for width in [4, 127, 128, 129, 1024, 32768] {
        let mut l = Ledger::default();
        l.add(0, "deposit p 50000").unwrap();
        l.add(0, "pay p m 10 old").unwrap();
        let mut ids = vec!["b"; width];
        ids[0] = "old";
        ids[2] = "a";
        ids[width - 1] = "a";
        let copies = 32768 / width;
        let (token, _) = l.watch_phase_block("", &ids, "start", copies, None).unwrap();
        l.add(0, "offer a p 10").unwrap();
        l.add(0, "offer b p 10").unwrap();
        assert!(l.distinct_phase_delta("bad", "bad", true).is_none());
        let mut delta = l.distinct_phase_delta(&token, "added", true).unwrap();
        delta.expand();
        assert_eq!((delta.width, delta.copies), (width * copies, 1));
        assert_eq!(delta.changes["offered"], [1, 2]);
        assert_eq!(delta.counts.unwrap()["offered"], (width - 1) * copies);
        assert!(l.phase_delta(&token, "old", false).is_none());
        let same = l.distinct_phase_delta(&delta.watch, "same", false).unwrap();
        assert!(same.changes.is_empty() && same.counts.is_none());
        l.add(0, "cancel a p").unwrap();
        let (_, all) = l.phase_changes(&same.watch, "cancelled").unwrap();
        assert!(all["cancelled"].iter().copied().eq((0..width * copies).filter(|i| ids[i % width] == "a")));
    }
}

#[test]
fn watch_by_id_resolves_slots_literals_and_decimal_permutations() {
    use lines::Document;
    for mode in 0..6 {
        let mut l = Ledger::default();
        l.add(0, "deposit p 50000").unwrap();
        let names: Vec<_> = (0..if mode == 0 { 7 } else { 257 })
            .map(|i| match mode {
                0 | 1 => format!("중{}끝", i % 5),
                2 => format!("단어{}끝", "x".repeat(i % 15 + 1)),
                3 => format!("k{:03}원", (i * 31) % 257),
                4 => format!("k{:03}원", 1024 - i * 2),
                _ => format!("k{:02}원", 90 + i * 3),
            })
            .collect();
        let keys: Vec<_> = names.iter().map(String::as_str).collect();
        let (token, _) = l.watch_phase_block("job-", &keys, "start", 3, None).unwrap();
        let mut expected = BTreeSet::new();
        for key in keys.iter().step_by(3) {
            let id = format!("job-{key}");
            if expected.insert(id.clone()) {
                l.add(0, &format!("offer {id} p 10")).unwrap();
            }
        }
        assert!(l.phase_id_delta("stale", "x", true).is_none());
        let delta = l.phase_id_delta(&token, "next", true).unwrap();
        assert_eq!(
            delta.counts.unwrap()["offered"],
            3 * keys.iter().filter(|k| expected.contains(&format!("job-{k}"))).count()
        );
        assert_eq!(delta.changes["offered"], expected.into_iter().collect::<Vec<_>>());
        assert!(l.phase_delta(&token, "stale", false).is_none());
        let empty = l.phase_id_delta(&delta.watch, "same", false).unwrap();
        assert!(empty.changes.is_empty() && empty.counts.is_none());
        l.add(0, &format!("cancel job-{} p", keys[0])).unwrap();
        let (_, all) = l.phase_changes(&empty.watch, "end").unwrap();
        assert_eq!(
            all["cancelled"],
            (0..keys.len() * 3).filter(|i| keys[i % keys.len()] == keys[0]).collect::<Vec<_>>()
        );
    }
}

#[test]
fn watch_packed_id_groups_recover_original_names_for_permutations_and_literals() {
    use lines::Document;
    for mode in 0..6 {
        let mut ledger = Ledger::default();
        ledger.add(0, "deposit p 50000").unwrap();
        let names: Vec<_> = (0..257)
            .map(|i| match mode {
                0 => format!("k{:02}", 90 + i * 3),
                1 => format!("k{:03}", (i * 31) % 257),
                2 => format!("k{:03}", 600 - i * 2),
                3 => format!("k{:03}원", i),
                4 => format!("k{:03}", i % 11),
                _ => format!("k{}", 999999950_i64 + i),
            })
            .collect();
        let keys: Vec<_> = names.iter().map(String::as_str).collect();
        let (token, _) = ledger.watch_phase_block("주문-", &keys, "r", 2, None).unwrap();
        let mut expected = BTreeMap::<_, BTreeSet<_>>::new();
        for (i, k) in keys.iter().take(if mode == 4 { 11 } else { 257 }).enumerate().step_by(2) {
            let id = format!("주문-{k}");
            ledger.add(0, &format!("offer {id} p 10")).unwrap();
            let label = if i % 4 == 0 {
                ledger.add(0, &format!("cancel {id} p")).unwrap();
                "cancelled"
            } else {
                "offered"
            };
            expected.entry(label).or_default().insert(id);
        }
        assert!(ledger.packed_phase_ids("bad", "x", true).is_none());
        let result = ledger.packed_phase_ids(&token, "n", true).unwrap();
        assert_eq!(result.counts.unwrap().values().sum::<usize>(), 514);
        assert_eq!(result.changes.len(), expected.len());
        for (label, group) in result.changes {
            let ids: Vec<_> = match group {
                PhaseIds::Numbers { prefix, first, step, ranks } => {
                    assert!(mode < 2);
                    ranks
                        .into_iter()
                        .map(|rank| {
                            format!(
                                "{prefix}{:0width$}",
                                first.parse::<i64>().unwrap() + step * rank as i64,
                                width = first.len()
                            )
                        })
                        .collect()
                }
                PhaseIds::Names { prefix, tails } => tails.into_iter().map(|tail| prefix.clone() + &tail).collect(),
            };
            assert_eq!(ids.len(), expected[label].len());
            assert_eq!(ids.into_iter().collect::<BTreeSet<_>>(), expected[label]);
        }
        assert!(ledger.phase_id_delta(&result.watch, "n", false).unwrap().changes.is_empty());
    }
}

#[test]
fn watch_sparse_numbers_preserve_tokens_positions_and_packed_ranks() {
    use lines::Document;
    for values in [vec![8, 10, 12], vec![8, 11, 200, 999999999], (0..32768).map(|i| i * 2 + i % 2).collect()] {
        let mut ledger = Ledger::default();
        ledger.add(0, "deposit p 5000").unwrap();
        let copies = 32768 / values.len();
        let names: Vec<_> = values.iter().map(|i| format!("집-{i:02}")).collect();
        let keys: Vec<_> = names.iter().map(String::as_str).collect();
        let expected = ledger.watch_phase_block("", &keys, "r", copies, None).unwrap();
        let mut baseline = Vec::new();
        let actual = ledger.watch_sparse_phases("집-", 2, values.clone(), "r", copies, |x| baseline.push(x)).unwrap();
        assert_eq!(actual, expected);
        assert_eq!(baseline, vec![None; keys.len()]);
        for bad in [vec![], vec![1, 1], vec![2, 1], vec![0, 1000000000]] {
            assert!(ledger.watch_sparse_phases("집-", 2, bad, "r", 1, |_| panic!()).is_none());
        }
        ledger.add(0, "offer 집-09 p 10").unwrap();
        ledger.add(0, &format!("offer {} p 10", keys[1])).unwrap();
        ledger.add(0, &format!("offer {} p 10", keys.last().unwrap())).unwrap();
        let delta = ledger.packed_phase_ids(&actual.0, "s", true).unwrap();
        assert_eq!(delta.counts.unwrap()["offered"], 2 * copies);
        let PhaseIds::Numbers { first, step, ranks, .. } = &delta.changes["offered"] else { panic!() };
        assert_eq!(
            ranks.iter().map(|i| first.parse::<i64>().unwrap() + step * (*i as i64)).collect::<Vec<_>>(),
            [values[1] as i64, *values.last().unwrap() as i64]
        );
        ledger.add(0, &format!("cancel {} p", keys[1])).unwrap();
        let (_, changes) = ledger.phase_changes(&delta.watch, "t").unwrap();
        assert_eq!(changes["cancelled"], (0..copies).map(|i| i * keys.len() + 1).collect::<Vec<_>>());
    }
}

#[test]
fn phase_alerts_are_repeatable_and_inspect_only_net_changes() {
    let mut l = Ledger::default();
    assert_eq!(l.phase_alerts(), [None; 256]);
    let (a, _) = l.watch_prefixed_phases("", &["j001", "j002", "j001"], "a");
    l.select_watches(255, false);
    let (b, _) = l.watch_numbered_phases("j", 3, (0..512).step_by(1), "a", 1, |_| {}).unwrap();
    l.select_watches(7, false);
    let (c, _) = l.watch_prefixed_phases("", &["other"], "a");
    for i in 0..256 {
        l.record_phase(&format!("j{i:03}"), Phase::Offered, false);
    }
    let mut expected = [None; 256];
    expected[0] = Some(true);
    expected[255] = Some(true);
    expected[7] = Some(false);
    assert_eq!(l.phase_alerts(), expected);
    assert_eq!(l.phase_alerts(), expected);
    l.select_watches(0, false);
    let (a, edits) = l.phase_changes(&a, "b").unwrap();
    assert_eq!(edits["offered"], [0, 1, 2]);
    expected[0] = Some(false);
    assert_eq!(l.phase_alerts(), expected);
    l.select_watches(255, false);
    let (b, edits) = l.phase_changes(&b, "b").unwrap();
    assert_eq!(edits["offered"].len(), 256);
    expected[255] = Some(false);
    for i in 0..8 {
        let id = format!("j{i:03}");
        l.record_phase(&id, Phase::Open, false);
        assert_eq!(l.phase_alerts()[255], Some(true));
        l.record_phase(&id, Phase::Offered, false);
        assert_eq!(l.phase_alerts(), expected);
    }
    assert_eq!(l.phase_changes(&b, "c").unwrap().0, b);
    l.select_watches(0, false);
    assert_eq!(l.phase_changes(&a, "c").unwrap().0, a);
    l.select_watches(7, false);
    assert_eq!(l.phase_changes(&c, "c").unwrap().0, c);
    l.select_watches(255, true);
    assert_eq!(l.phase_alerts()[255], None);
}

#[test]
fn market_alerts_compare_net_activity_and_membership_without_moving_cursors() {
    use lines::Document;
    let mut l = Ledger::default();
    for line in ["deposit p 50000", "deposit m 100", "offer old p 10"] {
        l.add(0, line).unwrap();
    }
    let mut tokens = Vec::new();
    for i in [0, 255] {
        l.select_watches(i, true);
        tokens.push(l.watch_activity(&["p", "p", "m"], "start").0);
        l.offer_changes(None, "start").unwrap();
    }
    l.mark_activity("p");
    assert_eq!(l.activity_alerts()[0], Some(false));
    assert_eq!(l.activity_alerts()[255], Some(false));
    for line in ["offer short p 10", "claim short m", "accept short p"] {
        l.add(0, line).unwrap();
    }
    assert_eq!(l.offer_alerts()[0], Some((false, false)));
    assert_eq!(l.activity_alerts()[0], Some(true));
    l.add(0, "claim old m").unwrap();
    assert_eq!(l.offer_alerts()[255], Some((false, true)));
    l.add(0, "offer fresh p 10").unwrap();
    for _ in 0..2 {
        for i in [0, 255] {
            assert_eq!(l.offer_alerts()[i], Some((true, true)));
            assert_eq!(l.activity_alerts()[i], Some(true));
        }
    }
    assert!(l.offer_changes(Some("stale"), "now").is_none());
    assert!(l.activity_changes("stale", "now").is_none());
    for (slot, token) in [0, 255].into_iter().zip(tokens) {
        l.select_watches(slot, false);
        let (added, removed) = l.offer_changes(Some("start"), "now").unwrap();
        assert!(added.len() == 1 && added.contains("fresh"));
        assert!(removed.len() == 1 && removed.contains("old"));
        assert_eq!(l.activity_changes(&token, "now").unwrap().1.len(), 3);
        assert_eq!(l.activity_alerts()[slot as usize], Some(false));
        assert_eq!(l.offer_alerts()[slot as usize], Some((false, false)));
    }
    l.select_watches(0, true);
    assert_eq!(l.offer_alerts()[0], None);
    assert_eq!(l.activity_alerts()[0], None);
}

#[test]
fn watch_block_retains_only_input_labels_even_for_periodic_ids() {
    use lines::Document;
    let mut ledger = Ledger::default();
    ledger.add(0, "deposit p 100").unwrap();
    ledger.add(0, "offer 가-a p 10").unwrap();
    let mut labels = Vec::new();
    for width in [1, 2, 170, 171, 205] {
        let ids = ["a", "b"].repeat(width);
        for copies in [1, 7, 8, 13, 32768 / ids.len()] {
            let full = ids.repeat(copies);
            let (expected, expanded) = ledger.watch_prefixed_phases("가-", &full, "revision");
            let (token, counts) = ledger.watch_phase_block("가-", &ids, "revision", copies, Some(&mut labels)).unwrap();
            assert_eq!(token, expected);
            assert_eq!(labels.len(), ids.len());
            assert_eq!(labels.repeat(copies), expanded);
            assert_eq!(counts["offered"], width * copies);
            assert_eq!(counts["missing"], width * copies);
        }
    }
}
