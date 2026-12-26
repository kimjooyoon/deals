use super::watch_keys::watch_key;
use super::*;

#[test]
fn watch_skips_completed_names_but_preserves_input_offsets() {
    use lines::Document;
    let mut l = Ledger::default();
    for line in ["deposit p 100", "deposit m 100", "pay p m 10 archived", "offer a p 10 m"] {
        l.add(0, line).unwrap();
    }
    let ids = ["archived", "a", "미등록", "archived", "ab", "a", "archived", ""];
    let (token, _) = l.watch_prefixed_phases("", &ids, "initial");
    {
        let guard = l.watch.lock().unwrap();
        let watch = guard.as_ref().unwrap();
        assert_eq!(watch.names, "aab미등록");
        assert_eq!(watch.slots.len(), 4);
        assert_eq!(watch.order.len(), 5);
        let mut start = 0;
        for (j, slot) in watch.slots.iter().enumerate() {
            for &i in &watch.order[start..slot.through] {
                assert_eq!(watch.id(j), ids[i]);
            }
            start = slot.through;
        }
    }
    l.add(0, "claim a m").unwrap();
    l.add(0, "offer ab p 10").unwrap();
    let (_, changes) = l.phase_changes(&token, "other").unwrap();
    assert_eq!(changes["open"], [1, 5]);
    assert_eq!(changes["offered"], [4]);
}

#[test]
fn watch_checks_full_ids_with_shared_prefixes() {
    use lines::Document;
    let mut ledger = Ledger::default();
    ledger.add(0, "deposit p 100").unwrap();
    let ids = ["ab", "a", "abc", "ab"];
    let (token, _) = ledger.watch_prefixed_phases("", &ids, "start");
    ledger.add(0, "offer ab p 10").unwrap();
    let (next, changes) = ledger.phase_changes(&token, "offer").unwrap();
    assert_eq!(changes["offered"], [0, 3]);
    ledger.add(0, "cancel ab p").unwrap();
    let (_, changes) = ledger.phase_changes(&next, "cancel").unwrap();
    assert_eq!(changes["cancelled"], [0, 3]);
}

#[test]
fn prefixed_watch_keeps_suffixes_and_matches_full_watch_tokens() {
    use lines::Document;
    let mut ledger = Ledger::default();
    for line in ["deposit p 1000", "offer 건-a p 10", "pay p m 20 건-old"] {
        ledger.add(0, line).unwrap();
    }
    let full = ledger.watch_prefixed_phases("", &["건-a", "건-old", "건-나", "건-a"], "rev");
    let packed = ledger.watch_prefixed_phases("건-", &["a", "old", "나", "a"], "rev");
    assert_eq!(packed, full);
    assert_eq!(ledger.watch.lock().unwrap().as_ref().unwrap().names, "a나");
    for line in ["offer 나 p 20", "offer other-나 p 20", "cancel 건-a p", "offer 건-나 p 20"] {
        ledger.add(0, line).unwrap();
    }
    let (_, changes) = ledger.phase_changes(&packed.0, "next").unwrap();
    assert_eq!(changes.len(), 2);
    assert_eq!(changes[ledger.find("건-a").unwrap().phase_name()], [0, 3]);
    assert_eq!(changes[ledger.find("건-나").unwrap().phase_name()], [2]);
}

#[test]
fn watch_stores_one_state_per_live_id_and_replays_every_position() {
    use lines::Document;
    let mut ledger = Ledger::default();
    ledger.add(0, "deposit p 100").unwrap();
    ledger.add(0, "pay p m 10 archived").unwrap();
    let ids = ["xz", "archived", "x", "xx"].repeat(8192);
    let (token, counts) = ledger.watch_phase_block("", &ids, "start", 1, None).unwrap();
    assert_eq!(counts["missing"], 24576);
    {
        let guard = ledger.watch.lock().unwrap();
        let watch = guard.as_ref().unwrap();
        assert_eq!(watch.slots.len(), 3);
        assert_eq!(watch.names.len(), 5);
        assert_eq!((watch.order.len(), watch.width, watch.copies), (3, 4, 8192));
    }
    ledger.add(0, "offer xx p 10").unwrap();
    let (token, counts) = ledger.phase_counts(&token, "offered").unwrap();
    assert_eq!(counts["offered"], 8192);
    ledger.add(0, "cancel xx p").unwrap();
    let (_, changes) = ledger.phase_changes(&token, "closed").unwrap();
    assert!(changes["cancelled"].iter().copied().eq((3..ids.len()).step_by(4)));
}

#[test]
fn watch_identity_order_is_lazy_and_preserves_archived_gaps() {
    use lines::Document;
    for archived in [None, Some("a"), Some("b"), Some("d")] {
        let mut ledger = Ledger::default();
        ledger.add(0, "deposit p 100").unwrap();
        if let Some(id) = archived {
            ledger.add(0, &format!("pay p m 10 {id}")).unwrap();
        }
        let ids = ["a", "a", "b", "c", "c", "d"];
        let (token, phases) = ledger.watch_prefixed_phases("", &ids, "base");
        let expected: Vec<_> =
            ids.iter().enumerate().filter_map(|(i, &id)| (Some(id) != archived).then_some(i)).collect();
        assert_eq!(phases.iter().filter(|v| v.is_none()).count(), expected.len());
        {
            let guard = ledger.watch.lock().unwrap();
            let order = &guard.as_ref().unwrap().order;
            if matches!(archived, Some("a" | "b")) {
                assert_eq!(order, &expected);
            } else {
                assert_eq!(order.capacity(), 0);
            }
        }
        for id in ["d", "c", "b", "a"] {
            if Some(id) != archived {
                ledger.add(0, &format!("offer {id} p 10")).unwrap();
            }
        }
        assert_eq!(ledger.phase_changes(&token, "next").unwrap().1["offered"], expected);
    }
}

#[test]
fn watch_sorts_equal_leading_bytes_and_partial_utf8_by_full_id() {
    use lines::Document;
    let ids = ["한나", "한가", "한나", "가가", "한마", "하나"];
    let mut ledger = Ledger::default();
    ledger.add(0, "deposit p 100").unwrap();
    let (token, _) = ledger.watch_phase_block("job-", &ids, "base", 1, None).unwrap();
    ledger.add(0, "offer job-한나 p 10").unwrap();
    ledger.add(0, "offer job-한라 p 10").unwrap();
    let (token, changes) = ledger.phase_changes(&token, "next").unwrap();
    assert_eq!(changes["offered"], [0, 2]);
    ledger.add(0, "offer job-한가 p 10").unwrap();
    let counts = ledger.phase_counts(&token, "end").unwrap().1;
    assert_eq!((counts["missing"], counts["offered"]), (3, 3));
}

#[test]
fn watch_permutations_match_full_keys_for_mixed_width_and_colliding_ids() {
    let pool = ["aaaa20", "aaaa10", "zzzz00", "aaaa11", "한글", "한강", "", "a", "z9"];
    for width in [6, pool.len()] {
        for len in [0, 1, 2, 31, 255, 32768] {
            let ids: Vec<_> = (0..len).map(|i| pool[(i * 17 + i / 7) % width]).collect();
            let mut order = watch_order(&ids);
            if order.is_empty() {
                order.extend(0..len);
            }
            assert!(order.is_sorted_by(|&a, &b| watch_key(ids[a]) <= watch_key(ids[b])));
            order.sort_unstable();
            assert!(order.into_iter().eq(0..len));
        }
    }
}

#[test]
fn exact_watch_period_matches_exhaustive_binary_sequences() {
    assert_eq!(watch_period(&[]), 0);
    for n in 1..=13 {
        for bits in 0..1 << n {
            let ids: Vec<_> = (0..n).map(|i| if bits & (1 << i) == 0 { "a" } else { "b" }).collect();
            let expected = (1..=n).find(|&k| n % k == 0 && ids.chunks(k).all(|part| part == &ids[..k])).unwrap();
            assert_eq!(watch_period(&ids), expected);
        }
    }
}

#[test]
fn repeated_watch_preserves_tokens_phases_and_cursor_on_rejection() {
    use lines::Document;
    use sha2::{Digest, Sha256};
    let mut l = Ledger::default();
    l.add(0, "deposit p 100").unwrap();
    l.add(0, "pay p m 10 j-z").unwrap();
    for n in [1, 7, 101, 8192] {
        let ids = ["나", "a", "z", "나"];
        let mut hash = Sha256::new();
        hash.update("rev");
        for id in ids.repeat(n) {
            let full = format!("j-{id}");
            hash.update((full.len() as u64).to_le_bytes());
            hash.update(full);
        }
        let mut phases = vec![Some("old")];
        let (token, counts) = l.watch_phase_block("j-", &ids, "rev", n, Some(&mut phases)).unwrap();
        assert_eq!(token, lines::to_hex(&hash.finalize()));
        assert_eq!(phases, [None, None, Some("given"), None]);
        assert_eq!(counts["missing"], 3 * n);
        for invalid in [0, 8193, usize::MAX] {
            assert!(l.watch_phase_block("j-", &ids, "other", invalid, Some(&mut phases)).is_none());
            assert_eq!(phases.len(), 4);
            assert_eq!(l.phase_counts(&token, "rev").unwrap().1, counts);
        }
    }
}

#[test]
fn watch_permutations_map_growth_and_padding_without_aliases() {
    for (first, width) in [(77, 2), (1, 5), (i64::MAX - 256, 1)] {
        let names: Vec<_> = (0..257).map(|i| format!("일-{:0width$}", first + (i * 97) % 257)).collect();
        let mut keys: Vec<_> = names.iter().map(String::as_str).collect();
        let range = WatchRange::detect(&keys).unwrap();
        assert!(matches!(&range.index,DecimalIndex::Permutation(p) if p.len()==keys.len()));
        for (i, key) in keys.iter().enumerate() {
            assert_eq!(range.position(key), Some(i));
        }
        for id in [
            "일-000001",
            "일-00000",
            "일-9223372036854775808",
            "일-+77",
            "일-9x",
            "일-１２",
            "일-077",
            "일-334",
            "일-76",
        ] {
            assert_eq!(range.position(id), keys.iter().position(|x| *x == id));
        }
        for bad in [keys[0], "일--1", "일-9223372036854775808", "일-00000000000002", "일-1x", "일-"] {
            keys[100] = bad;
            assert!(WatchRange::detect(&keys).is_none());
        }
    }
}

#[test]
fn watch_permutations_preserve_input_positions_across_repeats_and_cancellations() {
    use lines::Document;
    let mut ledger = Ledger::default();
    ledger.add(0, "deposit p 100000").unwrap();
    let names: Vec<_> = (0..513).map(|i| format!("{:04}", (i * 121) % 513)).collect();
    let keys: Vec<_> = names.iter().map(String::as_str).collect();
    let mut labels = Vec::new();
    let (mut token, _) = ledger.watch_phase_block("k7", &keys, "a", 3, Some(&mut labels)).unwrap();
    let positions = [0, 1, 63, 64, 127, 128, 255, 256, 511, 512];
    let expected: Vec<_> = (0..3).flat_map(|k| positions.map(|i| i + k * keys.len())).collect();
    for (cmd, phase) in [("offer", "offered"), ("cancel", "cancelled")] {
        for i in positions.into_iter().rev() {
            let reward = if cmd == "offer" { " 10" } else { "" };
            ledger.add(0, &format!("{cmd} k7{} p{reward}", keys[i])).unwrap();
        }
        assert!(ledger.phase_changes("stale", "x").is_none());
        let (new, delta) = ledger.phase_changes(&token, phase).unwrap();
        assert_eq!(delta[phase], expected);
        assert_eq!(ledger.phase_counts(&new, "again").unwrap().1[phase], expected.len());
        token = new;
    }
}

#[test]
fn watch_literal_names_keep_duplicate_positions_and_skip_archived_groups() {
    use lines::Document;
    for sorted in [true, false] {
        let mut l = Ledger::default();
        l.add(0, "deposit p 500000").unwrap();
        let mut names = Vec::new();
        for n in 0..401 {
            let key = format!("공통-{:x}{}-값", n, if n % 2 == 0 { "가" } else { "각" });
            if n % 7 == 0 {
                l.add(0, &format!("pay p m 10 tx-{key}")).unwrap();
            }
            names.push(key.clone());
            if n % 11 == 0 {
                names.push(key);
            }
        }
        names.sort_unstable_by(|a, b| watch_key(a).cmp(&watch_key(b)));
        if !sorted {
            names.rotate_left(143);
            names.reverse();
        }
        let ids: Vec<_> = names.iter().map(String::as_str).collect();
        let mut labels = Vec::new();
        let (mut token, counts) = l.watch_phase_block("tx-", &ids, "a", 4, Some(&mut labels)).unwrap();
        assert_eq!(counts.values().sum::<usize>(), 4 * ids.len());
        let guard = l.watch.lock().unwrap();
        let watch = guard.as_ref().unwrap();
        let pages = watch.range.as_ref().unwrap();
        let WatchKeys::Literal(keys) = &pages.keys else { panic!() };
        assert_eq!(pages.len, 343);
        assert_eq!(watch.prefix, "tx-공통-");
        assert_eq!(keys.suffix, "-값");
        assert_eq!(keys.through.len(), pages.len);
        assert_eq!(keys.ends.len(), pages.len);
        drop(guard);
        for (cmd, label) in [("offer", "offered"), ("cancel", "cancelled")] {
            let mut changed = Vec::new();
            for n in (0..401).rev().filter(|n| n % 7 != 0 && n % 3 != 1) {
                let id = format!("공통-{:x}{}-값", n, if n % 2 == 0 { "가" } else { "각" });
                let amount = if cmd == "offer" { " 10" } else { "" };
                l.add(0, &format!("{cmd} tx-{id} p{amount}")).unwrap();
                changed.extend(
                    ids.iter().cycle().take(ids.len() * 4).enumerate().filter_map(|(i, &k)| (k == id).then_some(i)),
                );
            }
            changed.sort_unstable();
            assert!(l.phase_changes("bad", "bad").is_none());
            let (next, delta) = l.phase_changes(&token, label).unwrap();
            assert_eq!(delta[label], changed);
            token = next;
            assert_eq!(l.phase_counts(&token, "same").unwrap().1[label], changed.len());
        }
    }
}

#[test]
fn watch_literal_overlap_and_partial_utf8_never_alias() {
    use lines::Document;
    for key in ["aa", "가", "안끝"] {
        let mut l = Ledger::default();
        l.add(0, "deposit p 500000").unwrap();
        let mut names: Vec<_> = (0..256).map(|i| format!("{key}{i:x}{key}")).collect();
        names.push(key.to_owned());
        let ids: Vec<_> = names.iter().map(String::as_str).collect();
        let (token, _) = l.watch_phase_block("", &ids, "a", 1, None).unwrap();
        for name in ["a", "각", "안꼴", "aaba", "가b각", "안끝안끝"] {
            l.add(0, &format!("offer {name} p 10")).unwrap();
        }
        assert!(l.phase_changes(&token, "noise").unwrap().1.is_empty());
        l.add(0, &format!("offer {key} p 10")).unwrap();
        assert_eq!(l.phase_changes(&token, "b").unwrap().1["offered"], [256]);
    }
}

#[test]
fn watch_decimal_middle_matches_exact_trailer_and_width() {
    for shuffled in [false, true] {
        let names: Vec<_> =
            (0..257).map(|i| format!("일-{:02}-끝", 94 + if shuffled { (i * 73) % 257 } else { i })).collect();
        let keys: Vec<_> = names.iter().map(String::as_str).collect();
        let range = WatchRange::detect(&keys).unwrap();
        for (i, id) in keys.iter().enumerate() {
            assert_eq!(range.position(id), Some(i));
        }
        for bad in ["일-094-끝", "일-94", "일-94-끗", "일-94-끝0", "일--94-끝", "일-９４-끝"] {
            assert_eq!(range.position(bad), None);
        }
    }
}
