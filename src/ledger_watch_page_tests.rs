use super::*;

#[test]
fn watch_range_rejects_alternate_spellings_and_overflow() {
    for reverse in [false, true] {
        let mut keys: Vec<_> = (0..257).map(|i| format!("주문-{:03}", 901 + 3 * i)).collect();
        if reverse {
            keys.reverse();
        }
        let mut ids: Vec<_> = keys.iter().map(String::as_str).collect();
        let range = WatchRange::detect(&ids).unwrap();
        for (i, key) in ids.iter().enumerate() {
            assert_eq!(range.position(key), Some(i));
        }
        for invalid in [
            "주문-0901",
            "주문-902",
            "주문-+901",
            "주문-1000x",
            "주문--901",
            "주문-９０１",
            "주문-09001",
            "주문-9223372036854775808",
            "주문-",
            "x901",
        ] {
            assert_eq!(range.position(invalid), None);
        }
        ids[255] = ids[12];
        assert!(WatchRange::detect(&ids).is_none());
    }
    let large: Vec<_> = (0..128).map(|i| format!("k{}", i64::MAX - i)).collect();
    let ids: Vec<_> = large.iter().map(String::as_str).collect();
    let range = WatchRange::detect(&ids).unwrap();
    assert_eq!(range.position(ids[127]), Some(127));
    assert_eq!(range.position("k9223372036854775808"), None);
}

#[test]
fn watch_range_matches_materialized_positions_and_releases_uniform_pages() {
    use lines::Document;
    let mut l = Ledger::default();
    l.add(0, "deposit p 100000").unwrap();
    let names: Vec<_> = (0..259).rev().map(|i| format!("{:03}", 700 + 3 * i)).collect();
    let suffixes: Vec<_> = names.iter().map(String::as_str).collect();
    let full: Vec<_> = names.iter().map(|s| format!("job-{s}")).collect();
    let ids: Vec<_> = full.iter().map(String::as_str).collect();
    let (token, labels) = l.watch_prefixed_phases("", &ids.repeat(3), "start");
    let mut out = Vec::new();
    let (again, counts) = l.watch_phase_block("job-", &suffixes, "start", 3, Some(&mut out)).unwrap();
    assert_eq!((again, out.repeat(3)), (token.clone(), labels));
    assert_eq!(counts["missing"], 777);
    let uniform = |l: &Ledger| {
        let guard = l.watch.lock().unwrap();
        let w = guard.as_ref().unwrap();
        assert!(w.order.is_empty() && w.slots.is_empty() && w.names.is_empty());
        let pages = &w.range.as_ref().unwrap().pages;
        if pages.is_empty() {
            return w.width.div_ceil(WATCH_PAGE);
        }
        pages.iter().filter(|page| matches!(page, WatchPage::Same(_))).count()
    };
    assert_eq!(uniform(&l), 3);
    for id in ["job-0700", "job-701", "job-697", "job-1477", "other-700"] {
        l.add(0, &format!("offer {id} p 10")).unwrap();
    }
    assert!(l.phase_changes(&token, "extra").unwrap().1.is_empty());
    assert_eq!(uniform(&l), 3);
    for i in [0, 127, 128, 258] {
        l.add(0, &format!("offer {} p 10", ids[i])).unwrap();
    }
    assert!(l.phase_changes("wrong", "bad").is_none());
    let (token, delta) = l.phase_changes(&token, "sparse").unwrap();
    assert_eq!(delta["offered"], [0, 127, 128, 258, 259, 386, 387, 517, 518, 645, 646, 776]);
    for (i, id) in ids.iter().enumerate() {
        if ![0, 127, 128, 258].contains(&i) {
            l.add(0, &format!("offer {id} p 10")).unwrap();
        }
    }
    let (token, counts) = l.phase_counts(&token, "filled").unwrap();
    assert_eq!(counts["offered"], 777);
    assert_eq!(uniform(&l), 3);
    for i in [128, 258, 0] {
        l.add(0, &format!("cancel {} p", ids[i])).unwrap();
    }
    let (token, changes) = l.phase_changes(&token, "cancel").unwrap();
    assert_eq!(changes["cancelled"], [0, 128, 258, 259, 387, 517, 518, 646, 776]);
    let counts = l.phase_counts(&token, "final").unwrap().1;
    assert_eq!((counts["cancelled"], counts["offered"]), (9, 768));
}

#[test]
fn watch_range_handles_mixed_initial_states_and_skips_an_archived_block() {
    use lines::Document;
    let mut l = Ledger::default();
    l.add(0, "deposit p 100000").unwrap();
    let keys: Vec<_> = (0..300).map(|i| format!("j{i}")).collect();
    let ids: Vec<_> = keys.iter().map(String::as_str).collect();
    for (i, id) in ids.iter().enumerate() {
        l.add(0, &format!("offer {id} p 10")).unwrap();
        if i % 2 == 0 {
            l.add(0, &format!("cancel {id} p")).unwrap();
        }
    }
    let (token, phases) = l.watch_prefixed_phases("", &ids, "t");
    for (i, label) in phases.into_iter().enumerate() {
        assert_eq!(label, Some(if i % 2 == 0 { "cancelled" } else { "offered" }));
    }
    for id in ids.iter().skip(1).step_by(2) {
        l.add(0, &format!("cancel {id} p")).unwrap();
    }
    assert_eq!(l.phase_changes(&token, "t2").unwrap().1["cancelled"], (1..300).step_by(2).collect::<Vec<_>>());
    let (_, totals) = l.watch_phase_block("", &ids, "t2", 1, None).unwrap();
    assert_eq!(totals["cancelled"], 300);
    assert!(l.watch.lock().unwrap().as_ref().unwrap().range.is_none());
}

#[test]
fn numbered_phase_watch_matches_explicit_ids_and_preserves_cursor_on_invalid_input() {
    use lines::Document;
    let mut ledger = Ledger::default();
    ledger.add(0, "deposit p 10000").unwrap();
    for n in [97, 101, 513] {
        ledger.add(0, &format!("offer 일-{n:02} p 10")).unwrap();
    }
    for (first, end, step, digits, repeat) in [(97, 641, 2, 2, 3), (97, 98, 999, 3, 2), (0, 32768, 1, 5, 1)] {
        let numbers = (first..end).step_by(step);
        let ids: Vec<_> = numbers.clone().map(|n| format!("일-{n:0digits$}")).collect();
        let keys: Vec<_> = ids.iter().map(String::as_str).collect();
        let (token, labels) = ledger.watch_prefixed_phases("", &keys.repeat(repeat), "start");
        let mut out = Vec::new();
        let (again, counts) =
            ledger.watch_numbered_phases("일-", digits, numbers, "start", repeat, |label| out.push(label)).unwrap();
        assert_eq!(again, token);
        assert_eq!(out.repeat(repeat), labels);
        assert_eq!(counts.values().sum::<usize>(), labels.len());
        for (prefix, digits, range, copies) in [
            ("", 1, 0..0, 1),
            ("", 1, 0..32769, 1),
            ("", 1, 0..2, 16385),
            ("", 0, 0..1, 1),
            ("", 9, 999999999..1000000001, 1),
            ("a".repeat(499).as_str(), 1, 9..11, 1),
        ] {
            assert!(
                ledger.watch_numbered_phases(prefix, digits, range.step_by(1), "bad", copies, |_| panic!()).is_none()
            );
        }
        assert_eq!(ledger.phase_counts(&token, "start").unwrap().1, counts);
    }
}

#[test]
fn watch_bits_promote_a_partial_tail_and_keep_dirty_pages_across_polls() {
    use lines::Document;
    let mut l = Ledger::default();
    l.add(0, "deposit p 100000").unwrap();
    let keys: Vec<_> = (0..32901).map(|i| format!("j{i:05}")).collect();
    let ids: Vec<_> = keys.iter().map(String::as_str).collect();
    let (mut token, _) = l.watch_prefixed_phases("", &ids, "0");
    for id in &ids[32896..] {
        l.add(0, &format!("offer {} p 10", id)).unwrap();
    }
    let (next, counts) = l.phase_counts(&token, "tail").unwrap();
    token = next;
    assert_eq!(counts["offered"], 5);
    assert_eq!(l.watch.lock().unwrap().as_ref().unwrap().range.as_ref().unwrap().pages.len(), 1);
    for round in 0..3 {
        let mut expected = Vec::new();
        for i in [32900, 127, 64, 63, 0, 128, 129, 32768] {
            if round == 0 && i != 32900 {
                l.add(0, &format!("offer {} p 10", ids[i])).unwrap();
            } else if (round == 0 && i == 32900) || (round == 1 && i == 64) || (round == 2 && i == 63) {
                l.add(0, &format!("cancel {} p", ids[i])).unwrap();
                expected.push(i);
            }
        }
        assert!(l.phase_changes("bad", "bad").is_none());
        let (next, delta) = l.phase_changes(&token, &round.to_string()).unwrap();
        assert_eq!(delta["cancelled"], expected);
        if round == 0 {
            assert_eq!(delta["offered"], [0, 63, 64, 127, 128, 129, 32768]);
        }
        token = next;
        assert!(l.phase_changes(&token, "same").unwrap().1.is_empty());
    }
    let counts = l.phase_counts(&token, "last").unwrap().1;
    assert_eq!((counts["offered"], counts["cancelled"], counts["missing"]), (9, 3, 32889));
}

#[test]
fn watch_bits_match_plain_slots_for_all_states_and_multiple_writes() {
    use lines::Document;
    let mut ledger = Ledger::default();
    ledger.add(0, "deposit p 100000").unwrap();
    let keys: Vec<_> = (0..385).map(|i| format!("j{i:03}")).collect();
    let ids: Vec<_> = keys.iter().map(String::as_str).collect();
    for i in (0..385).step_by(3) {
        ledger.add(0, &format!("offer {} p 10", ids[i])).unwrap();
    }
    let mut fast = ledger.start_watch("", &ids, "start", 2, None, Ledger::watch_token("", &ids, "start", 2));
    let mut plain = ledger.start_watch("", &ids, "start", 2, None, Ledger::watch_token("", &ids, "start", 2));
    plain.range = None;
    for (i, id) in ids.iter().enumerate() {
        plain.names.push_str(id);
        plain.slots.push(WatchSlot {
            end: plain.names.len(),
            through: i + 1,
            state: WatchState { last: i.is_multiple_of(3).then_some((Phase::Offered, false)), next: None },
        });
    }
    let phases = [
        Phase::Offered,
        Phase::Cancelled,
        Phase::Ignored,
        Phase::Open,
        Phase::Disputed,
        Phase::Paid,
        Phase::Refuted,
        Phase::Lapsed,
        Phase::Given,
    ];
    let mut seed = 55usize;
    for round in 0..75 {
        for n in 0..(round * 19 % 509) {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            let id = ids[seed % ids.len()];
            for watch in [&mut fast, &mut plain] {
                watch.record(id, Phase::Open, false);
                watch.record(id, phases[(round + n) % phases.len()], seed & 1 != 0);
            }
        }
        let poll = |watch: &mut PhaseWatch| {
            let mut changes = Vec::new();
            watch.advance(&round.to_string(), |label, _, range, _| changes.push((range.start, label)));
            changes.sort_unstable();
            (changes, watch.counts.clone(), watch.token.clone())
        };
        assert_eq!(poll(&mut fast), poll(&mut plain), "round {round}");
    }
}

#[test]
fn watch_pages_preserve_bit_boundaries_and_fifth_state() {
    let mut page = WatchPage::Same(None);
    let mut high = Vec::new();
    let states = [
        None,
        Some((Phase::Offered, false)),
        Some((Phase::Disputed, false)),
        Some((Phase::Disputed, true)),
        Some((Phase::Paid, false)),
    ];
    let mut expected = [None; WATCH_PAGE];
    for n in 2..=5 {
        for i in (0..WATCH_PAGE).map(|i| (i * 67) % WATCH_PAGE) {
            expected[i] = states[i % n];
            page.push(i, expected[i], &mut high, Some(1));
            assert_eq!(std::array::from_fn(|j| page.get(j, high.first())), expected);
        }
        assert!(matches!(
            (n, &page),
            (2, WatchPage::Pair { .. })
                | (3, WatchPage::Three { .. })
                | (4, WatchPage::Four { .. })
                | (5, WatchPage::Mixed(_))
        ));
    }
}

#[test]
fn watch_sparse_third_state_does_not_allocate_a_full_plane() {
    let mut page = WatchPage::Same(None);
    let mut high = Vec::new();
    let mut expected = [None; WATCH_PAGE];
    for (i, p) in
        [(63, Phase::Offered), (127, Phase::Cancelled), (127, Phase::Open), (64, Phase::Cancelled), (63, Phase::Paid)]
    {
        expected[i] = Some((p, false));
        page.push(i, expected[i], &mut high, None);
        assert_eq!(std::array::from_fn(|j| page.get(j, None)), expected);
    }
    assert!(high.is_empty());
}

#[test]
fn watch_sparse_edits_overwrite_then_promote_without_dropping_positions() {
    use lines::Document;
    for count in 1..=6 {
        let mut l = Ledger::default();
        l.add(0, "deposit p 50000").unwrap();
        let names: Vec<_> = (0..259).map(|i| format!("q{i:03}-ok")).collect();
        let keys: Vec<_> = names.iter().map(String::as_str).collect();
        let (token, _) = l.watch_phase_block("", &keys, "a", 1, None).unwrap();
        let ids = &[127, 0, 64, 63, 1, 2][..count];
        for &i in ids {
            l.add(0, &format!("offer {} p 10", names[i])).unwrap();
        }
        l.add(0, &format!("cancel {} p", names[127])).unwrap();
        {
            let guard = l.watch.lock().unwrap();
            let w = guard.as_ref().unwrap();
            assert_eq!(w.pending, [0]);
            let page = &w.range.as_ref().unwrap().pages[0];
            assert_eq!(matches!(page, WatchPage::Few { .. }), count <= 4);
        }
        let (_, delta) = l.phase_changes(&token, "b").unwrap();
        assert_eq!(delta["cancelled"], [127]);
        let mut offered = ids[1..].to_vec();
        offered.sort_unstable();
        assert_eq!(delta.get("offered").cloned().unwrap_or_default(), offered);
    }
}
