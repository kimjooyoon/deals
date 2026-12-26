use super::tracking::ClaimCodes;
use super::*;

#[test]
fn dense_claim_edits_stream_beyond_the_map_limit_without_retaining_more_runs() {
    use lines::Document;
    let mut l = Ledger::default();
    l.add(0, "deposit p 100000").unwrap();
    let first = u32::MAX - 4096;
    let range = (first..u32::MAX).step_by(2);
    let mut marker = l.track_claims("가", 11, range.clone()).unwrap();
    for n in range.clone().rev() {
        l.add(0, &format!("offer 가{n:011} p 10")).unwrap();
    }
    assert_eq!(l.tracked.lock().unwrap().as_ref().unwrap().runs.len(), 1);
    let mut expected = range;
    l.visit_claim_changes(&mut marker, |n, id, prior| {
        assert_eq!(expected.next(), Some(n));
        assert_eq!(id, format!("가{n:011}"));
        assert_eq!(prior, None);
        Some(())
    })
    .unwrap();
    assert_eq!(expected.next(), None);
    assert!(l.edits(&mut marker).unwrap().is_empty());
}

#[test]
fn tracked_runs_bridge_reverse_edits_and_preserve_makers() {
    use lines::Document;
    let mut l = Ledger::default();
    l.add(0, "deposit p 100000").unwrap();
    l.add(0, "deposit a 1000").unwrap();
    l.add(0, "deposit b 1000").unwrap();
    for (n, by) in [(997, "a"), (999, "b"), (1001, "b")] {
        l.add(0, &format!("offer 가{n} p 10 {by}")).unwrap();
    }
    let mut marker = l.track_claims("가", 3, (1..40001).step_by(2)).unwrap();
    for n in [997, 1001, 999] {
        l.add(0, &format!("claim 가{n} {}", if n == 997 { "a" } else { "b" })).unwrap();
    }
    for n in [5, 1, 3].into_iter().chain((3..100).rev().map(|i| 2 * i + 1)) {
        l.add(0, &format!("offer 가{n:03} p 10")).unwrap();
    }
    assert_eq!(l.tracked.lock().unwrap().as_ref().unwrap().runs.len(), 3);
    let edits = l.edits(&mut marker).unwrap();
    assert_eq!(edits.len(), 103);
    for i in 0..100 {
        assert_eq!(edits[format!("가{:03}", 2 * i + 1).as_str()], None);
    }
    for (id, by) in [("가997", "a"), ("가999", "b"), ("가1001", "b")] {
        assert_eq!(edits[id], Some((Phase::Offered, by.into())));
    }
    for i in 0..65 {
        l.add(0, &format!("offer 가{} p 10", 2001 + 4 * i)).unwrap();
    }
    assert_eq!(l.edits(&mut marker).unwrap().len(), 65);
}

#[test]
fn tracked_edits_keep_the_first_state_and_expire_on_replacement() {
    use lines::Document;
    let mut l = Ledger::default();
    for line in ["deposit p 10000", "deposit m 1000", "offer 가001 p 20 m"] {
        l.add(0, line).unwrap();
    }
    let mut marker = l.track_claims("가", 3, (1..300).step_by(2)).unwrap();
    for line in [
        "claim 가001 m",
        "accept 가001 p",
        "offer 가003 p 10",
        "claim 가003 m",
        "offer 가1 p 10",
        "offer 가0001 p 10",
        "offer 가002 p 10",
        "offer 가301 p 10",
    ] {
        l.add(0, line).unwrap();
    }
    let edits = l.edits(&mut marker).unwrap();
    assert_eq!(edits.len(), 2);
    assert_eq!(edits["가001"], Some((Phase::Offered, "m".into())));
    assert_eq!(edits["가003"], None);
    assert!(l.edits(&mut marker).unwrap().is_empty());
    let mut next = l.track_claims("x", 3, (0..256).step_by(1)).unwrap();
    assert!(l.edits(&mut marker).is_none());
    assert!(Ledger::default().edits(&mut next).is_none());
    for i in 0..64 {
        l.add(0, &format!("offer x{i:03} p 10")).unwrap();
    }
    assert_eq!(l.edits(&mut next).unwrap().len(), 64);
    for i in 64..129 {
        l.add(0, &format!("offer x{i:03} p 10")).unwrap();
    }
    assert_eq!(l.edits(&mut next).unwrap().len(), 65);
}

#[test]
fn scattered_claim_edits_keep_first_state_and_release_storage_after_streaming() {
    let mut ledger = Ledger::default();
    let start = u32::MAX - 65536;
    let mut marker = ledger.track_claims("주문", 11, (start..u32::MAX).step_by(2)).unwrap();
    let name = |i: u32| -> Name { format!("주문{:011}", start + 2 * i).as_str().into() };
    for i in [0, 1, 2].into_iter().chain((4..32768).step_by(2).rev()) {
        let target = (i > 2).then(|| if i % 4 == 0 { "a".into() } else { "b".into() });
        ledger.track_edits(std::iter::once((&name(i), target)));
        ledger.track_edits(std::iter::once((&name(i), Some("other".into()))));
    }
    ledger.track_edits(std::iter::once((&name(32767), Some("last".into()))));
    {
        let guard = ledger.tracked.lock().unwrap();
        let tracked = guard.as_ref().unwrap();
        assert!(tracked.runs.is_empty());
        let edits = tracked.scattered.as_ref().unwrap();
        assert!(matches!(&edits.codes, ClaimCodes::Mixed(bytes) if bytes.len() == 32768));
        assert_eq!(edits.priors.len(), 4);
    }
    let mut expected = [0, 1, 2].into_iter().chain((4..32768).step_by(2)).chain([32767]);
    ledger
        .visit_claim_changes(&mut marker, |number, id, prior| {
            assert!(ledger.tracked.try_lock().is_ok());
            let i = expected.next().unwrap();
            assert_eq!(number, start + 2 * i);
            assert_eq!(id, name(i).as_str());
            let maker = if i == 32767 {
                "last"
            } else if i % 4 == 0 {
                "a"
            } else {
                "b"
            };
            assert_eq!(prior, (i > 2).then_some((Phase::Offered, maker)));
            Some(())
        })
        .unwrap();
    assert!(expected.next().is_none());
    assert!(ledger.tracked.lock().unwrap().as_ref().unwrap().scattered.is_none());
    ledger.track_edits(std::iter::once((&name(0), Some("fresh".into()))));
    assert_eq!(ledger.edits(&mut marker).unwrap()[&name(0)], Some((Phase::Offered, "fresh".into())));
}

#[test]
fn scattered_claim_edits_bound_positions_and_original_states_before_visiting() {
    for (count, makers) in [(32768, 64), (32768, 65), (32769, 1)] {
        let mut ledger = Ledger::default();
        let mut marker = ledger.track_claims("x", 1, (0..count).step_by(1)).unwrap();
        for i in 0..65 {
            let id: Name = format!("x{}", i * 2).as_str().into();
            let maker: Name = format!("m{}", i % makers).as_str().into();
            ledger.track_edits(std::iter::once((&id, Some(maker))));
        }
        let mut visited = 0;
        let result = ledger.visit_claim_changes(&mut marker, |number, _, prior| {
            assert_eq!(number, visited * 2);
            assert_eq!(prior.unwrap().1, format!("m{}", visited % makers));
            visited += 1;
            Some(())
        });
        let active = count == 32768 && makers == 64;
        assert_eq!(result.is_some(), active);
        assert_eq!(visited, if active { 65 } else { 0 });
    }
}

#[test]
fn scattered_claim_bitmap_grows_then_promotes_without_losing_first_edits() {
    for promote in [false, true] {
        let mut ledger = Ledger::default();
        let mut marker = ledger.track_claims("x", 1, (0..32768).step_by(1)).unwrap();
        let mut expected = BTreeMap::new();
        for i in (0..=128).step_by(2).chain([63, 127, 255, 256, 16385, 32766, 0, 63]) {
            let id: Name = format!("x{i}").as_str().into();
            ledger.track_edits(std::iter::once((&id, None)));
            expected.insert(i, None);
            if i == 128 || i == 32766 {
                let guard = ledger.tracked.lock().unwrap();
                let edits = guard.as_ref().unwrap().scattered.as_ref().unwrap();
                let ClaimCodes::Single(words) = &edits.codes else { panic!() };
                let bytes = words.capacity() * size_of::<u64>();
                eprintln!("last={i} bitmap_bytes={bytes}");
                assert!(bytes <= if i == 128 { 32 } else { 4096 });
            }
        }
        if promote {
            for i in [63, 32765, 256, 129, 32766] {
                let id: Name = format!("x{i}").as_str().into();
                ledger.track_edits(std::iter::once((&id, Some("m".into()))));
                expected.entry(i).or_insert(Some((Phase::Offered, "m")));
            }
        }
        let mut expected = expected.into_iter();
        ledger
            .visit_claim_changes(&mut marker, |number, _, prior| {
                assert_eq!(expected.next(), Some((number, prior)));
                Some(())
            })
            .unwrap();
        assert_eq!(expected.next(), None);
    }
}

#[test]
fn releasing_a_claim_range_cannot_cancel_its_replacement() {
    let mut ledger = Ledger::default();
    let start = |l: &Ledger| l.track_claims("x", 1, (0..32768).step_by(1)).unwrap();
    let old = start(&ledger);
    let mut active = start(&ledger);
    ledger.track_edits(std::iter::once((&"x1".into(), None)));
    ledger.release_claims(old);
    assert_eq!(ledger.edits(&mut active).unwrap().len(), 1);
    for i in 0..65 {
        let id: Name = format!("x{}", i * 2).as_str().into();
        ledger.track_edits(std::iter::once((&id, None)));
    }
    assert!(ledger.tracked.lock().unwrap().as_ref().unwrap().scattered.is_some());
    ledger.release_claims(active);
    ledger.track_edits(std::iter::once((&"x2".into(), None)));
    assert!(ledger.tracked.lock().unwrap().is_none());
}
