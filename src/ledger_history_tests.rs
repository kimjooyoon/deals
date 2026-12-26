use super::*;

#[test]
fn phase_markers_respect_width_stride_and_history_loss() {
    use lines::Document;
    let mut l = Ledger::default();
    l.add(0, "deposit p 1000").unwrap();
    assert!(l.sessions.lock().unwrap().history.is_none());
    let marker = l.phase_marker();
    let clean = |l: &Ledger, m: &PhaseMarker| l.phase_range_unchanged(m, "한", 3, (998..1005).step_by(2));
    for id in ["한999", "한0998", "한1006", "other998", "한1000.suffix", "한01000"] {
        l.add(0, &format!("offer {id} p 10")).unwrap();
        assert!(clean(&l, &marker));
    }
    assert!(!clean(&Ledger::default(), &marker));
    assert!(Ledger::default().phase_ids_since(&marker).is_none());
    l.add(0, "offer 한1004 p 10").unwrap();
    assert!(!clean(&l, &marker));
    assert!(!clean(&l, &marker));
    let next = l.phase_marker();
    assert!(clean(&l, &next));
    l.add(0, "cancel 한1004 p").unwrap();
    assert!(!clean(&l, &next));
    assert_eq!(l.phase_ids_since(&next).unwrap(), ["한1004"]);
    assert_eq!(l.phase_ids_since(&marker).unwrap()[6..], ["한1004", "한1004"]);
    let old = l.phase_marker();
    for _ in 0..256 {
        l.record_phase("other", Phase::Paid, false);
    }
    assert!(clean(&l, &old));
    let recent = l.phase_marker();
    l.record_phase("other", Phase::Paid, false);
    assert!(!clean(&l, &old));
    assert!(l.phase_ids_since(&old).is_none());
    assert!(clean(&l, &recent));
    for _ in 0..66 {
        l.record_phase(&"x".repeat(500), Phase::Paid, false);
    }
    assert!(!clean(&l, &recent));
    assert!(l.phase_ids_since(&recent).is_none());
    drop((old, recent, next, marker));
    l.record_phase("other", Phase::Paid, false);
    assert!(l.sessions.lock().unwrap().history.is_none());
}

#[test]
fn phase_positions_are_unique_sorted_and_bounded_by_history() {
    let mut ledger = Ledger::default();
    let marker = ledger.phase_marker();
    let changes = |l: &Ledger| l.phase_range_changes(&marker, "한", 3, (998..1005).step_by(2));
    assert_eq!(changes(&ledger), Some(vec![]));
    assert_eq!(changes(&Ledger::default()), None);
    for id in ["한1000", "한1004", "한998", "한1004", "한999", "한01000", "한1006", "한996", "a1002"] {
        ledger.record_phase(id, Phase::Paid, false);
    }
    for _ in 9..256 {
        ledger.record_phase("한1000", Phase::Paid, false);
    }
    assert_eq!(changes(&ledger), Some(vec![0, 1, 3]));
    ledger.record_phase("x", Phase::Paid, false);
    assert_eq!(changes(&ledger), None);
}
