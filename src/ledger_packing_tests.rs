use super::*;

#[test]
fn borrowed_claim_matches_every_field_before_and_after_packing() {
    let mut open = Map::default();
    let mut claim = Claim {
        by: "판매자".repeat(40).into(),
        payer: "구매자".repeat(40).into(),
        amount: 123,
        paid_free: 15,
        disputed_by: "d".repeat(500).into(),
        judged_by: "j".repeat(500).into(),
        is_doubted: true,
        reward: Purse { free: 1, earned: 2 },
        bond: Purse { free: 3, earned: 4 },
        stake: Purse { free: 5, earned: 6 },
        proof: name!("sha256-{}", check::hash(b"x")),
        phase: Phase::Disputed,
        content: Some(u64::MAX),
        offered: 12345,
        since: 67890,
    };
    for i in 0..2 {
        claim.amount += i;
        open.insert("id".into(), claim.clone());
        assert_eq!(open.view("id", Claim::borrowed).unwrap(), Some(claim.borrowed()));
        open.parts();
        assert_eq!(open.view("id", Claim::borrowed).unwrap(), Some(claim.borrowed()));
    }
    open.remove("id");
    assert!(open.view("id", Claim::borrowed).unwrap().is_none());
}

#[test]
fn recurring_proofs_enter_after_unique_orders_and_never_alias() {
    let mut open = OpenClaims::default();
    let claim = |i| Claim { proof: name!("sha256-{i:064x}"), ..Claim::default() };
    for i in 0..OpenClaims::SLOTS {
        assert_eq!(open.pack(claim(i)), claim(i));
    }
    assert!(open.proofs.is_empty());
    assert_eq!(open.recent.len(), OpenClaims::SLOTS);
    open.recent.clear();
    open.recent.insert(open.hash.hash_one(&claim(OpenClaims::SLOTS).proof));
    let first = open.pack(claim(OpenClaims::SLOTS));
    assert_eq!(first.proof.len(), 1);
    for i in 1..OpenClaims::SLOTS {
        assert_eq!(open.pack(claim(i)), claim(i));
        let stored = open.pack(claim(i));
        assert_eq!(stored.proof.len(), if i < OpenClaims::RADIX { 1 } else { 2 });
        assert_eq!(OpenClaims::code(&stored.proof), Some(i));
        assert!(stored.proof.bytes().all(|b| b.is_ascii_graphic()));
        assert_ne!(stored.proof, first.proof);
        assert_eq!(open.expand(stored), claim(i));
    }
    assert_eq!(open.proofs.len(), OpenClaims::SLOTS);
    for _ in 0..2 {
        assert_eq!(open.pack(claim(OpenClaims::SLOTS + 1)), claim(OpenClaims::SLOTS + 1));
        assert_eq!(open.pack(claim(OpenClaims::SLOTS)), first);
    }
    open.tags.insert(open.hash.hash_one(&claim(OpenClaims::SLOTS + 1).proof), 0);
    assert_eq!(open.pack(claim(OpenClaims::SLOTS + 1)), claim(OpenClaims::SLOTS + 1));
    open.tags.clear();
    assert_eq!(open.pack(claim(OpenClaims::SLOTS)), first);
    assert_eq!(open.expand(first), claim(OpenClaims::SLOTS));
}

#[test]
fn proof_codes_stay_live_until_the_last_coded_order_leaves() {
    use lines::Document;
    let mut l = Ledger::default();
    let proof = |i: u8| format!("sha256-{}", check::hash(&[i]));
    l.add(0, "deposit p 100000").unwrap();
    for i in 0..64 {
        for j in 0..3 {
            l.add(0, &format!("offer old{i}.{j} p 20 {}", proof(i))).unwrap();
        }
    }
    l.settle();
    drop(l.parts());
    assert_eq!(l.open.proofs.len(), 64);
    for i in [0, 63] {
        let old = proof(i);
        let new = proof(i + 64);
        l.add(0, &format!("cancel old{i}.1 p")).unwrap();
        assert!(l.open.vacant.is_empty());
        l.add(0, &format!("offer early{i} p 20 {new}")).unwrap();
        assert_eq!(l.active_claim(&format!("old{i}.2")).unwrap().proof, old);
        l.add(0, &format!("prove old{i}.2 m {i:02x}")).unwrap();
        assert_eq!(l.open.vacant, [i as usize]);
        l.open.tags.clear();
        l.open.vacant.clear();
        for j in 0..2 {
            l.add(0, &format!("offer new{i}.{j} p 20 {new}")).unwrap();
        }
        assert!(l.open.vacant.is_empty());
        assert_eq!(l.open.rows.get(&format!("new{i}.1")).unwrap().0.proof.len(), 1);
        assert_eq!(l.active_claim(&format!("new{i}.1")).unwrap().proof, new);
        for j in 0..3 {
            assert_eq!(l.find(&format!("old{i}.{j}")).unwrap().proof, old);
        }
        l.add(0, &format!("reuse old{i}.0 m old{i}.2")).unwrap();
        assert!(l.open.vacant.is_empty());
    }
}

#[test]
fn active_claim_tracks_packed_offers_and_excludes_paid_jobs() {
    use lines::Document;
    let mut ledger = Ledger::default();
    let proof = format!("sha256-{}", check::hash(b"x"));
    ledger.add(0, "deposit p 100").unwrap();
    ledger.add(0, &format!("offer id p 20 m {proof}")).unwrap();
    let expected = ledger.find("id").unwrap();
    assert_eq!(ledger.active_claim("id"), Some(expected.borrowed()));
    ledger.open.rows.parts();
    assert_eq!(ledger.active_claim("id"), Some(expected.borrowed()));
    ledger.add(0, "prove id m 78").unwrap();
    assert!(ledger.active_claim("id").is_none());
    assert!(ledger.find("id").is_some());
    assert!(ledger.active_claim("missing").is_none());
}

#[test]
fn borrowed_claims_match_owned_across_coded_offers_and_paid_receipts() {
    use lines::Document;
    let mut ledger = Ledger::default();
    let proof = format!("sha256-{}", check::hash(b"x"));
    for line in [
        "deposit p 10000",
        &format!("offer src p 10 {proof}"),
        "prove src m 78",
        &format!("offer first p 20 {proof}"),
        &format!("offer second p 30 {proof}"),
        &format!("offer third p 40 {proof}"),
        "pay p m 20 gift",
    ] {
        ledger.add(0, line).unwrap();
    }
    assert_eq!(ledger.open.rows.get("second").unwrap().0.proof.len(), 1);
    let marker = ledger.exact_marker("m");
    ledger.add(0, "reuse second m src").unwrap();
    ledger.add(0, "cancel third p").unwrap();
    ledger.settle();
    let changes: Vec<_> = ledger.exact_changes_since(&marker).unwrap().collect();
    assert_eq!(changes, [ExactChange::Removed(28), ExactChange::Removed(38)]);
    let mut read = ledger.claim_views();
    for id in ["first", "second", "third", "gift", "absent", "src", "first", "first", "second", "absent"] {
        let full = ledger.find(id);
        let view = read(id);
        assert_eq!(view, full.as_ref().map(Claim::borrowed));
        assert_eq!(view.as_ref().and_then(|c| c.payout()), full.as_ref().and_then(|c| c.payout()));
    }
}

#[test]
fn two_byte_proof_slots_survive_reopen_and_reuse_only_after_last_release() {
    use lines::Document;
    let mut l = Ledger::default();
    let proof = |i: usize| format!("sha256-{}", check::hash(i.to_string().as_bytes()));
    l.add(0, "deposit p 1000000").unwrap();
    for i in 0..130 {
        for j in 0..3 {
            l.add(0, &format!("offer job{i}.{j} p 10 {}", proof(i))).unwrap();
        }
    }
    let scratch = l.open.proof_buffer.as_ptr();
    l.add(0, &format!("offer extra p 10 {}", proof(129))).unwrap();
    assert_eq!(scratch, l.open.proof_buffer.as_ptr());
    l.settle();
    drop(l.parts());
    let old = l.open.rows.get("job127.1").unwrap().0.proof;
    assert_eq!(old.len(), 2);
    l.open.tags.clear();
    l.open.vacant.clear();
    l.add(0, "cancel job127.1 p").unwrap();
    l.add(0, "prove job127.2 m 313237").unwrap();
    for j in 0..2 {
        l.add(0, &format!("offer next{j} p 10 {}", proof(9000))).unwrap();
    }
    assert_eq!(l.open.rows.get("next1").unwrap().0.proof, old);
    assert_eq!(l.active_claim("next1").unwrap().proof, proof(9000));
    for j in 0..3 {
        assert_eq!(l.find(&format!("job127.{j}")).unwrap().proof, proof(127));
    }
    assert!(l.add(0, "reuse next1 m job127.2").is_err());
    assert_eq!(l.active_claim("job128.2").unwrap().proof, proof(128));
}

#[test]
fn a_recycled_slot_keeps_the_exact_length_of_each_proof_scheme() {
    let mut open = OpenClaims::default();
    for scheme in ["sha256", "check", "sha256"] {
        let claim = Claim { proof: name!("{scheme}-{0:064x}", 7), ..Claim::default() };
        assert_eq!(open.pack(claim.clone()), claim);
        let row = open.pack(claim.clone());
        let other = open.pack(claim.clone());
        assert_eq!(OpenClaims::code(&row.proof), Some(0));
        open.release(&row);
        assert_eq!(open.counts[0], 1);
        assert_eq!(open.lookup(&other.proof), Some(claim.proof.as_str()));
        open.release(&other);
        assert_eq!(open.counts[0], 0);
        assert_eq!(open.proofs.len(), 1);
    }
}

#[test]
fn live_offer_packing_preserves_borrowed_and_owned_claims_and_every_exception() {
    let offer = Claim {
        by: "제작자".into(),
        payer: "p".into(),
        proof: "!".into(),
        offered: 128,
        since: 128,
        reward: Purse { free: 17, earned: 999 },
        amount: 1016,
        ..Claim::default()
    };
    let mut rows = Map::default();
    let mut full = Map::default();
    full.insert("j".into(), offer.clone());
    rows.insert("j".into(), OpenRow(offer.clone()));
    assert!(rows.parts()[0].minimum_bytes() < full.parts()[0].minimum_bytes());
    let exceptions: [fn(&mut Claim); 12] = [
        |_| {},
        |c| c.amount = 0,
        |c| c.paid_free = 1,
        |c| c.since = 0,
        |c| c.is_doubted = true,
        |c| c.content = Some(0),
        |c| c.disputed_by = "d".into(),
        |c| c.judged_by = "j".into(),
        |c| c.bond.earned = 1,
        |c| c.stake.free = 1,
        |c| c.phase = Phase::Open,
        |c| c.phase = Phase::Disputed,
    ];
    for change in exceptions {
        let mut claim = offer.clone();
        change(&mut claim);
        rows.insert("j".into(), OpenRow(claim.clone()));
        for _ in 0..2 {
            assert_eq!(rows.get("j").unwrap().0, claim);
            assert_eq!(rows.view("j", OpenRow::borrowed).unwrap().unwrap().0, claim.borrowed());
            rows.parts();
        }
    }
}
