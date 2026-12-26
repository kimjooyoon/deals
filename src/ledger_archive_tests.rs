use super::*;

#[test]
fn last_order_matches_buyer_scan_for_interleaved_histories() {
    use lines::Document;

    let mut ledger = Ledger::default();
    for who in ["ann", "eve", "bob", "rex"] {
        ledger.add(0, &format!("deposit {who} 100000")).unwrap();
    }
    ledger.add(0, "judge jo").unwrap();
    for i in 0..72 {
        let buyer = if i < 32 || i % 3 == 0 { "ann" } else { "eve" };
        let maker = if i % 5 == 0 { "rex" } else { "bob" };
        let product = if i < 32 && i != 0 || i % 7 == 1 { "q" } else { "p" };
        let id = format!("n.{i}.{product}");
        ledger.add(0, &format!("offer {id} {buyer} 5 {maker}")).unwrap();
        let finish = match i % 4 {
            0 => format!("day\nday\ncancel {id} {buyer}"),
            1 => format!("cancel {id} {buyer}"),
            2 => format!("claim {id} {maker}\ndispute {id} {buyer}\nrefute {id} jo"),
            _ => format!("claim {id} {maker}\n{}", "day\n".repeat(8)),
        };
        for line in finish.lines() {
            ledger.add(0, line).unwrap();
        }
        for payer in ["ann", "eve", "absent"] {
            for by in ["bob", "rex"] {
                for name in ["p", "q", "missing"] {
                    let expected = ledger.bought(payer).find_map(|(id, claim)| {
                        (claim.by == by
                            && Ledger::suffix(&id) == name
                            && matches!(claim.phase, Phase::Paid | Phase::Refuted | Phase::Ignored))
                        .then_some(claim.phase)
                    });
                    assert_eq!(ledger.last_order(payer, by, name), expected, "{i} {payer} {by} {name}");
                }
            }
        }
    }
}

#[test]
fn archived_receipts_restore_claims_and_preserve_live_escrow() {
    let mut ledger = Ledger::default();
    for phase in Phase::ALL.into_iter().filter(|p| p.is_over()) {
        for bits in 0..32 {
            let mut claim = Claim {
                by: "판매자".into(),
                payer: "구매자".into(),
                phase,
                amount: 500,
                offered: 128,
                since: 100000,
                is_doubted: bits & 16 != 0,
                reward: Purse { free: 400, earned: 100 },
                bond: Purse { free: 1, earned: 2 },
                stake: Purse { free: 3, earned: 4 },
                disputed_by: if bits & 1 != 0 { "disputer" } else { "" }.into(),
                judged_by: if bits & 2 != 0 { "judge" } else { "" }.into(),
                proof: if bits & 4 != 0 { "증빙" } else { "" }.into(),
                content: (bits & 8 != 0).then_some(0),
                ..Claim::default()
            };
            let mut expected = claim.clone();
            if phase == Phase::Paid {
                expected.paid_free = expected.reward.split_fee().1.free as u32;
            }
            assert!(claim.archive(|_| Err::<(), _>("prepare".into())).is_err());
            assert_eq!(claim, expected);
            let prepared = claim
                .archive(|r| {
                    assert_eq!(r.details.is_some(), bits & 15 != 0);
                    Log::prepare(r)
                })
                .unwrap()
                .unwrap();
            assert_eq!(claim, expected);
            let id = format!("{phase:?}-{bits}");
            ledger.over.commit(&id, ["payer", "job", "product"], prepared);
            (expected.reward, expected.bond, expected.stake) = Default::default();
            assert_eq!(ledger.find(&id), Some(expected.clone()));
            assert_eq!(ledger.claim_views()(&id), Some(expected.borrowed()));
            assert_eq!(ledger.phase_views()(&id), Some((phase, expected.is_doubted)));
        }
    }
}

#[test]
fn a_matching_table_hash_alone_cannot_select_another_source() {
    let mut ledger = Ledger::default();
    let claim = Claim { by: "maker".into(), proof: "proof".into(), ..Claim::default() };
    ledger.over.push("job", ["", "", ""], &claim.into()).unwrap();
    ledger.sources.push("same bucket");
    ledger.source_rows.push(0);
    assert!(ledger.source_slot("same bucket", "maker", "proof").is_some());
    assert!(ledger.source_slot("same bucket", "other", "proof").is_none());
    assert!(ledger.source_slot("same bucket", "maker", "different").is_none());
}

#[test]
fn deadlines_alone_allow_bulk_indexing_but_a_settled_payer_keeps_incremental_updates() {
    use lines::Document;
    for settled in [false, true] {
        let mut ledger = Ledger::default();
        for line in ["deposit alice 1000000", "deposit bob 1000000"] {
            ledger.add(0, line).unwrap();
        }
        if settled {
            ledger.add(0, "offer old alice 10").unwrap();
            ledger.settle();
        }
        for i in 0..1025 {
            ledger.add(0, &format!("offer x{i} alice 10 bob")).unwrap();
            ledger.add(0, &format!("claim x{i} bob")).unwrap();
            if i == 1022 {
                assert!(!ledger.rebuild);
                drop(ledger.parts());
            }
            if i >= 1023 {
                assert_eq!(ledger.rebuild, !settled);
            }
        }
        assert_eq!(ledger.list("due", "").count(), 1025);
        if !settled {
            assert!(ledger.changed.is_empty());
        }
        drop(ledger.parts());
        ledger.settle();
        assert_eq!(ledger.list("of alice", "").count(), 1025 + usize::from(settled));
        assert_eq!(ledger.list("of bob", "").count(), 1025);
        let mut marker = ledger.track_claims("x", 1, (1020..1025).step_by(1)).unwrap();
        for _ in 0..WINDOW {
            ledger.add(0, "day").unwrap();
        }
        ledger.settle();
        assert_eq!(ledger.list("of alice", "").count(), usize::from(settled));
        assert_eq!(ledger.list("due", "").count(), 0);
        let before = ledger.edits(&mut marker).unwrap();
        assert_eq!(before.len(), 5);
        assert_eq!(before["x1023"], Some((Phase::Open, "bob".into())));
        assert_eq!(ledger.find("x1023").unwrap().phase, Phase::Paid);
        assert_eq!(ledger.phase_totals()["paid"], 1025);
        assert_eq!(ledger.phase_totals().values().sum::<u64>(), 1025 + u64::from(settled));
    }
}

#[test]
fn large_appends_switch_only_when_the_old_index_is_small_enough() {
    use lines::Document;
    for (old, added, bulk) in [(1, 1023, false), (1, 1024, true), (1024, 1024, true), (1025, 1024, false)] {
        let mut l = Ledger::default();
        l.add(0, "deposit p 100000").unwrap();
        for i in 0..old {
            l.add(0, &format!("offer old{i} p 10")).unwrap();
        }
        l.settle();
        drop(l.parts());
        for i in 0..added {
            l.add(0, &format!("offer new{i} p 10")).unwrap();
        }
        drop(l.parts());
        assert_eq!(l.rebuild, bulk, "{old} existing, {added} new");
        assert_eq!(l.changed.is_empty(), bulk);
        l.settle();
        assert_eq!(l.list("of p", "").count(), old + added);
        assert_eq!(l.list("offers", "").count(), old + added);
    }
}

#[test]
fn a_doubled_ranked_market_rebuilds_after_deadline_updates() {
    use lines::Document;
    let mut ledger = Ledger::default();
    ledger.add(0, "deposit p 1000000").unwrap();
    ledger.add(0, "deposit m 1000000").unwrap();
    for parity in [0, 1] {
        for i in 0..1024 {
            let n = i * 2 + parity;
            ledger.add(0, &format!("offer {n:05}-long-ranked-order-id p 10")).unwrap();
        }
        ledger.add(0, &format!("claim {parity:05}-long-ranked-order-id m")).unwrap();
        drop(ledger.parts());
        assert_eq!(ledger.list("due", "").count(), parity + 1);
        ledger.settle();
        assert_eq!(ledger.ids.ranges.len(), 1024 * (parity + 1));
        assert_eq!(ledger.list("offers", "").count(), 1023 * (parity + 1));
        assert_eq!(ledger.list("due", "").count(), parity + 1);
    }
    assert_eq!(ledger.ids.encode("00001-long-ranked-order-id").unwrap().len(), 4);
    assert_eq!(ledger.list("of p", "00001-long-ranked-order-id").count(), 2047);
}

#[test]
fn dense_proof_batches_rebuild_at_half_and_keep_deadlines() {
    use lines::Document;
    let hash = format!("sha256-{}", check::hash(b"x"));
    for (n, left, due, expected) in [
        (1022, 0, false, false),
        (1023, 0, false, true),
        (1023, 127, false, true),
        (1023, 128, false, true),
        (1023, 1024, false, true),
        (1023, 1025, false, false),
        (1024, 1025, true, true),
        (1024, 1026, true, false),
        (1024, 129, false, true),
        (1024, 128, true, true),
        (1024, 10, false, true),
        (1024, 0, false, true),
    ] {
        let mut bulk = Ledger::default();
        let mut each = Ledger::default();
        let id = |i: usize| format!("{i:05}-long-independent-proof-request");
        for ledger in [&mut bulk, &mut each] {
            ledger.add(0, "deposit p 100000").unwrap();
            ledger.add(0, "deposit m 500").unwrap();
            ledger.add(0, &format!("offer src p 10 {hash}")).unwrap();
            ledger.add(0, "prove src m 78").unwrap();
            for i in 0..n + left {
                let maker = if i % 3 == 0 { " m" } else { "" };
                ledger.add(0, &format!("offer {} p {}{maker} {hash}", id(i), 10 + i % 7)).unwrap();
            }
            if due {
                ledger.add(0, "offer timed p 10").unwrap();
                ledger.add(0, "claim timed m").unwrap();
                ledger.add(0, &format!("cancel {} p", id(n))).unwrap();
            }
            ledger.settle();
            drop(ledger.parts());
        }
        bulk.prepare_batch(std::iter::repeat_n("reuse", n).chain(["day"]));
        assert!(!bulk.rebuild);
        bulk.prepare_append(std::iter::repeat_n("reuse a m src", n).chain(["day"]));
        assert!(!bulk.rebuild);
        bulk.prepare_append((0..n).map(|i| if i % 2 == 0 { "  reuse\t한 m src" } else { "prove id m 78" }));
        assert_eq!(bulk.rebuild, expected);
        if expected && !due {
            assert_eq!(bulk.lists.prefix_len("", 1), 0);
        }
        for i in 0..n {
            let event = if i % 2 == 0 { format!("reuse {} m src", id(i)) } else { format!("prove {} m 78", id(i)) };
            bulk.add(i as u64, &event).unwrap();
            each.add(i as u64, &event).unwrap();
        }
        drop(bulk.parts());
        if due {
            assert_eq!(bulk.list("due", "").count(), 1);
            for _ in 0..WINDOW {
                bulk.add(0, "day").unwrap();
                each.add(0, "day").unwrap();
            }
            assert_eq!(bulk.find("timed").unwrap().phase, Phase::Paid);
        }
        bulk.settle();
        each.settle();
        assert_eq!(bulk.claims(), each.claims());
        assert_eq!(bulk.usage("p"), each.usage("p"));
        for name in ["due", "of p", "of m", "offers", "mine p", "proof", "verify m"] {
            assert!(bulk.list(name, "").eq(each.list(name, "")), "{n} {left} {name}");
        }
        assert!(bulk.positions("offers", "").eq(each.positions("offers", "")));
    }
}

#[test]
fn dense_payments_keep_later_deadlines_live_until_indexes_are_rebuilt() {
    use lines::Document;
    for (left, later) in [(1, false), (128, true), (129, true)] {
        let mut ledger = Ledger::default();
        for line in ["deposit p 1000000", "deposit m 1000000"] {
            ledger.add(0, line).unwrap();
        }
        for i in 0..1024 + left {
            let id = format!("{i:05}-long-order-name-for-ranking");
            ledger.add(0, &format!("offer {id} p 20 m")).unwrap();
            if i >= left {
                ledger.add(0, &format!("claim {id} m")).unwrap();
            }
        }
        ledger.add(0, "day").unwrap();
        if later {
            ledger.add(0, "claim 00000-long-order-name-for-ranking m").unwrap();
        }
        ledger.settle();
        assert!(!ledger.ids.ranges.is_empty());
        drop(ledger.parts());
        for _ in 1..WINDOW {
            ledger.add(0, "day").unwrap();
        }
        assert_eq!(ledger.rebuild, left <= 128);
        assert_eq!(ledger.list("due", "").count(), usize::from(later));
        assert_eq!(ledger.find("01023-long-order-name-for-ranking").unwrap().phase, Phase::Paid);
        ledger.add(0, "offer extra p 20 m").unwrap();
        ledger.add(0, "claim extra m").unwrap();
        assert_eq!(ledger.list("due", "").count(), 1 + usize::from(later));
        ledger.add(0, "day").unwrap();
        ledger.settle();
        assert_eq!(
            ledger.find("00000-long-order-name-for-ranking").unwrap().phase,
            if later { Phase::Paid } else { Phase::Offered }
        );
        assert_eq!(ledger.list("due", "").count(), 1);
        assert_eq!(ledger.list("offers", "").count(), left - usize::from(later));
        for _ in 1..WINDOW {
            ledger.add(0, "day").unwrap();
        }
        ledger.settle();
        assert_eq!(ledger.find("extra").unwrap().phase, Phase::Paid);
        assert_eq!(ledger.list("due", "").count(), 0);
        assert_eq!(ledger.list("of p", "").count(), left - usize::from(later));
    }
}
