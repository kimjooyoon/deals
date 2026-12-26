use super::demand::{DEMAND_HISTORY, DEMAND_IDS};
use super::*;

#[test]
fn demand_tracks_skipped_proofs_and_invalidates_on_text_changes() {
    use lines::Document;
    let mut l = Ledger::default();
    let rule = format!("check-{}", check::hash(b"has x"));
    let digest = format!("sha256-{}", check::hash(b"x"));
    for event in ["deposit p 500", "deposit m 100", "check 6861732078", &format!("offer existing p 20 {digest}")] {
        l.add(0, event).unwrap();
    }
    let initial = l.demand_marker("m");
    for (event, expected) in [
        ("cancel existing p".to_string(), -1),
        ("offer manual p 20".into(), -1),
        (format!("offer private p 20 other {rule}"), -1),
        (format!("offer self m 20 {rule}"), 0),
        (format!("offer hash p 30 m {digest}"), 1),
        ("prove hash m 78".into(), 0),
        ("cancel self m".into(), -1),
    ] {
        l.add(0, &event).unwrap();
        assert_eq!(l.demand_marker("m").skipped_since(&initial), Some(expected));
    }
    for line in [
        format!("offer one p 20 {rule}"),
        format!("offer two p 20 m {rule}"),
        "cancel one p".into(),
        "cancel two p".into(),
    ] {
        let before = l.demand_marker("m");
        l.add(0, &line).unwrap();
        assert_eq!(l.demand_marker("m").skipped_since(&before), None);
    }
    let end = l.demand_marker("m");
    assert_eq!(l.demand_marker("other").skipped_since(&end), None);
    assert_eq!(l.demand_marker("m").skipped_since(&end), None);
    assert_eq!(Ledger::default().demand_marker("m").skipped_since(&end), None);
}

#[test]
fn demand_ids_follow_compressed_runs_and_expire_as_a_unit() {
    use lines::Document;
    let mut l = Ledger::default();
    let proof = format!("check-{}", check::hash(b"has x"));
    l.add(0, "check 6861732078").unwrap();
    l.add(0, "deposit p 10000").unwrap();
    let start = l.demand_marker("m");
    for i in 0..DEMAND_IDS {
        l.add(0, &format!("offer j{i} p {} m {proof}", 10 + i % 2)).unwrap();
    }
    let mid = l.demand_marker("m");
    let edits = l.demand_edits_since(&start, &mid).unwrap();
    assert!(
        edits
            .map(|(id, c)| (id.to_owned(), c.reward.earned))
            .eq((0..DEMAND_IDS).map(|i| (format!("j{i}"), 10 + (i % 2) as u64)))
    );
    l.add(0, "cancel j3 p").unwrap();
    let end = l.demand_marker("m");
    assert!(l.demand_edits_since(&start, &end).is_none());
    assert!(l.demand_edits_since(&mid, &end).unwrap().map(|(id, c)| (id, c.added)).eq([("j3", false)]));
    assert!(l.demand_edits_since(&mid, &l.demand_marker("other")).is_none());
}

#[test]
fn demand_history_is_bounded_and_never_crosses_makers_or_expiry() {
    use lines::Document;
    let mut l = Ledger::default();
    let proof = format!("check-{}", check::hash(b"has x"));
    for line in ["check 6861732078", "grant p 10000"] {
        l.add(0, line).unwrap();
    }
    let start = l.demand_marker("m");
    for i in 0..DEMAND_HISTORY {
        l.add(0, &format!("offer j{i} p {} m {proof}", 10 + i % 3)).unwrap();
    }
    let middle = l.demand_marker("m");
    let (n, mut changes) = l.demand_changes_since(&start, &middle).unwrap();
    assert_eq!(n, 0);
    assert!(
        changes
            .by_ref()
            .enumerate()
            .all(|(i, c)| c.proof == proof && c.assigned && c.reward.free == 10 + (i % 3) as u64 && c.added)
    );
    drop(changes);
    l.add(0, "cancel j0 p").unwrap();
    let last = l.demand_marker("m");
    assert!(l.demand_changes_since(&start, &last).is_none());
    assert!(l.demand_changes_since(&start, &middle).is_none());
    let (_, mut removed) = l.demand_changes_since(&middle, &last).unwrap();
    let c = removed.next().unwrap();
    assert!(!c.added && c.reward.free == 10 && c.proof == proof);
    assert!(removed.next().is_none());
    drop(removed);
    l.add(0, "season").unwrap();
    let after = l.demand_marker("m");
    assert!(l.demand_changes_since(&last, &after).is_none());
    assert!(l.demand_changes_since(&after, &l.demand_marker("other")).is_none());
}

#[test]
fn demand_runs_resume_inside_repeated_changes_and_preserve_fee_inputs() {
    use lines::Document;
    let mut l = Ledger::default();
    let proof = format!("check-{}", check::hash(b"has x"));
    for line in ["check 6861732078", "grant p 21", "deposit p 100000", "deposit q 100"] {
        l.add(0, line).unwrap();
    }
    let start = l.demand_marker("m");
    for i in 0..1024 {
        l.add(0, &format!("offer x{i} p 21 m {proof}")).unwrap();
    }
    let mid = l.demand_marker("m");
    assert_eq!(l.demand_changes.len(), 2);
    let mut runs = l.demand_runs_since(&start, &mid).unwrap().1;
    assert_eq!(runs.next().map(|(c, n)| (c.reward.free, n)), Some((21, 1)));
    assert_eq!(runs.next().map(|(c, n)| (c.reward.earned, n)), Some((21, 1023)));
    drop(runs);
    for i in 1024..1100 {
        l.add(0, &format!("offer x{i} p 21 m {proof}")).unwrap();
    }
    for line in [format!("offer public p 21 {proof}"), format!("offer other q 21 {proof}"), "cancel other q".into()] {
        l.add(0, &line).unwrap();
    }
    let end = l.demand_marker("m");
    let runs = l.demand_runs_since(&mid, &end).unwrap().1.map(|(c, n)| (n, c.assigned, c.added)).collect::<Vec<_>>();
    assert_eq!(runs, [(76, true, true), (1, false, true), (1, false, true), (1, false, false)]);
    assert_eq!(l.demand_changes_since(&mid, &end).unwrap().1.count(), 79);
    assert_eq!(l.demand_runs_since(&end, &end).unwrap().1.count(), 0);
}

#[test]
fn alternating_demand_resumes_at_every_offset_without_reordering_withdrawals() {
    use lines::Document;
    let mut l = Ledger::default();
    let proof = format!("check-{}", check::hash(b"has x"));
    for line in ["check 6861732078", "deposit p 100000", "deposit q 100000"] {
        l.add(0, line).unwrap();
    }
    let mut markers = Vec::new();
    for i in 0..1025 {
        markers.push(l.demand_marker("m"));
        let offer = if i % 2 == 0 { "p 21 m" } else { "q 22" };
        l.add(0, &format!("offer x{i} {offer} {proof}")).unwrap();
    }
    let end = l.demand_marker("m");
    assert_eq!(l.demand_changes.len(), 1);
    for (i, marker) in markers.iter().enumerate() {
        let mut ordered = l.demand_changes_since(marker, &end).unwrap().1;
        for j in i..1025 {
            let c = ordered.next().unwrap();
            assert_eq!(
                (c.payer.as_str(), c.assigned, c.reward.earned),
                if j % 2 == 0 { ("p", true, 21) } else { ("q", false, 22) }
            );
        }
        assert!(ordered.next().is_none());
        let mut counts = [0, 0];
        for (c, n) in l.demand_totals_since(marker, &end).unwrap().1 {
            counts[usize::from(c.payer == "q")] += n as usize;
        }
        assert_eq!(counts, [(1025 - i).div_ceil(2), (1025 - i) / 2]);
    }
    for line in ["cancel x0 p".to_owned(), format!("offer again p 21 m {proof}"), "cancel again p".to_owned()] {
        l.add(0, &line).unwrap();
    }
    let last = l.demand_marker("m");
    let changes = l.demand_totals_since(&end, &last).unwrap().1.map(|(c, n)| (c.added, n)).collect::<Vec<_>>();
    assert_eq!(changes, [(false, 1), (true, 1), (false, 1)]);
}

#[test]
fn demand_views_agree_with_ranked_pages_in_dense_sparse_and_payer_scans() {
    use lines::Document;
    let x = format!("sha256-{}", check::hash(b"x"));
    let y = format!("sha256-{}", check::hash(b"y"));
    for (many, sparse) in [(false, false), (false, true), (true, false)] {
        let mut l = Ledger::default();
        let payer = |i: usize| if many { format!("payer{i:04}") } else { "single".to_owned() };
        let id = |i: usize| format!("공유-주문-긴식별자-{i:04}");
        for i in 0..1024 {
            let p = payer(i);
            let by = if sparse && i % 64 != 0 {
                " other"
            } else if i % 2 == 0 {
                " m"
            } else {
                ""
            };
            let proof = if i % 3 == 0 { &x } else { &y };
            l.add(0, &format!("deposit {p} 100")).unwrap();
            l.add(0, &format!("offer {} {p} {}{by} {proof}", id(i), 10 + i % 17)).unwrap();
        }
        for stage in 0..3 {
            if stage == 1 {
                drop(l.parts());
            }
            if stage == 2 {
                l.add(0, &format!("cancel {} {}", id(0), payer(0))).unwrap();
                l.add(0, &format!("offer extra {} 25 {x}", payer(0))).unwrap();
            }
            l.settle();
            let expected: Vec<_> = merge(l.index("verify m", ""), l.index("proof", ""), |a, b| a.0 <= b.0).collect();
            for most in [0, 9, 10, 19, 26, u64::MAX] {
                for assigned in [true, false] {
                    let want = expected
                        .iter()
                        .filter(|(_, _, c)| c.by.is_empty() != assigned && c.amount <= most && c.payer != "m")
                        .map(|(_, id, c)| (std::borrow::Cow::Borrowed(id.as_str()), c.proof.as_str()));
                    assert!(l.proof_ids("m", assigned, most).eq(want.clone()));
                    let payers = want.clone().map(|(id, _)| l.active_claim(&id).unwrap().payer);
                    assert!(l.proof_offers("m", assigned, most).map(|(_, c)| c.payer).eq(payers));
                    let rewards = want.map(|(id, proof)| {
                        let reward = l.active_claim(&id).unwrap().reward;
                        (id, proof, reward)
                    });
                    assert!(l.proof_rewards("m", assigned, most).eq(rewards));
                }
            }
            for (public, assigned) in [(true, false), (false, true), (true, true)] {
                for who in ["m", "single", "payer0001"] {
                    let mut want = [false, true]
                        .into_iter()
                        .filter(|&side| if side { assigned } else { public })
                        .flat_map(|side| l.proof_offers(who, side, u64::MAX))
                        .map(|(id, c)| (id.into_owned(), c))
                        .collect::<Vec<_>>();
                    want.sort_by(|a, b| a.0.cmp(&b.0));
                    let rows = l.dense_offers(who, public, assigned, Some(usize::MAX)).unwrap();
                    assert!(rows.map(|(id, c)| (id.to_owned(), c)).eq(want));
                }
                assert!(l.dense_offers("m", public, assigned, Some(0)).is_none());
                assert_eq!(l.dense_offers("m", public, assigned, None).is_some(), !sparse);
            }
            let (grouped, all) = l.demand_views("m");
            assert_eq!(grouped, many);
            let mut actual = all.collect::<Vec<_>>();
            if grouped {
                assert!(actual.windows(2).all(|w| w[0].payer <= w[1].payer));
            }
            let mut borrowed = expected.iter().map(|(_, _, c)| c.borrowed()).collect::<Vec<_>>();
            for rows in [&mut borrowed, &mut actual] {
                rows.sort_by_key(|c| (c.payer, c.by, c.amount, c.proof));
            }
            assert_eq!(actual, borrowed);
            for i in [0, expected.len() / 2, expected.len() - 1] {
                let want = expected[i..].iter().map(|(pos, id, c)| (pos.clone(), id.clone(), c.borrowed()));
                assert!(l.proof_views("m", &expected[i].0).eq(want));
            }
        }
    }
}
