use super::*;

#[test]
fn many_offers_hide_nothing() {
    let mut ledger = Ledger::default();
    let mut put = |line: &str| add(&mut ledger, line).unwrap();
    put("deposit mal 1000");
    put("deposit ann 1000");
    (0..120).for_each(|n| put(&format!("offer a{n:03} mal 2")));
    put("offer z ann 100");
    assert!(crate::todo(&ledger, "bob").next().is_none(), "bob can't pay a bond");
    add(&mut ledger, "deposit bob 1000").unwrap();
    assert_eq!(crate::todo(&ledger, "bob").next().unwrap().0, "claim z bob");
    for (first, count) in [("offers", 121), ("balance mal", 120)] {
        let (mut question, mut seen) = (first.to_string(), Vec::new());
        loop {
            let (name, argument) = question.split_once(' ').unwrap_or((&question, ""));
            let answer = ask(&ledger, name, argument);
            let Value::Array(mut claims) = answer.get("held").cloned().unwrap_or(answer) else { panic!() };
            let more = claims.pop_if(|last| last.get("more").is_some());
            seen.extend(claims.iter().map(|claim| claim["claim"].to_string()));
            let Some(more) = more else { break };
            question = more["more"].as_str().unwrap().to_string();
        }
        seen.sort();
        seen.dedup();
        assert_eq!(seen.len(), count, "{first}");
    }
}

#[test]
fn offers_are_seen_by_who_can_take_them() {
    let hash = format!("sha256-{}", "0".repeat(64));
    let text =
        format!("deposit ann 1000\noffer a ann 9 bob\noffer b ann 7 {hash}\noffer c ann 8 bob {hash}\noffer d ann 6");
    let ledger = run(&text);
    let seen = |who: &str, proof| ledger.offers(who, proof, u64::MAX).map(|(id, _)| id).collect::<String>();
    assert_eq!(
        ["bob", "eve", "ann"].map(|who| (seen(who, false), seen(who, true))),
        [("ad".into(), "cb".into()), ("d".into(), "b".into()), (String::new(), String::new()),]
    );
}

#[test]
fn nothing_that_can_be_done_is_left_out() {
    let (mut dice, mut seen) = (lines::dice::Dice(5), std::collections::BTreeSet::new());
    for _ in 0..1500 {
        let mut ledger = ledger();
        _ = ["judge u3", "judge u4"].map(|line| add(&mut ledger, line).unwrap());
        for _ in 0..80 {
            let (a, b, c, n) = (dice.roll(5), dice.roll(5), dice.roll(6), 2 + dice.roll(20));
            let line = match dice.roll(12) {
                0 => format!("deposit u{a} 100"),
                1 | 2 => format!("offer c{c} u{b} {n}"),
                3 => format!("offer c{c} u{b} {n} u{a}"),
                4 | 5 => format!("claim c{c} u{a}"),
                6 => format!("dispute c{c} u{a}"),
                7 => format!("{} c{c} u{a}", ["clear", "refute", "cancel"][dice.roll(3) as usize]),
                _ => "day".into(),
            };
            _ = add(&mut ledger, &line);
        }
        for who in ["u0", "u1", "u2", "u3", "u4"] {
            let said: Vec<String> = crate::todo(&ledger, who).map(|(event, _)| event).collect();
            for (id, claim) in ledger.claims() {
                let (is_payer, waited) = (claim.payer == who, ledger.day - claim.since);
                let is_late = waited >= if claim.by.is_empty() { WINDOW } else { 1 };
                for (event, is_wanted) in [
                    (format!("claim {id} {who}"), true),
                    (format!("clear {id} {who}"), true),
                    (format!("refute {id} {who}"), true),
                    (format!("dispute {id} {who}"), is_payer),
                    (
                        format!("cancel {id} {who}"),
                        is_payer && is_late || claim.by == who && ledger.check(&format!("claim {id} {who}")).is_err(),
                    ),
                ] {
                    let can = ledger.check(&event).is_ok();
                    assert_eq!(said.contains(&event), can && is_wanted, "{event} for {who}: {claim:?}");
                    if can && is_wanted {
                        seen.insert(event.split(' ').next().unwrap().to_string());
                    }
                }
            }
        }
    }
    assert_eq!(seen.len(), 5, "{seen:?}");
}

#[test]
fn work_matches_a_full_scan_as_funds_and_claims_change() {
    let proof = format!("sha256-{}", sha(b"a"));
    let mut ledger = run("deposit ann 50000\ndeposit bob 1000\ndeposit eve 100");
    for i in 0..300 {
        let maker = ["", " bob", " eve"][i % 3];
        let rule = if i % 2 == 0 { format!(" {proof}") } else { String::new() };
        add(&mut ledger, &format!("offer job{i} ann {}{maker}{rule}", 2 + i % 7)).unwrap();
    }
    for line in [
        "offer self bob 12",
        "withdraw bob 976",
        "claim job1 bob",
        "prove job4 bob 61",
        "cancel job10 ann",
        "deposit bob 32",
        "day",
    ] {
        add(&mut ledger, line).unwrap();
        let claims = ledger.claims();
        for who in ["bob", "eve", "ann", "new"] {
            let mut expected = claims
                .iter()
                .filter(|(id, c)| {
                    if c.proof.is_empty() {
                        ledger.check(&format!("claim {id} {who}")).is_ok()
                    } else {
                        ledger.check(&format!("prove {id} {who} 61")).is_ok()
                    }
                })
                .collect::<Vec<_>>();
            expected.sort_by_key(|(_, c)| (std::cmp::Reverse(c.amount), c.proof.is_empty(), c.by.is_empty()));
            let actual = ledger.work(who).map(|(id, _)| id.to_string()).collect::<Vec<_>>();
            assert!(actual.iter().eq(expected.iter().map(|(id, _)| *id)), "{who} after {line}");
        }
    }
}

#[test]
fn assigned_jobs_keep_their_combined_cursor_and_public_price_cutoff() {
    let proof = format!("sha256-{}", sha(b"a"));
    let ledger = run(&format!(
        "deposit ann 200\noffer a ann 10 bob\noffer b ann 10 bob {proof}\noffer c ann 9 bob\noffer d ann 8 bob {proof}\noffer e ann 7"
    ));
    let all = ledger.list("for bob", "").collect::<Vec<_>>();
    assert_eq!(all.iter().map(|(_, id, _)| id.as_str()).collect::<String>(), "abcd");
    for (i, (cursor, ..)) in all.iter().enumerate() {
        let rest = ledger.list("for bob", cursor).map(|(_, id, _)| id).collect::<String>();
        assert_eq!(rest, &"abcd"[i..]);
    }
    assert_eq!(ledger.offers("bob", false, 0).map(|(id, _)| id).collect::<String>(), "ac");
    assert_eq!(ledger.work("bob").map(|(id, _)| id).collect::<String>(), "bd");
    assert_eq!(
        crate::todo(&ledger, "bob").map(|(event, _)| event).collect::<Vec<_>>(),
        ["cancel a bob", "cancel c bob"]
    );
}

#[test]
fn initial_lists_match_incremental_updates_across_settlement() {
    let proof = format!("sha256-{}", sha(b"a"));
    for count in [1023, 1024, 1025] {
        let (mut batch, mut each) = (ledger(), ledger());
        let mut put = |line: &str| {
            batch.add(0, line).unwrap();
            add(&mut each, line).unwrap();
        };
        put("deposit payer 100000");
        put("deposit bob 1000");
        for i in 0..count {
            let maker = if i % 3 == 0 { "" } else { " bob" };
            let rule = if i % 2 == 0 { format!(" {proof}") } else { String::new() };
            put(&format!("offer j{i} payer {}{maker}{rule}", 10 + i % 7));
        }
        let duplicate = "offer j1 payer 99";
        assert!(batch.add(0, duplicate).unwrap_err().contains("already"));
        batch.parts();
        assert!(batch.add(0, duplicate).unwrap_err().contains("already"));
        batch.add(0, "offer z payer 20").unwrap();
        add(&mut each, "offer z payer 20").unwrap();
        batch.parts();
        assert_eq!(batch.claims(), each.claims());
        assert_eq!(has(&batch, "payer"), has(&each, "payer"));
        batch.settle();
        for line in [
            "cancel j1 payer",
            "prove j2 bob 61",
            "claim j3 bob 61",
            "day",
            "day",
            "day",
            "day",
            "day",
            "day",
            "day",
            "offer j1b payer 11",
        ] {
            add(&mut batch, line).unwrap();
            add(&mut each, line).unwrap();
            for name in ["offers", "for bob", "of payer", "work", "proof", "due", "mine payer"] {
                assert!(batch.list(name, "").eq(each.list(name, "")), "{count} {line} {name}");
            }
            assert!(batch.work("bob").eq(each.work("bob")));
        }
        assert_eq!(batch.claims(), each.claims());
        assert_eq!(batch.find("j3").unwrap().phase, Phase::Paid);
        assert_eq!(has(&batch, "bob"), has(&each, "bob"));
    }
}

#[test]
fn rebuilding_lists_keeps_deadlines_live_before_and_after_a_snapshot() {
    let (mut batch, mut each) = (ledger(), ledger());
    let put = |a: &mut Ledger, b: &mut Ledger, line: &str| {
        a.add(0, line).unwrap();
        add(b, line).unwrap();
    };
    for line in ["deposit payer 50000", "deposit bob 5000", "deposit dan 5000"] {
        put(&mut batch, &mut each, line);
    }
    for n in 0..1100 {
        put(&mut batch, &mut each, &format!("offer j{n} payer 10"));
    }
    for line in ["claim j0 bob", "claim j1 bob", "dispute j1 dan", "cancel j2 payer"] {
        put(&mut batch, &mut each, line);
    }
    drop(batch.parts());
    for _ in 0..WINDOW {
        put(&mut batch, &mut each, "day");
    }
    assert_eq!(batch.find("j0").unwrap().phase, Phase::Paid);
    put(&mut batch, &mut each, "claim j3 bob");
    put(&mut batch, &mut each, "dispute j3 payer");
    put(&mut batch, &mut each, "claim j4 bob");
    for day in 0..=JUDGE_WINDOW {
        if day > 0 {
            put(&mut batch, &mut each, "day");
        }
        batch.settle();
        if day == 0 {
            drop(batch.parts());
        }
        for name in ["due", "of bob", "of payer", "mine payer", "in payer", "in dan", "disputes", "offers", "work"] {
            assert!(batch.list(name, "").eq(each.list(name, "")), "{day} {name}");
        }
        assert_eq!(batch.claims(), each.claims());
        assert_eq!(all(batch.places()), all(each.places()));
    }
}

#[test]
fn payer_order_covers_the_same_candidates_and_avoids_sparse_scans() {
    let proof = format!("sha256-{}", sha(b"x"));
    let mut l = ledger();
    assert!(!l.demand_views("maker").0);
    for i in 0..80 {
        let name = format!("p{i}");
        add(&mut l, &format!("deposit {name} 100")).unwrap();
        add(&mut l, &format!("offer a{i} {name} 10 {proof}")).unwrap();
        add(&mut l, &format!("offer b{i} {name} 20 maker {proof}")).unwrap();
        if i % 5 == 0 {
            add(&mut l, &format!("cancel a{i} {name}")).unwrap();
        }
    }
    for line in [
        "deposit maker 500".to_string(),
        format!("offer self maker 5 {proof}"),
        format!("offer other maker 5 rival {proof}"),
        "offer judged maker 10".to_string(),
        "claim judged p1".to_string(),
    ] {
        add(&mut l, &line).unwrap();
    }
    let (indexed, jobs) = l.demand_views("maker");
    assert!(indexed);
    let mut actual = jobs.collect::<Vec<_>>();
    assert!(actual.windows(2).all(|w| w[0].payer <= w[1].payer));
    let mut expected = l.proof_views("maker", "").map(|(_, _, claim)| claim).collect::<Vec<_>>();
    for claims in [&mut actual, &mut expected] {
        claims.sort_by_key(|c| (c.payer, c.amount));
    }
    assert_eq!(actual, expected);
    assert!(!l.demand_views("rival").0);
    assert!(!l.demand_views("stranger").0);
}

#[test]
fn small_proof_sets_do_not_need_the_payer_index() {
    let mut l = ledger();
    let proof = format!("sha256-{}", sha(b"content"));
    for i in 0..128 {
        let audience = if i % 2 == 0 { " maker" } else { "" };
        add(&mut l, &format!("deposit p{i} 10")).unwrap();
        add(&mut l, &format!("offer j{i} p{i} 10{audience} {proof}")).unwrap();
        if i == 126 {
            assert!(!l.demand_views("maker").0);
        }
    }
    let (indexed, jobs) = l.demand_views("maker");
    assert!(indexed);
    assert_eq!(jobs.count(), 128);
    assert!(!l.demand_views("other").0);
    add(&mut l, "cancel j0 p0").unwrap();
    assert!(!l.demand_views("maker").0);
    assert_eq!(l.proof_views("maker", "").count(), 127);
}

#[test]
fn grouped_proofs_follow_shared_ids_and_new_outliers() {
    let mut l = ledger();
    let proof = format!("sha256-{}", crate::hash(b"x"));
    for i in 0..256 {
        l.add(0, &format!("deposit payer{i} 10000")).unwrap();
    }
    for i in 0..1024 {
        l.add(0, &format!("offer market-2026-shared-{i} payer{} 10 {proof}", i % 256)).unwrap();
    }
    l.settle();
    drop(l.parts());
    for id in ["alpha", "zulu"] {
        add(&mut l, &format!("offer {id} payer0 10 maker {proof}")).unwrap();
    }
    let (indexed, jobs) = l.demand_views("maker");
    assert!(indexed);
    let mut grouped = jobs.collect::<Vec<_>>();
    let mut ranked = l.proof_views("maker", "").map(|(_, _, c)| c).collect::<Vec<_>>();
    assert_eq!(ranked.len(), 1026);
    for rows in [&mut grouped, &mut ranked] {
        rows.sort_by(|a, b| (&a.payer, &a.by).cmp(&(&b.payer, &b.by)));
    }
    assert_eq!(grouped, ranked);
}
