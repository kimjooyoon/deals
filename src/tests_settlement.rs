use super::*;

#[test]
fn appends_over_settled_offers_preserve_old_deadlines_and_proof_orders() {
    for pack in [false, true] {
        let (mut batch, mut each) = (ledger(), ledger());
        for line in [
            "deposit p 100000",
            "deposit m 10000",
            "deposit d 10000",
            "offer old p 20",
            "claim old m",
            "offer drop p 10",
            "offer keep p 10",
            "offer prior p 10",
            "claim prior m",
            "dispute prior d",
        ] {
            add(&mut batch, line).unwrap();
            add(&mut each, line).unwrap();
        }
        drop(batch.parts());
        let put = |a: &mut Ledger, b: &mut Ledger, line: &str| {
            a.add(0, line).unwrap();
            add(b, line).unwrap();
        };
        let proof = sha(b"x");
        for i in 0..2048 {
            let suffix = match i % 3 {
                0 => format!(" sha256-{proof}"),
                1 => format!(" m sha256-{proof}"),
                _ => String::new(),
            };
            put(&mut batch, &mut each, &format!("offer job{i} p 10{suffix}"));
        }
        if pack {
            drop(batch.parts());
        }
        for line in [
            "cancel drop p",
            "prove job0 m 78",
            "reuse job1 m job0",
            "claim job2 m",
            "dispute job2 d",
            "offer late p 10 m",
        ] {
            put(&mut batch, &mut each, line);
        }
        for _ in 0..WINDOW {
            put(&mut batch, &mut each, "day");
        }
        batch.settle();
        for list in
            ["of p", "of m", "mine p", "offers", "proof", "verify m", "work", "for m", "disputes", "in d", "due"]
        {
            assert!(batch.list(list, "").eq(each.list(list, "")), "{pack} {list}");
        }
        assert_eq!(batch.claims(), each.claims());
        assert_eq!(all(batch.places()), all(each.places()));
        assert_eq!(batch.find("old").unwrap().phase, Phase::Paid);
    }
}

#[test]
fn bulk_payment_removes_only_matching_compressed_ids() {
    let prefix = "shared-deadline-market-";
    let mut l = ledger();
    for line in settlement_input(1024, "day", 0).replace(" c", &format!(" {prefix}")).lines() {
        l.add(0, line).unwrap();
    }
    l.settle();
    drop(l.parts());
    for line in ["deposit ann 1000", "offer a ann 10", "offer z ann 10", &format!("offer {prefix}keep ann 10"), "day"] {
        add(&mut l, line).unwrap();
    }
    let ids: Vec<_> = l.list("offers", "").map(|(_, id, _)| id.to_string()).collect();
    assert_eq!(ids, ["a", &format!("{prefix}keep"), "z"]);
    assert_eq!(l.list("of ann", "").count(), 3);
    assert_eq!(l.list("due", "").count(), 0);
    assert_eq!(l.find(&format!("{prefix}0")).unwrap().phase, Phase::Paid);
}

#[test]
fn multi_project_settlement_keeps_interleaved_survivors() {
    let mut batch = ledger();
    let mut plain = ledger();
    for l in [&mut batch, &mut plain] {
        l.add(0, "deposit p 1000000").unwrap();
        l.add(0, "deposit m 1000000").unwrap();
    }
    for i in 0..1024 {
        let id = format!("project-{:03}-공동주문-{i:04}", i % 64);
        for line in [format!("offer {id} p 10 m"), format!("claim {id} m")] {
            batch.add(0, &line).unwrap();
            add(&mut plain, &line).unwrap();
        }
    }
    batch.settle();
    drop(batch.parts());
    drop(plain.parts());
    for i in 0..64 {
        for id in [format!("project-{i:03}-공동주문-keep"), format!("project-{i:03}-힣")] {
            let line = format!("offer {id} p 10");
            add(&mut batch, &line).unwrap();
            add(&mut plain, &line).unwrap();
        }
    }
    for _ in 0..WINDOW {
        add(&mut batch, "day").unwrap();
        add(&mut plain, "day").unwrap();
    }
    assert_eq!(batch.list("offers", "").count(), 128);
    assert_eq!(batch.list("due", "").count(), 0);
    for list in ["of p", "mine p", "offers", "work"] {
        assert!(batch.list(list, "").eq(plain.list(list, "")));
    }
    assert_eq!(all(batch.places()), all(plain.places()));
    assert_eq!(ask(&batch, "audit", ""), ask(&plain, "audit", ""));
}

#[test]
fn ranked_deadlines_keep_survivors_and_release_all_paid_ids() {
    for extra in [0, 1, 1100] {
        let mut batch = ledger();
        let mut plain = ledger();
        for l in [&mut batch, &mut plain] {
            l.add(0, "deposit p 1000000").unwrap();
            l.add(0, "deposit m 1000000").unwrap();
        }
        for i in 0..1024 + extra {
            let id = format!("{i:06}-payment-with-long-id");
            let event = format!("offer {id} p 10 m");
            batch.add(0, &event).unwrap();
            add(&mut plain, &event).unwrap();
            if i < 1024 {
                let event = format!("claim {id} m");
                batch.add(0, &event).unwrap();
                add(&mut plain, &event).unwrap();
            }
        }
        batch.settle();
        drop(batch.parts());
        for _ in 0..WINDOW {
            add(&mut batch, "day").unwrap();
            add(&mut plain, "day").unwrap();
        }
        for l in [&mut batch, &mut plain] {
            add(l, "offer after p 10").unwrap();
        }
        assert_eq!(batch.list("offers", "").count(), extra + 1);
        for name in ["of p", "due", "of m", "mine p", "for m", "offers", "work"] {
            assert!(batch.list(name, "").eq(plain.list(name, "")), "{name} {extra}");
        }
        assert_eq!(all(batch.places()), all(plain.places()));
        assert_eq!(ask(&batch, "audit", ""), ask(&plain, "audit", ""));
    }
}

#[test]
fn pooled_and_literal_proofs_survive_reload_cancellation_and_payment() {
    let folder = std::env::temp_dir().join(format!("proof-pool-{}", std::process::id()));
    std::fs::create_dir(&folder).unwrap();
    let path = folder.join("market.deals");
    let cache = folder.join("cache");
    let open = || Store::<Ledger>::with_keys(path.to_str().unwrap(), folder.join("keys")).with_cache(cache.clone());
    let proofs: Vec<_> = (0..65u8).map(|v| format!("sha256-{}", sha(&[v]))).collect();
    let mut data = String::from("deposit p 1000000\noffer manual p 20\n");
    for i in 0..4096 {
        data += &format!("offer job.{i:04} p 20 {}\n", proofs[i % 65]);
    }
    std::fs::write(&path, data).unwrap();
    let verify = |closed: usize| {
        let mut store = open();
        let ledger = store.read().unwrap();
        let all = ledger.claims();
        assert_eq!(all.len(), 4097);
        assert!(ledger.active_claim("manual").unwrap().proof.is_empty());
        for i in 0..4096 {
            let id = format!("job.{i:04}");
            let proof = &proofs[i % 65];
            assert_eq!(all[&id].proof.as_str(), proof);
            assert_eq!(ledger.find(&id).unwrap().proof.as_str(), proof);
            assert_eq!(ledger.active_claim(&id).map(|c| c.proof), (i >= closed).then_some(proof.as_str()));
        }
        assert_eq!(ledger.called("job").count(), 4096);
    };
    verify(0);
    assert!(std::fs::read_dir(&cache).unwrap().flatten().any(|f| f.path().extension().is_some_and(|e| e == "lines")));
    verify(0);
    let mut changes = String::new();
    for i in 0..65 {
        changes +=
            &format!("prove job.{i:04} m {i:02x}\nreuse job.{:04} m job.{i:04}\ncancel job.{:04} p\n", i + 65, i + 130);
    }
    open().add(&changes).unwrap();
    verify(195);
    std::fs::remove_dir_all(&cache).unwrap();
    verify(195);
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn interleaved_deadlines_survive_two_bulk_days_during_replay() {
    use crate::ledger::FAIL_ARCHIVE;
    let (mut batch, mut each) = (ledger(), ledger());
    let mut both = |line: &str| {
        batch.add(0, line).unwrap();
        add(&mut each, line).unwrap();
    };
    both("deposit payer 100000");
    both("deposit maker 300000");
    for group in 0..3 {
        for i in (0..1024).rev() {
            let id = format!("scheduled-report-{i:04}-{group}");
            both(&format!("offer {id} payer 10 maker"));
            if group < 2 {
                both(&format!("claim {id} maker"));
            }
        }
        if group == 0 {
            both("day");
        }
    }
    for _ in 2..WINDOW {
        both("day");
    }
    assert_eq!(batch.day, WINDOW - 1);
    assert_eq!(batch.list("due", "").count(), 2048);
    for left in [1024, 0] {
        drop(batch.parts());
        let before = batch.audited_balances();
        FAIL_ARCHIVE.set(1024);
        assert!(batch.add(0, "day").unwrap_err().contains("injected archive error"));
        assert_eq!(batch.audited_balances(), before);
        batch.add(0, "day").unwrap();
        add(&mut each, "day").unwrap();
        assert_eq!(batch.list("due", "").count(), left);
        assert_eq!(batch.claims(), each.claims());
        assert_eq!(all(batch.places()), all(each.places()));
    }
    batch.settle();
    for list in ["due", "of payer", "mine payer", "for maker", "offers"] {
        assert!(batch.list(list, "").eq(each.list(list, "")), "{list}");
    }
}

#[test]
fn payment_runs_match_individual_credits_across_history_and_product_boundaries() {
    let mut batch = ledger();
    let mut each = ledger();
    for l in [&mut batch, &mut each] {
        for who in ["p", "q", "r", "m", "n"] {
            l.add(0, &format!("grant {who} 111")).unwrap();
            l.add(0, &format!("deposit {who} 1000000")).unwrap();
        }
        for event in ["pay q m 13 prev", "pay r n 19 before", "pay r m 25 old"] {
            l.add(0, event).unwrap();
        }
        for i in 0..1100 {
            let payer = ["p", "q", "r"][i / 37 % 3];
            let maker = if i / 19 % 2 == 0 { "m" } else { "n" };
            let suffix = ["", ".a", ".nested.a", ".b"][i / 13 % 4];
            let id = format!("k{i:04}{suffix}");
            l.add(0, &format!("offer {id} {payer} {} {maker}", 11 + i % 41)).unwrap();
            l.add(0, &format!("claim {id} {maker}")).unwrap();
        }
        l.settle();
        drop(l.parts());
        for _ in 1..WINDOW {
            l.add(0, "day").unwrap();
        }
        l.add(0, "offer keep p 23").unwrap();
    }
    batch.settle();
    let ids = ["k0000", "k0013.a", "k0026.nested.a", "k0000", "keep"];
    let a = batch.watch_prefixed_phases("", &ids, "before").0;
    let b = each.watch_prefixed_phases("", &ids, "before").0;
    add(&mut batch, "day").unwrap();
    add(&mut each, "day").unwrap();
    assert_eq!(batch.phase_changes(&a, "after").unwrap().1, each.phase_changes(&b, "after").unwrap().1);
    assert_eq!(batch.claims(), each.claims());
    assert_eq!(all(batch.places()), all(each.places()));
    assert_eq!(ask(&batch, "audit", ""), ask(&each, "audit", ""));
    for payer in ["p", "q", "r"] {
        assert_eq!(batch.usage(payer), each.usage(payer));
        assert!(batch.bought(payer).eq(each.bought(payer)));
    }
    for maker in ["m", "n"] {
        for product in ["", "a", "b"] {
            assert!(batch.ordered(maker, product).eq(each.ordered(maker, product)));
        }
    }
}
