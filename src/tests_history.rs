use super::*;

#[test]
fn a_product_is_known_by_what_came_of_its_orders() {
    let deal = |id: &str| format!("offer {id} bob 100 ann\nclaim {id} ann\n");
    let week = "day\n".repeat(WINDOW as usize);
    let text = format!("deposit ann 900\ndeposit bob 900\njudge carl\n{}", deal("n.p"));
    let one = |id: &str, phase: &str| (id.to_string(), phase.to_string(), 100);
    assert!(ended(&run(&text), "ann", "p").is_empty(), "the week isn't over");
    let ledger =
        run(&format!("{text}{week}{}dispute m.1.p bob\nrefute m.1.p carl\n{}{week}", deal("m.1.p"), deal("n.q")));
    assert_eq!(ended(&ledger, "ann", "p"), [one("m.1.p", "Refuted"), one("n.p", "Paid")]);
    assert_eq!(ended(&ledger, "ann", "q"), [one("n.q", "Paid")]);
    assert!(
        ended(&ledger, "ann", "n").is_empty()
            && ended(&ledger, "ann", "1.p").is_empty()
            && ended(&ledger, "bob", "p").is_empty()
    );
    assert_eq!(["p", "q", "ann"].map(|name| ledger.failed("ann", name)), [1, 0, 0]);
}

#[test]
fn everyone_signs_what_is_theirs() {
    let file = std::env::temp_dir().join(format!("deals-{}", std::process::id()));
    let (path, ours) = (file.to_str().unwrap(), file.with_extension("keys"));
    let theirs = file.with_extension("eve");
    let mut store = Store::<Ledger>::with_fixture_keys(path, ours.clone());
    assert!(store.key("bank").unwrap().1);
    for who in ["ann", "bob"] {
        let (statement, _) = store.key(who).unwrap();
        store.add(&statement).unwrap();
    }
    let mut eve = Store::<Ledger>::with_fixture_keys(path, theirs.clone());
    let (statement, _) = eve.key("eve").unwrap();
    store.add(&statement).unwrap();
    _ = ["grant ann 100", "judge bob", "pay ann eve 50"].map(|line| store.add(line).unwrap());
    for line in ["grant eve 100", "judge eve", "pay ann eve 5", "season", "day", "offer x ann 5", "withdraw ann 1"] {
        assert!(eve.add(line).unwrap_err().contains("has to sign this") || line.starts_with("withdraw"), "{line}");
    }
    eve.add("pay eve bob 20").unwrap();
    let before = std::fs::read(&file).unwrap();
    let mut replay = Store::<Ledger>::with_keys(path, ours.clone());
    replay.read().unwrap();
    assert_eq!(replay.add("pay ann bob 1").unwrap_err(), "pqc_activation_required");
    assert_eq!(std::fs::read(&file).unwrap(), before);
    let text = std::fs::read_to_string(&file).unwrap();
    let paid = text.lines().find(|line| line.starts_with("pay ann")).unwrap();
    std::fs::write(&file, format!("{text}{paid}\n")).unwrap();
    assert!(store.read().is_err());
    std::fs::remove_file(&file).unwrap();
    _ = [ours, theirs].map(|folder| std::fs::remove_dir_all(folder).unwrap());
}

#[test]
fn wrong_lines_are_refused() {
    let ledger = run("# a comment\n\ndeposit ann 100 # another");
    for line in [
        "steal ann 5",
        "grant ann",
        "grant ann 0",
        "grant ann -1",
        "grant ann 1.5",
        "grant ann 99999999999999999999999",
        "grant a/b 5",
        "pay ann ann 5",
        "pay ann bob 101",
        "pay bob ann 5",
        "withdraw ann 101",
        "day 5",
    ] {
        refused(&ledger, line);
    }
}

#[test]
fn what_ended_unpaid_is_no_praise() {
    let bought = |season: &str| {
        let days = "day\n".repeat(WINDOW as usize);
        let events = format!("grant bob 100\ndeposit ann 500\noffer c.p bob 100\nclaim c.p ann\n{season}{days}");
        ended(&run(&events), "ann", "p").iter().map(|(.., amount)| amount).sum::<u64>()
    };
    assert_eq!((bought(""), bought("season\n")), (100, 0));
}

#[test]
fn who_lets_an_offer_wait_is_remembered() {
    let start = "deposit ann 100\ndeposit bob 100\noffer n.p ann 10 bob\noffer n.q ann 10\n";
    let at_once = run(&format!("{start}cancel n.p ann\nday\ncancel n.q ann"));
    assert!(
        ended(&at_once, "bob", "p").is_empty() && ended(&at_once, "", "q").is_empty(),
        "nobody waited for Bob, and anybody could take the other"
    );
    let waited = run(&format!("{start}day"));
    let todo: Vec<String> = crate::todo(&waited, "ann").map(|(event, _)| event).collect();
    assert_eq!(todo, ["cancel n.p ann"]);
    let cancelled = run(&format!("{start}day\ncancel n.p ann"));
    assert_eq!(has(&cancelled, "ann"), (0, 90), "only the other offer holds anything");
    assert_eq!(ended(&cancelled, "bob", "p"), [("n.p".to_string(), "Ignored".to_string(), 10)]);
    assert_eq!(cancelled.failed("bob", "p"), 1);
}

#[test]
fn what_is_over_is_known_for_ever() {
    let folder = std::env::temp_dir().join(format!("deals-over-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let file = folder.join("market.deals").display().to_string();
    let store = || lines::Store::<Ledger>::with_keys(&file, folder.join("keys")).with_cache(folder.join("cache"));
    let deals = |n: u32| format!("offer n.{n}.p ann 5 bob\noffer m.{n}.p eve 5 bob\ncancel n.{n}.p ann\n");
    let text: String = (0..1000).map(deals).collect();
    let lost = "judge jo\ndeposit dan 99\ndeposit cy 99\noffer y dan 5 cy\nclaim y cy\ndispute y dan\nrefute y jo\n";
    std::fs::write(
        &file,
        format!(
            "deposit ann 100\ndeposit bob 99\ndeposit eve 9000\noffer x eve 5 bob\nclaim x bob\ndispute x eve\n{lost}{text}"
        ),
    )
    .unwrap();
    let (claims, places) = {
        let mut first = store();
        let ledger = first.read().unwrap();
        (ledger.claims(), ledger.places().collect::<Vec<_>>())
    };
    let mut again = store();
    let ledger = again.read().unwrap();
    assert!(
        claims.len() == 2002
            && ledger.undecided("eve") == 1
            && ledger.lost("cy") == 1
            && ledger.claims() == claims
            && places.len() > 1000
            && ledger.places().eq(places)
            && ledger.list("offers", "").count() == 1000
    );
    assert_eq!(ledger.bought("ann").map(|(id, _)| id).next(), Some("n.999.p".into()));
    assert!(ledger.bought("eve").next().is_none());
    let called = |start: &str| ledger.called(start).count();
    assert_eq!((called("n"), called("m"), called("n.7"), called("n.7.p"), called("")), (1000, 1000, 1, 1, 0));
    refused(ledger, "offer n.5.p ann 5 bob");
    refused(ledger, "claim n.5.p bob");
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn usage_follows_other_writers_many_payers_and_replacement() {
    let folder = std::env::temp_dir().join(format!("deals-usage-{}", std::process::id()));
    std::fs::create_dir(&folder).unwrap();
    let path = folder.join("market.deals");
    let open =
        || Store::<Ledger>::with_keys(path.to_str().unwrap(), folder.join("keys")).with_cache(folder.join("cache"));
    let proof = sha(b"a");
    let work = |id: &str, payer: &str| format!("offer {id} {payer} 10 sha256-{proof}\nprove {id} bob 61\n");
    let mut writer = open();
    let mut reader = open();
    writer.add("deposit ann 100\npay ann bob 5 transfer").unwrap();
    assert_eq!(reader.read().unwrap().usage("ann")["paid_jobs"], 0);
    writer.add(&work("a", "ann")).unwrap();
    let l = reader.read().unwrap();
    assert_eq!(l.usage("ann")["gross_rewards"], 10);
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| assert_eq!(l.usage("ann")["paid_jobs"], 1));
        }
    });
    assert!(reader.add(&format!("{}withdraw ann 500", work("b", "ann"))).is_err());
    assert_eq!(reader.read().unwrap().usage("ann")["paid_jobs"], 1);
    writer.add(&format!("day\n{}", work("b", "ann"))).unwrap();
    assert_eq!(reader.read().unwrap().usage("ann")["last_paid_day"], 1);
    let many: String =
        (0..300).map(|i| format!("deposit u{i} 10\n{}", work(&format!("task{i}"), &format!("u{i}")))).collect();
    writer.add(&many).unwrap();
    let l = reader.read().unwrap();
    for i in (0..300).chain((0..300).rev()) {
        assert_eq!(l.usage(&format!("u{i}"))["gross_rewards"], 10);
    }
    assert_eq!(l.usage("ann")["paid_jobs"], 2);
    drop(writer);
    assert_eq!(open().read().unwrap().usage("ann"), l.usage("ann"));
    std::fs::write(&path, "deposit ann 100\n").unwrap();
    assert_eq!(
        reader.read().unwrap().usage("ann"),
        json!({"payer":"ann","day":0,"paid_jobs":0,"gross_rewards":0,"last_paid_day":null})
    );
    drop(reader);
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn payout_remembers_the_reward_split_even_after_spending_and_expiry() {
    let hash = sha(b"x");
    for gross in [2u64, 3, 19, 20, 21, 99, 100, 101] {
        for free in 0..=gross {
            let mut l = ledger();
            if free > 0 {
                add(&mut l, &format!("grant p {free}")).unwrap();
            }
            if free < gross {
                add(&mut l, &format!("deposit p {}", gross - free)).unwrap();
            }
            add(&mut l, &format!("offer job p {gross} sha256-{hash}")).unwrap();
            assert_eq!(l.find("job").unwrap().payout(), None);
            add(&mut l, "prove job maker 78").unwrap();
            let got = l.find("job").unwrap();
            let paid = got.payout().unwrap();
            assert_eq!(paid.free, free.saturating_sub(fee(gross)));
            assert_eq!(paid.sum(), gross - fee(gross));
            assert_eq!(paid, l.purse(&Place::Person("maker".into())));
            assert_eq!(got.reward, Purse::default());
            if paid.earned > 0 {
                add(&mut l, &format!("withdraw maker {}", paid.earned)).unwrap();
            }
            add(&mut l, "season").unwrap();
            assert_eq!(has(&l, "maker"), (0, 0));
            assert_eq!(l.bought("p").next().unwrap().1.payout(), Some(paid));
        }
    }
}

#[test]
fn paid_work_excludes_bonds_transfers_and_rewards_expired_before_settlement() {
    let base = "grant p 8\ndeposit p 50\ndeposit maker 100\noffer job p 21\nclaim job maker";
    for end in ["accept job p", "day\nday\nday\nday\nday\nday\nday"] {
        for (before, expected) in [("", Purse { free: 6, earned: 13 }), ("season\n", Purse { free: 0, earned: 12 })] {
            let l = run(&format!("{base}\n{before}{end}"));
            let c = l.find("job").unwrap();
            assert_eq!(c.payout(), Some(expected));
            assert_eq!(has(&l, "maker"), (expected.free, 100 + expected.earned));
        }
    }
    let l = run(
        "grant p 10\ndeposit maker 100\noffer job p 10\nclaim job maker\nseason\naccept job p\npay maker p 10 gift",
    );
    assert_eq!(l.find("job").unwrap().payout(), Some(Purse::default()));
    assert_eq!(l.find("gift").unwrap().payout(), None);
}

#[test]
fn largest_offer_fits_a_receipt() {
    let mut l = ledger();
    let hash = sha(b"x");
    add(&mut l, "grant p 1000000000").unwrap();
    assert!(add(&mut l, &format!("offer big p 1000000001 sha256-{hash}")).is_err());
    add(&mut l, &format!("offer job p 1000000000 sha256-{hash}")).unwrap();
    add(&mut l, "prove job maker 78").unwrap();
    let paid = l.find("job").unwrap().payout().unwrap();
    assert_eq!(paid, Purse { free: 1_000_000_000 - fee(1_000_000_000), earned: 0 });
    assert_eq!(paid, l.purse(&Place::Person("maker".into())));
}

#[test]
fn usage_survives_snapshot_boundaries_and_counts_only_final_rewards() {
    let folder = std::env::temp_dir().join(format!("payer-snapshot-{}", std::process::id()));
    std::fs::create_dir(&folder).unwrap();
    let path = folder.join("market.deals");
    let open =
        || Store::<Ledger>::with_keys(path.to_str().unwrap(), folder.join("keys")).with_cache(folder.join("cache"));
    let proof = sha(b"a");
    let mut data = String::from("deposit bob 10000\ndeposit ann 1000000\npay ann bob 10 gift\n");
    for i in 0..4200 {
        data += &format!("offer j{i} ann 10 sha256-{proof}\nprove j{i} bob 61\n");
    }
    data += "offer pending ann 50\nclaim pending bob\noffer cancelled ann 50\ncancel cancelled ann\n";
    data += "grant eve 30\noffer expired eve 30\nclaim expired bob\nseason\naccept expired eve\n";
    std::fs::write(&path, &data).unwrap();
    let verify = |day, jobs, gross, last| {
        let mut reader = open();
        let ledger = reader.read().unwrap();
        assert_eq!(
            ledger.usage("ann"),
            json!({"payer":"ann","day":day,"paid_jobs":jobs,"gross_rewards":gross,"last_paid_day":last})
        );
        assert_eq!(ledger.paid_source("bob", &format!("sha256-{proof}")).as_deref(), Some("j4199"));
        assert!(ledger.paid_source("bob", "").is_none());
        assert_eq!(ledger.committed("ann"), 42200);
        assert_eq!(ledger.committed("eve"), 60);
        assert_eq!(ledger.committed("bob"), 0);
        assert_eq!(ledger.usage("eve")["last_paid_day"], json!(null));
        assert_eq!(ledger.usage("eve")["paid_jobs"], 0);
        let paid = ledger.bought("ann").filter(|(_, c)| c.phase == Phase::Paid && c.amount > 0);
        assert_eq!(paid.map(|(_, c)| c.amount).sum::<u64>(), gross);
    };
    verify(0, 4200, 42000, 0);
    assert!(
        std::fs::read_dir(folder.join("cache"))
            .unwrap()
            .flatten()
            .any(|f| f.path().extension().is_some_and(|e| e == "lines"))
    );
    verify(0, 4200, 42000, 0);
    open().add(&"day\n".repeat(WINDOW as usize)).unwrap();
    verify(WINDOW, 4201, 42050, WINDOW);
    std::fs::remove_dir_all(folder.join("cache")).unwrap();
    verify(WINDOW, 4201, 42050, WINDOW);
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn a_second_archive_entry_neither_loses_nor_repeats_the_first_payment() {
    let proof = sha(b"a");
    for second in ["pay ann bob 10 gift", "offer cancelme ann 10\ncancel cancelme ann", "withdraw ann 10 out"] {
        let mut l = run(&format!("deposit ann 100\noffer first ann 10 sha256-{proof}\nprove first bob 61"));
        drop(l.parts());
        assert_eq!(l.usage("ann")["paid_jobs"], 1);
        add(&mut l, "day").unwrap();
        for line in second.lines() {
            add(&mut l, line).unwrap();
        }
        drop(l.parts());
        assert_eq!(l.usage("ann"), json!({"payer":"ann","day":1,"paid_jobs":1,"gross_rewards":10,"last_paid_day":0}));
        add(&mut l, &format!("offer later ann 12 sha256-{proof}")).unwrap();
        add(&mut l, "prove later bob 61").unwrap();
        assert_eq!(l.usage("ann"), json!({"payer":"ann","day":1,"paid_jobs":2,"gross_rewards":22,"last_paid_day":1}));
    }
}

#[test]
fn payment_after_non_work_entries_starts_a_total_even_after_repacking() {
    let mut l = ledger();
    let proof = sha(b"a");
    for line in
        ["deposit ann 100 seed", "pay ann bob 10 gift", "withdraw ann 10 out", "offer no ann 10", "cancel no ann"]
    {
        add(&mut l, line).unwrap();
        drop(l.parts());
        assert_eq!(l.usage("ann")["paid_jobs"], 0);
    }
    for (i, total) in [12, 24].into_iter().enumerate() {
        add(&mut l, "day").unwrap();
        add(&mut l, &format!("offer j{i} ann 12 sha256-{proof}")).unwrap();
        add(&mut l, &format!("prove j{i} bob 61")).unwrap();
        drop(l.parts());
        add(&mut l, &format!("pay ann bob 5 gift{i}")).unwrap();
        assert_eq!(
            l.usage("ann"),
            json!({"payer":"ann","day":i+1,"paid_jobs":i+1,"gross_rewards":total,"last_paid_day":i+1})
        );
    }
    assert_eq!(has(&l, "ann"), (0, 46));
    assert_eq!(l.bought("ann").count(), 7);
    assert_eq!(ask(&l, "audit", "")["adds_up"], true);
}

#[test]
fn transfers_and_proofs_share_a_prefix_without_sharing_payment_status() {
    let mut l = ledger();
    let proof = sha(b"a");
    for line in ["deposit ann 100", "pay ann bob 10 ann", "pay bob ann 3 anna"] {
        add(&mut l, line).unwrap();
    }
    drop(l.parts());
    assert!(l.called("ann").map(|(id, _)| id).eq(["ann"]));
    add(&mut l, &format!("offer ann.task ann 11 sha256-{proof}")).unwrap();
    add(&mut l, "prove ann.task bob 61").unwrap();
    add(&mut l, "pay ann bob 5 ann.task.second").unwrap();
    drop(l.parts());
    assert!(l.called("ann").map(|(id, _)| id).eq(["ann.task.second", "ann.task", "ann"]));
    assert!(l.called("ann.task").map(|(id, _)| id).eq(["ann.task.second", "ann.task"]));
    assert_eq!(l.usage("ann")["gross_rewards"], 11);
    assert_eq!(l.usage("bob")["paid_jobs"], 0);
    refused(&l, "offer ann ann 5");
}
