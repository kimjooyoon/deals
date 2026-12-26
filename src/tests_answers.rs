use super::*;

#[test]
fn what_has_a_name_happens_once() {
    let mut ledger = run("deposit ann 100 in-1\npay ann bob 40 rent\nwithdraw bob 10 out-1");
    for (line, why) in [
        ("deposit ann 100 in-1", "in-1 is done already, on day 0"),
        ("pay ann bob 40 rent", "rent is done already, on day 0"),
        ("withdraw bob 10 out-1", "out-1 is done already, on day 0"),
        ("pay ann bob 41 rent", "rent is something else: nothing was done, so take another name"),
        ("pay ann eve 40 rent", "rent is something else: nothing was done, so take another name"),
        ("pay bob ann 5 in-1", "in-1 is something else: nothing was done, so take another name"),
    ] {
        assert_eq!(ledger.check(line).unwrap_err(), why, "{line}");
    }
    let claim = |id| ask(&ledger, "claim", id);
    assert_eq!((claim("rent")["amount"].clone(), claim("rent")["phase"].clone()), (40.into(), "given".into()));
    refused(&ledger, "offer rent ann 5");
    refused(&ledger, "claim rent bob");
    refused(&ledger, "dispute rent ann");
    add(&mut ledger, "offer work ann 5").unwrap();
    refused(&ledger, "pay ann bob 5 work");
    _ = ["pay ann bob 10", "pay ann bob 10"].map(|line| add(&mut ledger, line).unwrap());
    assert_eq!((has(&ledger, "ann"), has(&ledger, "bob")), ((0, 35), (0, 46)));
    assert!(ended(&ledger, "bob", "").is_empty(), "it says nothing about any work");
}

#[test]
fn a_new_name_can_look_like_another() {
    let people = ["bob", "charlie", "u1", "u21", "ann", "worker-a"].map(|who| format!("deposit {who} 100\n")).concat();
    let ledger = run(&format!("{people}judge judy"));
    for (new, other) in [
        ("bbo", "bob"),
        ("b0b", "bob"),
        ("BOB", "bob"),
        ("charly", ""),
        ("charli", "charlie"),
        ("charliie", "charlie"),
        ("charlle", "charlie"),
        ("jduy", "judy"),
        ("u2", ""),
        ("rob", ""),
        ("anna", ""),
        ("", ""),
        ("harlie", "charlie"),
        ("xharlie", "charlie"),
        ("charliex", "charlie"),
        ("charlei", "charlie"),
        ("char1ie", "charlie"),
        ("charlie1", ""),
        ("u12", ""),
        ("1u", "u1"),
        ("worker-b", ""),
        ("workera", "worker-a"),
        ("Bob", "bob"),
        ("judy", ""),
        ("bob", ""),
        ("u", ""),
    ] {
        assert_eq!(ledger.knows(new), ["judy", "bob"].contains(&new));
        assert_eq!(ledger.like(new).unwrap_or_default(), other, "{new}");
    }
    assert_eq!(ledger.like(&format!("{}bbo", "x".repeat(1_000_000))), None, "that would take for ever");
}

#[test]
fn claim_answers_preserve_purse_shapes_and_list_fields() {
    let l = run("grant p 3\ndeposit p 7\ngrant m 40\noffer a p 10 m\nclaim a m");
    let expected = json!({"amount":null,"bond":{"earned":null,"free":40},"by":"m","claim":"a",
        "due_on_day":WINDOW,"payer":"p","phase":"open","reward":{"earned":7,"free":3},"stake":null});
    assert_eq!(ask(&l, "balance", "p")["held"][0], expected);
    let mut detail = expected;
    detail["today"] = json!(0);
    assert_eq!(ask(&l, "claim", "a"), detail);
    let mut read = l.claim_views();
    assert_eq!(json!(read("a").unwrap().answer("a", Some(0))), detail);
}

#[test]
fn phase_labels_match_full_claims_after_reopen_and_append() {
    let dir = std::env::temp_dir().join(format!("phase-labels-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let path = dir.join("market.deals");
    let open = || Store::<Ledger>::with_keys(path.to_str().unwrap(), dir.join("keys")).with_cache(dir.join("cache"));
    let mut input = String::from("deposit p 500000\ndeposit m 500000\njudge j\njudge k\n");
    for i in 0..4200 {
        input += &format!("offer 작업{i} p 5 m\nclaim 작업{i} m\naccept 작업{i} p\n");
    }
    input +=
        "pay p m 10 gift\noffer a p 10\noffer b p 10 m\nclaim b m\ndispute b p\nrefute b j\noffer c p 10\ncancel c p\n";
    std::fs::write(&path, input).unwrap();
    let check = |l: &Ledger, expected: [&str; 2]| {
        let mut read = l.phase_labels();
        for (id, label) in
            [("a", expected[0]), ("b", expected[1]), ("c", "cancelled"), ("gift", "given"), ("작업0", "paid")]
        {
            assert_eq!(read(id), Some(label));
        }
        for id in ["작업4199", "작업4198", "b", "작업0", "작업1", "missing", "작업2", "a", "a", "c", "b", "gift"]
        {
            assert_eq!(read(id), l.find(id).map(|c| c.phase_name()));
        }
    };
    check(open().read().unwrap(), ["offered", "doubted"]);
    let mut reader = open();
    check(reader.read().unwrap(), ["offered", "doubted"]);
    use std::io::Write;
    writeln!(std::fs::OpenOptions::new().append(true).open(&path).unwrap(), "claim a m\nrefute b k").unwrap();
    check(reader.read().unwrap(), ["open", "refuted"]);
    check(open().read().unwrap(), ["open", "refuted"]);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn similar_names_keep_priority_unicode_boundaries_and_live_balances() {
    for (name, choices) in [
        ("Abc0d", &["abc0d", "ABC0D", "bAc0d", "aAbc0d", "Abcod", "AbcOd"][..]),
        ("a한글0b", &["a글한0b", "a한글ob", "a한글Ob", "a한글0ba"]),
        ("가나다라마", &["가나다마라", "가나다라", "가나다라a", "가나다라마-"]),
        ("straße", &["STRASSE"]),
    ] {
        let mut ledger = run("");
        assert_eq!(ledger.like(name), None);
        for &expected in choices.iter().rev() {
            add(&mut ledger, &format!("judge {expected}")).unwrap();
            assert_eq!(ledger.like(name).as_deref(), Some(expected), "{name}");
        }
    }
    let mut ledger = run("deposit seller 10");
    assert_eq!(ledger.like("sel1er").as_deref(), Some("seller"));
    add(&mut ledger, "withdraw seller 10").unwrap();
    assert_eq!(ledger.like("sel1er"), None);
    let full = "a".repeat(lines::events::NAME);
    add(&mut ledger, &format!("judge {}", full.to_uppercase())).unwrap();
    assert_eq!(ledger.like(&full), Some(full.to_uppercase()));
    assert_eq!(ledger.like(&(full + "a")), None);
}

#[test]
fn a_handover_is_checked_against_lines_kept_elsewhere() {
    let folder = std::env::temp_dir().join(format!("deals-handover-{}", std::process::id()));
    std::fs::create_dir(&folder).unwrap();
    let made = std::cell::Cell::new(0);
    let open = |text: &str| {
        let file = folder.join(format!("{}.deals", made.replace(made.get() + 1)));
        std::fs::write(&file, text).unwrap();
        Store::<Ledger>::with_keys(file.to_str().unwrap(), folder.join("keys"))
    };
    let judge = hex(b"has x");
    let proof = format!("check-{}", sha(b"has x"));
    let text = format!(
        "judge carl\ndeposit dan 100\ndeposit ann 500\ndeposit bob 500\ncheck {judge}\noffer a ann 20 {proof}\nprove a bob 78\noffer b ann 21\nclaim b bob\ndispute b dan\nclear b carl\npay ann bob 40 rent\noffer c ann 10\nclaim c bob\noffer d ann 10\ncancel d ann\n"
    );
    let days = "day\n".repeat(WINDOW as usize);
    let mut before = open(&format!("{text}{days}"));
    let kept = TOOL.ask(&mut before, "settled", "").unwrap();
    let some = TOOL.ask(&mut before, "settled", "a rent").unwrap();
    assert!(kept.contains("maker=bob phase=paid offered=0 day=7 amount=21 paid=19 fee=2 judge=carl"), "{kept}");
    assert!(kept.contains("phase=given offered=0 day=0 amount=40 paid=38 fee=2") && kept.contains(&proof));
    assert_eq!((kept.lines().count(), some.lines().count()), (6, 3));
    let check = |store: &mut Store<Ledger>, kept: &str| {
        let error = TOOL.data(store, "handover", kept).err().unwrap_or_default();
        let known: lines::Value = error.parse().unwrap_or_default();
        let found =
            known["found"].as_array().map(|all| all.iter().filter_map(lines::Value::as_str).collect::<Vec<_>>());
        found.map_or(error, |found| found.join("\n"))
    };
    let mut later = open(&format!("{text}{days}offer later ann 5\noffer e ann 5\ncancel e ann\n"));
    let answered = TOOL.data(&mut before, "settled", "").unwrap();
    for kept in [&kept, &some, &answered] {
        assert_eq!(check(&mut later, kept), "", "what came later is no omission");
    }
    let line = |id: &str| kept.lines().find(|line| line.starts_with(&format!("{id} "))).unwrap();
    let mut wrong = |from: &str, to: &str| {
        assert!(kept.contains(from), "{from}");
        check(&mut later, &kept.replacen(from, to, 1))
    };
    assert_eq!(wrong(line("b"), ""), "omitted b");
    assert_eq!(wrong(line("b"), line("a")), "twice a\nomitted b");
    assert_eq!(wrong("rent ", "other "), "missing other\nomitted rent");
    assert_eq!(wrong("maker=bob", "maker=eve"), "different a maker=bob");
    for (id, field) in [
        ("a", format!("proof={proof}")),
        ("a", "content=".to_owned() + line("a").rsplit('=').next().unwrap()),
        ("b", "judge=carl".into()),
        ("b", "amount=21".into()),
        ("b", "paid=19".into()),
        ("b", "fee=2".into()),
        ("b", "payer=ann".into()),
        ("b", "offered=0".into()),
        ("b", "day=7".into()),
        ("d", "phase=cancelled".into()),
    ] {
        let changed = line(id).replace(&field, &format!("{field}0"));
        assert_eq!(wrong(line(id), &changed), format!("different {id} {field}"));
    }
    for (kept, why) in [("", "no_argument"), (line("a"), "unverifiable"), ("ledger=0 bytes=x", "x")] {
        assert!(check(&mut later, kept).contains(why), "{kept}");
    }
    let early = check(&mut open(&text), &kept);
    assert_eq!(early, format!("short ledger bytes={}\nunsettled b\nunsettled c", text.len()));
    let twin = text.replacen("deposit dan 100", "deposit dan 101", 1);
    let other = check(&mut open(&format!("{twin}{days}")), &kept);
    assert!(other.starts_with("other ledger=") && !other.contains('\n'), "same names and terms, other deal: {other}");
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn checking_a_handover_changes_nothing() {
    let mut ledger = run("deposit ann 100\noffer a ann 9 bob\ncancel a ann\noffer b ann 9");
    let before = saved(&mut ledger);
    let kept = ask(&ledger, "settled", "");
    ask(&ledger, "handover", kept.as_str().unwrap());
    let handover = TOOL.questions.iter().find(|question| question.name == "handover").unwrap().answer;
    assert!(handover(&ledger, "ledger=0 bytes=0 finished=1\nb").is_err());
    assert!(before == saved(&mut ledger));
}
