use super::*;

#[test]
fn rules_in_words_judge_text() {
    let add = |rules: &str| format!("check {}", hex(rules.as_bytes()));
    let text = "# Report\nRevenue: 5 million\nCosts: 3\n";
    for (rules, is_right) in [
        ("has Revenue", true),
        ("has revenue", false),
        ("lacks Profit; starts # Report; ends 3", true),
        ("lacks Costs", false),
        ("starts Report", false),
        ("ends million", false),
        ("bytes = 37", true),
        ("bytes <= 36", false),
        ("bytes<=37; words >=7;lines= 3", true),
        ("has=Costs", false),
        ("words >= 7; words <= 7", true),
        ("lines = 3", true),
        ("lines >= 4", false),
        ("each words <= 3", true),
        ("each words >= 3", false),
        ("each lacks ;has Costs", false),
        ("each bytes >= 8; has Costs", true),
        ("has Costs; has Profit; has Revenue", false),
    ] {
        let ledger = run("");
        match ledger.check(&add(rules)) {
            Ok(()) => {
                let name = format!("check-{}", sha(rules.as_bytes()));
                let ledger = run(&format!("{}\ndeposit ann 100\noffer o ann 20 {name}", add(rules)));
                assert_eq!(ledger.attempt("o", &hex(text.as_bytes())), Ok(is_right), "{rules}");
                assert_eq!(ledger.check(&format!("prove o bob {}", hex(text.as_bytes()))).is_ok(), is_right);
                assert_eq!(ask(&ledger, "rules", &name), rules);
                if is_right {
                    let mut paid = ledger;
                    assert!(paid.content("o").is_err());
                    paid.add(0, &format!("prove o bob {}", hex(text.as_bytes()))).unwrap();
                    assert_eq!(paid.claims()["o"].content, Some(0));
                    continue;
                }
                assert!(ledger.attempt("o", "ff").is_ok_and(|right| !right), "no text");
            }
            Err(error) => assert!(error.contains("isn't a rule") && !is_right, "{rules}: {error}"),
        }
    }
    let content = "비\r\nRain";
    for kind in ["bytes", "words", "lines", "each bytes", "each words", "each lines"] {
        for n in ["4096", "4294967295", "4294967296", "0004294967296", "18446744073709551615"] {
            for op in ["<=", ">=", "="] {
                let rule = format!("{kind} {op} {n}");
                assert_eq!(crate::rule::check(&rule), Ok(()), "{rule}");
                assert_eq!(crate::rule::accept(&rule, content), Ok(op == "<="), "{rule}");
            }
        }
        for invalid in ["<= 18446744073709551616", ">= -1", "== 9"] {
            let rule = format!("{kind} {invalid}");
            assert!(crate::rule::check(&rule).is_err(), "{rule}");
            assert!(crate::rule::accept(&rule, content).is_err(), "{rule}");
        }
    }
    let rule = "bytes <= 4294967296";
    let mut replay = ledger();
    for event in [
        add(rule),
        "deposit ann 100".into(),
        format!("offer o ann 10 check-{}", sha(rule.as_bytes())),
        format!("prove o bob {}", hex(content.as_bytes())),
    ] {
        replay.add(0, &event).unwrap();
        replay.settle();
    }
    assert_eq!(has(&replay, "ann"), (0, 90));
    assert_eq!(has(&replay, "bob"), (0, 9));
    let audit = ask(&replay, "audit", "");
    assert_eq!(audit["issued"], 100);
    assert_eq!(audit["places"]["fees"], 1);
    assert_eq!(audit["adds_up"], true);
    for wrong in [
        "",
        ";",
        "has",
        "has ",
        "has a;",
        "good work",
        "words > 3",
        "words >= many",
        "words >=",
        "each",
        "each good",
        "each each has a",
        "has a\nadd pay bob mal 100",
        "has a\radd pay bob mal 100",
        "has a\u{2028}add",
        "has \u{1b}[2J",
    ] {
        refused(&ledger(), &add(wrong));
    }
}

#[test]
fn answers_leave_out_what_is_not_there() {
    let ledger = run("deposit ann 50\noffer a ann 20\nday");
    let balance = ask(&ledger, "balance", "ann");
    assert_eq!((&balance["has"], &balance["can_withdraw"], &balance["today"]), (&json!(30), &json!(null), &json!(1)));
    let held = &balance["held"][0];
    assert_eq!((&held["reward"], &held["bond"], &held["today"]), (&json!(20), &json!(null), &json!(null)));
    assert_eq!(ask(&ledger, "claim", "a")["today"], 1);
    let ledger = run("deposit ann 50\ngrant ann 5\noffer a ann 8\ngrant ann 2");
    let balance = ask(&ledger, "balance", "ann");
    assert_eq!((&balance["has"], &balance["can_withdraw"]), (&json!(49), &json!(47)));
    assert_eq!(ask(&ledger, "claim", "a")["reward"], json!({"free": 5, "earned": 3}));
}

#[test]
fn nothing_to_see_is_never_paid() {
    for nothing in ["", " ", "\n\t", "\0", "\u{200b}", "\u{feff} \u{ad}", "\u{3164}\u{2800}"] {
        assert_eq!(crate::rule::accept("words <= 20; lacks x", nothing), Ok(false), "{nothing:?}");
    }
    for something in ["#", "비", "\u{1f327}\u{fe0f}", "\u{200b}a"] {
        assert_eq!(crate::rule::accept("words <= 20", something), Ok(true), "{something:?}");
    }
}

#[test]
fn rules_are_fast() {
    let most = PROOF_BYTES as usize;
    let time = std::time::Instant::now();
    for rules in
        ["has aaab;".repeat(most / 9), "each has a;".repeat(most / 11), format!("has {}b;", "a".repeat(most / 2))]
    {
        let rules = rules.trim_end_matches(';');
        for content in ["a".repeat(most), "a\n".repeat(most / 2)] {
            crate::check::accepts(rules.as_bytes(), content.as_bytes()).unwrap();
        }
    }
    assert!(time.elapsed().as_secs() < 5, "{:?}", time.elapsed());
}

#[test]
fn batch_rule_warning_checks_the_entire_program_before_testing_a_dot() {
    assert_eq!(crate::rules_accept_dot("words <= 3"), Ok(true));
    assert_eq!(crate::rules_accept_dot("starts 보고서"), Ok(false));
    for rules in ["starts hello; bad", "has x\nday", "", &"has 가".repeat(1024)] {
        assert!(crate::rules_accept_dot(rules).is_err());
    }
}
