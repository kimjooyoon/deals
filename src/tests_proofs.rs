use super::*;

#[test]
fn what_can_be_proved_needs_no_bond_no_judge_and_no_wait() {
    let abc = "sha256-ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
    let offered = run(&format!("deposit ann 100\noffer o ann 20 bob {abc}\noffer p ann 20 {abc}"));
    for wrong in ["prove o bob 616264", "prove o bob 6162", "prove o bob 61626", "prove o bob xx", "prove o bob abc"] {
        refused(&offered, wrong);
    }
    for wrong in ["prove o eve 616263", "prove o ann 616263", "prove p ann 616263", "claim o bob", "claim p bob"] {
        refused(&offered, wrong);
    }
    refused(&offered, &format!("prove o bob {}", "61".repeat(PROOF_BYTES as usize + 1)));
    for wrong in [abc.to_uppercase(), abc[..70].into(), format!("{abc}0"), abc.replace("256", "512")] {
        refused(&offered, &format!("offer q ann 20 bob {wrong}"));
    }
    let start = format!("deposit ann 100\noffer o ann 20 bob {abc}\n");
    let paid = run(&format!("{start}prove o bob 616263"));
    assert_eq!((has(&paid, "ann"), has(&paid, "bob")), ((0, 80), (0, 19)), "at once, and Bob had nothing before");
    for wrong in ["prove o bob 616263", "cancel o ann", "dispute o ann"] {
        refused(&paid, wrong);
    }
    let judged = run("deposit ann 100\noffer o ann 20 bob");
    refused(&judged, "prove o bob 616263");
    let ended = run(&format!("grant ann 100\noffer o ann 20 bob {abc}\nseason"));
    refused(&ended, "prove o bob 616263");
}

#[test]
fn ranked_proof_views_keep_eligibility_ties_and_text_kinds() {
    let (check, module) = program(FACTORS);
    let words = "starts 안녕".as_bytes();
    let text = format!("check-{}", sha(words));
    let digest = format!("sha256-{}", sha(b"x"));
    let mut state = run(&format!("{check}\ncheck {}\ndeposit p 100000\ndeposit m 10000", hex(words)));
    for proof in [&module, &text, &digest, &format!("check-{}", sha(b"missing"))] {
        assert_eq!(state.has_text_rules(proof), state.rules(proof).is_some());
    }
    assert!(state.has_text_rules(&text));
    let compare = |state: &Ledger| {
        for who in ["p", "m", "other"] {
            let expected: Vec<_> = state
                .offers(who, true, u64::MAX)
                .map(|(id, c)| (id.to_string(), c.amount, c.proof.to_string()))
                .collect();
            let actual: Vec<_> =
                state.ranked_proof_offers(who).map(|(id, c)| (id.into_owned(), c.amount, c.proof.to_owned())).collect();
            assert_eq!(actual, expected);
        }
    };
    for i in 0..132 {
        let (payer, maker) = [("p", ""), ("p", " m"), ("p", " other"), ("m", "")][i % 4];
        let price = [79, 80, 81][i % 3];
        let proof = [&module, &text, &digest][i % 3];
        add(&mut state, &format!("offer job{i:03} {payer} {price}{maker} {proof}")).unwrap();
    }
    compare(&state);
    add(&mut state, "cancel job000 p").unwrap();
    add(&mut state, &format!("prove job001 m {}", hex("안녕하세요".as_bytes()))).unwrap();
    compare(&state);
}

#[test]
fn a_program_can_judge_what_nobody_knew_before() {
    let (check, name) = program(FACTORS);
    let start = format!("{check}\ndeposit ann 100\noffer o ann 20 bob {name}");
    let offered = run(&start);
    let answer = |a: u64, b: u64| hex(&[a.to_le_bytes(), b.to_le_bytes()].concat());
    for (a, b) in [(1, 1000036000099), (1000036000099, 1), (3, 7), (0, 0)] {
        refused(&offered, &format!("prove o bob {}", answer(a, b)));
    }
    refused(&offered, "prove o bob 00");
    refused(&offered, &format!("prove o eve {}", answer(1000003, 1000033)));
    let paid = run(&format!("{start}\nprove o bob {}", answer(1000003, 1000033)));
    assert_eq!((has(&paid, "ann"), has(&paid, "bob")), ((0, 80), (0, 19)));
    refused(&run("deposit ann 100"), &format!("offer o ann 20 bob {name}"));
    refused(&offered, &format!("offer q ann 20 {}", name.replace("check-", "check-0")));
}

#[test]
fn a_program_can_do_nothing_but_judge() {
    let memory = r#"(memory (export "memory") 1)"#;
    let check = |body: &str| format!(r#"(func (export "check") (param i32 i32) (result i32) {body})"#);
    let yes = check("(i32.const 1)");
    for body in [
        yes.clone(),
        memory.into(),
        format!(r#"(import "env" "clock" (func)) {memory} {yes}"#),
        format!(r#"{memory} (func (export "check") (param i64) (result i32) (i32.const 1))"#),
        format!(r#"(memory (export "memory") 5000) {yes}"#),
        format!(r#"{memory} (func $loop (loop (br 0))) (start $loop) {yes}"#),
        format!(r#"{memory} (func $trap unreachable) (start $trap) {yes}"#),
        format!(r#"{memory} (table 100000 funcref) {yes}"#),
        format!("{memory} {} {yes}", "(memory 64)".repeat(200)),
        format!("{memory} {} {yes}", "(table 1000 funcref)".repeat(200)),
        format!("{memory} {}", check("(drop (f64.add (f64.const 1) (f64.const 2))) (i32.const 1)")),
    ] {
        refused(&ledger(), &program(&body).0);
    }
    for wrong in ["check", "check 00", "check xx", "check 0061736d01000000"] {
        refused(&ledger(), wrong);
    }
    let time = std::time::Instant::now();
    for body in [
        "(loop (br 0)) (i32.const 1)",
        "unreachable",
        "(i32.const 2)",
        "(i32.const -1)",
        "(i32.load (i32.const 99999999))",
        "(drop (memory.grow (i32.const 9999))) (i32.const 0)",
        "(loop (drop (memory.grow (i32.const 1))) (br 0)) (i32.const 1)",
        "(call 0 (i32.const 0) (i32.const 0))",
        "(loop (memory.fill (i32.const 0) (i32.const 1) (i32.const 65536)) (br 0)) (i32.const 1)",
    ] {
        let (check, name) = program(&format!("{memory} {}", check(body)));
        let offered = run(&format!("{check}\ndeposit ann 100\noffer o ann 20 bob {name}"));
        refused(&offered, "prove o bob 61");
        assert_eq!(has(&offered, "bob"), (0, 0));
    }
    assert!(time.elapsed().as_secs() < 5, "{:?}", time.elapsed());
    let once = "(if (i32.load (i32.const 0)) (then (return (i32.const 0)))) (i32.store (i32.const 0) (i32.const 1)) (i32.const 1)";
    let (program, name) = program(&format!("{memory} {}", check(once)));
    run(&format!(
        "{program}\ndeposit ann 100\noffer o ann 20 bob {name}\noffer p ann 20 bob {name}\nprove o bob 61\nprove p bob 61"
    ));
}

#[test]
fn code_is_paid_for_if_it_works() {
    let (check, name) = program(ROOT);
    let start = format!("{check}\ndeposit ann 100\noffer o ann 20 bob {name}\noffer p ann 20 bob");
    let offered = run(&start);
    let code = |body: &str| hex(&wat::parse_str(format!("(module {body})")).unwrap());
    let right = code(RIGHT);
    let run_ = |body: &str| format!(r#"(func (export "run") (param i64) (result i64) {body})"#);
    let wrongs = [
        run_("(i64.const 1000)"),
        RIGHT
            .replace("(local.get $root))\"", "")
            .replace("    (local.get $root))", "    (i64.add (local.get $root) (i64.const 1)))"),
        RIGHT.replace(
            "(br_if $next (i64.ne (local.get $bit) (i64.const 0)))",
            "(br_if $next (i64.gt_u (local.get $bit) (i64.const 1)))",
        ),
        run_("(loop (br 0)) (i64.const 1)"),
        run_("unreachable"),
        run_("(call 0 (local.get 0))"),
        format!(r#"(import "content" "run" (func (param i64) (result i64))) {}"#, run_("(local.get 0)")),
        format!(r#"(import "check" "memory" (memory 1)) {}"#, run_("(i64.load (i32.const 0))")),
        r#"(func (export "run") (param i32) (result i32) (local.get 0))"#.into(),
        r#"(func (export "walk") (param i64) (result i64) (local.get 0))"#.into(),
        format!(r#"(memory 5000) {}"#, RIGHT),
        format!("{} {}", "(memory 60)".repeat(200), RIGHT),
        format!(r#"(func $loop (loop (br 0))) (start $loop) {}"#, RIGHT),
    ];
    for wrong in &wrongs {
        assert!(!offered.attempt("o", &code(wrong)).unwrap_or(false), "{wrong}");
        refused(&offered, &format!("prove o bob {}", code(wrong)));
    }
    refused(&offered, "prove o bob 61");
    let before = all(offered.places());
    assert_eq!(offered.attempt("o", &right), Ok(true));
    assert!(all(offered.places()) == before && offered.claims()["o"].phase == Phase::Offered, "trying changes nothing");
    for wrong in ["o", "q 61", "p 61", "o xx"] {
        let (id, content) = wrong.split_once(' ').unwrap_or((wrong, ""));
        assert!(offered.attempt(id, content).is_err(), "{wrong}");
    }
    assert_eq!(has(&run(&format!("{start}\nprove o bob {right}")), "bob"), (0, 19));
    assert_eq!(offered.attempt("o", &code(&format!("(memory 1) (table 9 funcref) {RIGHT}"))), Ok(true));
}

#[test]
fn a_claim_can_bring_the_work() {
    let mut ledger = run(&format!(
        "deposit ann 100\ndeposit bob 100\noffer o ann 5 bob\noffer p ann 5 bob\noffer q ann 5 sha256-{}",
        sha(b"x")
    ));
    let (work, long) = (hex("Die Lampe".as_bytes()), hex(&[97; 4097]));
    for wrong in ["o bob xx", "o bob 61 61", "o eve 61", "q bob 61", &format!("o bob {long}")] {
        refused(&ledger, &format!("claim {wrong}"));
    }
    let error = ledger.check(&format!("prove o bob {work}")).unwrap_err();
    assert!(error.contains("people have to judge it"), "{error}");
    for line in ["claim p bob".to_string(), format!("claim o bob {work}")] {
        add(&mut ledger, &line).unwrap();
    }
    let claims = ledger.claims();
    assert!(claims["o"].content.is_some() && claims["o"].phase == Phase::Open && claims["p"].content.is_none());
    let silent: Vec<_> =
        crate::ask::todo(&ledger, "ann").filter(|(_, why)| why.ends_with("bob gave no text")).collect();
    assert!(silent.len() == 1 && silent[0].0 == "dispute p ann", "{silent:?}");
}

#[test]
fn draft_discovery_agrees_with_attempts_and_skips_programs() {
    let rules = "starts hello; has 보고서; words >= 2".as_bytes();
    let module = wat::parse_str(
        r#"(module (memory (export "memory") 1)
        (func (export "check") (param i32 i32) (result i32) (i32.const 1)))"#,
    )
    .unwrap();
    let text = "hello 보고서";
    let check = format!("check-{}", sha(rules));
    let hash = format!("sha256-{}", sha(text.as_bytes()));
    let program = format!("check-{}", sha(&module));
    let l = run(&format!(
        "deposit p 200\ncheck {}\ncheck {}\noffer z p 9 {hash}\noffer b p 9 who {check}\noffer a p 9 {check}\noffer top p 10 who {program}\noffer other p 50 else {hash}\noffer judged p 50",
        hex(rules),
        hex(&module)
    ));
    let texts = ["hello", "hello 보고서", "hello 보고서 추가", text];
    let pick = l.draft_parts("hello ", &["nothing", "보고", "보고"], "서").unwrap();
    assert_eq!(pick(&check), Some(1));
    assert_eq!(pick(&program), None);
    assert_eq!(l.draft_parts("hello ", &[], "보고서").unwrap()(&check), None);
    let prefix = "a".repeat(PROOF_BYTES as usize - 4);
    assert!(l.draft_parts(&prefix, &["한"], "!").is_ok());
    assert_eq!(l.draft_parts(&prefix, &["한", "한!"], "!").err().unwrap().0, 1);
    let first = l.draft_parts("", &texts, "").unwrap();
    assert_eq!(first(&check), Some(1));
    assert_eq!(first(&program), None);
    assert_eq!(first(&hash), None);
    assert_eq!(first("check-missing"), None);
    assert_eq!(l.draft_parts("", &[], "").unwrap()(&check), None);
    for start in 0..texts.len() {
        let slice = &texts[start..];
        let expected = slice.iter().position(|t| l.draft(t).unwrap()(&check) == Some(true));
        assert_eq!(l.draft_parts("", slice, "").unwrap()(&check), expected);
    }
    let long = "가".repeat(PROOF_BYTES as usize / 3 + 1);
    assert_eq!(l.draft_parts("", &[text, &long], "").err(), Some((1, l.draft(&long).err().unwrap())));
    let jobs = l.proof_views("who", "").collect::<Vec<_>>();
    assert_eq!(jobs.iter().map(|(_, id, _)| id.as_str()).collect::<Vec<_>>(), ["top", "a", "b", "z"]);
    for (n, (place, ..)) in jobs.iter().enumerate() {
        assert!(l.proof_views("who", place).eq(jobs[n..].iter().cloned()));
    }
    for content in [text, "hello", "hello 보고서 추가", "\n", "한글"] {
        let mut accepts = l.draft(content).unwrap();
        assert_eq!(accepts(&program), None);
        assert!(l.attempt("top", &hex(content.as_bytes())).unwrap());
        for (_, id, c) in &jobs[1..] {
            let expected = Some(l.attempt(id, &hex(content.as_bytes())).unwrap());
            assert_eq!(accepts(c.proof), expected);
            assert_eq!(accepts(&program), None);
            assert_eq!(accepts(c.proof), expected);
        }
    }
    assert!(l.draft(&"a".repeat(PROOF_BYTES as usize)).is_ok());
    assert!(l.draft(&"a".repeat(PROOF_BYTES as usize + 1)).is_err());
}

#[test]
fn reuse_requires_a_paid_proof_by_the_same_maker_and_preserves_the_first_offset() {
    let proof = format!("sha256-{}", sha(b"x"));
    let other = format!("sha256-{}", sha(b"y"));
    let mut l = run(&format!(
        "deposit buyer 500\ndeposit maker 50\noffer a buyer 10 {proof}\noffer b buyer 21 maker {proof}\noffer c buyer 11 {proof}\noffer diff buyer 10 {other}\noffer mine maker 5 {proof}\noffer restricted buyer 5 another {proof}\noffer judged buyer 10\noffer cancelled buyer 15 {proof}\ncancel cancelled buyer"
    ));
    refused(&l, "reuse b maker a");
    l.add(123, "prove a maker 78").unwrap();
    l.settle();
    let before = l.claims();
    for line in [
        "reuse b maker missing",
        "reuse b maker b",
        "reuse b maker cancelled",
        "reuse c another a",
        "reuse b another a",
        "reuse diff maker a",
        "reuse mine maker a",
        "reuse restricted maker a",
        "reuse judged maker a",
        "reuse cancelled maker a",
        "reuse a maker a",
    ] {
        assert!(l.add(456, line).is_err(), "{line}");
    }
    assert_eq!(l.claims(), before);
    l.add(456, "reuse b maker a").unwrap();
    l.add(789, "reuse c maker b").unwrap();
    l.settle();
    for id in ["a", "b", "c"] {
        let c = l.find(id).unwrap();
        assert_eq!(c.phase, Phase::Paid);
        assert_eq!(c.content, Some(123));
    }
    refused(&l, "reuse c maker a");
    assert_eq!(has(&l, "maker"), (0, 50 - 5 + 9 + 19 + 10));
    assert_eq!(l.usage("buyer")["paid_jobs"], 3);
}

#[test]
fn original_sources_follow_the_maker_and_proof_not_later_references() {
    let proof = format!("check-{}", sha(b"has x"));
    let mut l = run(&format!(
        "check 6861732078\ndeposit p 200\noffer a p 10 {proof}\noffer b p 10 {proof}\noffer c p 10 {proof}\noffer d p 10 {proof}"
    ));
    refused(&l, "prove a maker 79");
    assert!(l.paid_source("maker", &proof).is_none());
    add(&mut l, "prove a maker 78").unwrap();
    add(&mut l, "prove b other 7879").unwrap();
    add(&mut l, "prove c maker 7978").unwrap();
    add(&mut l, "reuse d maker a").unwrap();
    assert_eq!(l.paid_source("maker", &proof).as_deref(), Some("c"));
    assert_eq!(l.paid_source("other", &proof).as_deref(), Some("b"));
    assert!(l.paid_source("p", &proof).is_none());
    assert!(l.paid_source("maker", "check-unknown").is_none());
}

#[test]
fn source_rows_survive_growth_replacement_and_replay() {
    let folder = std::env::temp_dir().join(format!("source-rows-{}", std::process::id()));
    std::fs::create_dir(&folder).unwrap();
    let path = folder.join("market.deals");
    let cache = folder.join("cache");
    let open = || Store::<Ledger>::with_keys(path.to_str().unwrap(), folder.join("keys")).with_cache(cache.clone());
    let proof = |i: usize| format!("sha256-{}", sha(&(i as u64).to_le_bytes()));
    let orders = |range: std::ops::Range<usize>| {
        let mut data = String::new();
        for i in range {
            let hex = hex(&(i as u64).to_le_bytes());
            data += &format!("offer j{i} p 10 {}\nprove j{i} maker {hex}\n", proof(i));
        }
        data
    };
    std::fs::write(&path, format!("deposit p 100000\n{}", orders(0..4200))).unwrap();
    assert_eq!(open().read().unwrap().paid_source("maker", &proof(0)).as_deref(), Some("j0"));
    let update = format!("offer latest p 10 {}\nprove latest maker 0000000000000000\n", proof(0));
    open().add(&(update + &orders(4200..8500))).unwrap();
    for rebuild in [false, true] {
        if rebuild {
            std::fs::remove_dir_all(&cache).unwrap();
        }
        let mut reader = open();
        let l = reader.read().unwrap();
        assert_eq!(l.paid_source("maker", &proof(0)).as_deref(), Some("latest"));
        for i in 1..8500 {
            assert_eq!(l.paid_source("maker", &proof(i)).unwrap(), format!("j{i}"));
        }
        assert!(l.paid_source("other", &proof(0)).is_none());
        assert!(l.paid_source("maker", &proof(8500)).is_none());
    }
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn delivery_digits_accept_exactly_hex_pairs_up_to_the_limit() {
    use crate::check::bytes;
    for a in 0..=127u8 {
        for b in 0..=127u8 {
            let pair = [a, b];
            let text = std::str::from_utf8(&pair).unwrap();
            if a.is_ascii_hexdigit() && b.is_ascii_hexdigit() {
                assert_eq!(bytes(text).unwrap(), [u8::from_str_radix(text, 16).unwrap()]);
            } else {
                assert!(bytes(text).is_err());
            }
        }
    }
    for bad in ["0", "aaa", "é", "🙂", "Ａ0", "00fg", "F\n"] {
        assert!(bytes(bad).is_err());
    }
    assert!(bytes("").unwrap().is_empty());
    let max = "aF".repeat(PROOF_BYTES as usize);
    assert_eq!(bytes(&max).unwrap(), vec![0xaf; PROOF_BYTES as usize]);
    assert!(bytes(&(max + "00")).is_err());
}
