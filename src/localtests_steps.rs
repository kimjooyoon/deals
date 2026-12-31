use super::*;

#[test]
fn a_day_is_over_when_each_claim_that_ends_on_it_is_settled() {
    let mut pair = Pair::of(&["deposit u0 900", "deposit u1 900", "grant u1 30", "offer c0 u0 20", "offer c1 u0 20"]);
    assert!(pair.add("claim c0 u1") && pair.add("claim c1 u1"));
    (1..WINDOW).for_each(|_| assert!(pair.add("day")));
    let holder = &mut pair.holder;
    let line = |line: &str| Step::Line(line.into());
    let settle = |id: &str| Step::Settle(id.into());
    assert_eq!(refusal(holder, settle("c0")), Code::Rule);
    holder.step(&line("day")).unwrap();
    for early in ["day", "deposit u0 5", "", "# a remark"] {
        assert_eq!(refusal(holder, line(early)), Code::Unfinished);
    }
    holder.step(&settle("c1")).unwrap();
    for wrong in [line("day"), settle("c1"), settle("c2"), Step::Expire(Key::Person("u1".into()))] {
        assert!([Code::Rule, Code::Unfinished].contains(&refusal(holder, wrong)));
    }
    holder.step(&settle("c0")).unwrap();
    assert!(holder.pending().is_none() && holder.checkpoint().is_finished());
    holder.step(&line("season")).unwrap();
    assert_eq!(refusal(holder, line("day")), Code::Unfinished);
    assert_eq!(refusal(holder, Step::Expire(Key::Person("u0".into()))), Code::Rule);
    holder.step(&Step::Expire(Key::Person("u1".into()))).unwrap();
    assert!(holder.checkpoint().is_finished());
    assert_eq!(holder.checkpoint().expired.free, 30);
}

#[test]
fn what_is_not_covered_is_never_waved_through() {
    let offers = ["c0 u0 100", "c1 u0 9"].map(|offer| format!("offer {offer} sha256-{}", sha(b"1")));
    let mut pair = Pair::of(&["deposit u0 900", &offers[0], &offers[1]]);
    // The ledger takes a remark of any length, so from here on it has to be read as a whole.
    let long = format!("#{}", "x".repeat(LINE_BYTES));
    assert_eq!(refusal(&mut pair.holder, Step::Line(long.clone())), Code::NotCovered);
    pair.whole.add(pair.text.len() as u64, &long).unwrap();
    pair.text += &format!("{long}\n");
    pair.holder = Holder::of(&pair.whole, &pair.text).unwrap();
    assert!(pair.add("prove c0 u1 31") && pair.add("reuse c1 u1 c0"));
    assert_eq!(pair.whole.claims()["c1"].phase, Phase::Paid);
}

#[test]
fn a_fund_is_reserved_when_each_order_that_waits_in_it_is_assigned() {
    let offers = ["c0 u0 100", "c1 u1 60", "c2 u1 60"].map(|offer| format!("offer {offer} sha256-{}", sha(b"1")));
    let mut pair = Pair::of(&["deposit u0 900", "deposit u1 900", "grant u1 20", &offers[0], &offers[1], &offers[2]]);
    for join in ["c0 u0 f 150 3 5 100", "c1 u1 f 150 3 5 40", "c2 u1 g 9 3 5 60"] {
        assert!(pair.add(&format!("join {join}")), "{join}");
    }
    // The fees off, f counts 95 + 38: the free 20 of c1 never count.
    assert!(!pair.add("reserve f u2 r"), "it is below the target");
    assert!(!pair.add("reserve g u1 r"), "who pays can't be the maker");
    assert!(pair.add("cancel c1 u1") && pair.add(&format!("offer c3 u1 80 sha256-{}", sha(b"1"))));
    assert!(pair.add("join c3 u1 f 150 3 5 60"), "95 + 57");
    assert!(!pair.add("reserve f u0 r") && !pair.add("reserve f u1 r"), "both pay");
    let line = |line: &str| Step::Line(line.into());
    let holder = &mut pair.holder;
    holder.step(&line("reserve f u2 r")).unwrap();
    assert_eq!(refusal(holder, line("day")), Code::Unfinished);
    assert_eq!(refusal(holder, Step::Assign("c2".into())), Code::Rule, "it waits in g");
    holder.step(&Step::Assign("c3".into())).unwrap();
    assert_eq!(refusal(holder, Step::Assign("c3".into())), Code::Rule);
    assert_eq!(refusal(holder, line("prove c3 u2 31")), Code::Unfinished);
    holder.step(&Step::Assign("c0".into())).unwrap();
    assert!(holder.pending().is_none());
    assert_eq!(refusal(holder, Step::Assign("c2".into())), Code::Rule);
    holder.step(&line("prove c3 u2 31")).unwrap();
    assert_eq!(refusal(holder, line("reserve g u2 r")), Code::Rule, "one request is for one fund");
    holder.step(&line("reserve g u2 s")).unwrap();
}

#[test]
fn a_program_comes_with_the_witness_and_is_the_one_that_was_agreed_on() {
    let offer = format!("offer c0 u0 50 check-{}", sha(TEXT_RULES.as_bytes()));
    let mut pair = Pair::of(&["deposit u0 900", &format!("check {}", hex(TEXT_RULES.as_bytes())), &offer]);
    let at = pair.holder.checkpoint().clone();
    assert!(!pair.add(&format!("prove c0 u1 {}", hex(b"2"))));
    assert!(pair.add(&format!("prove c0 u1 {}", hex(b"1"))));
    let witness = &pair.shown.last().unwrap().2;
    let tree = witness.strip_prefix(&[&[TEXT_RULES.len() as u8], TEXT_RULES.as_bytes()].concat()[..]).unwrap();
    let code = |content: &[u8], program: &str| {
        let witness = [&[program.len() as u8], program.as_bytes(), tree].concat();
        let step = Step::Line(format!("prove c0 u1 {}", hex(content)));
        at.check(&step, &witness).map(|_| ()).map_err(|refusal| refusal.code)
    };
    assert_eq!(code(b"1", TEXT_RULES), Ok(()));
    assert_eq!(code(b"2", TEXT_RULES), Err(Code::Rule));
    assert_eq!(code(b"2", "has 2"), Err(Code::Missing));
    assert_eq!(code(b"1", ""), Err(Code::Missing));
}

#[test]
fn a_signed_line_is_checked_as_in_the_whole_ledger() {
    let folder = std::env::temp_dir().join(format!("deals-local-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let file = folder.join("a.deals");
    let mut store = Store::<Ledger>::with_fixture_keys(file.to_str().unwrap(), folder.join("keys"));
    store.key("bank").unwrap();
    let add_key = |store: &mut Store<Ledger>, who: &str| {
        let (statement, _) = store.key(who).unwrap();
        store.add(&statement).unwrap();
    };
    ["ann", "bob"].iter().for_each(|who| add_key(&mut store, who));
    store.add("deposit ann 500\ndeposit bob 500\n# a remark\ncheck 6861732031\noffer c ann 20\nclaim c bob").unwrap();
    // Somebody who comes later, and somebody who gets another key.
    store.add("deposit cat 100").unwrap();
    add_key(&mut store, "cat");
    store.add("pay cat ann 5\npay ann bob 5").unwrap();
    std::fs::remove_file(folder.join("keys/ann")).unwrap();
    add_key(&mut store, "ann");
    store.add("pay ann bob 5").unwrap();
    store.add(&"day\n".repeat(WINDOW as usize)).unwrap();
    store.add("pay bob ann 5\npay bob ann 5").unwrap();
    let revision = store.read_versioned().unwrap().1;
    let text = std::fs::read_to_string(&file).unwrap();
    // What `lines` says of a file with this text.
    let is_read = |text: &str| {
        let file = folder.join("other.deals");
        std::fs::write(&file, text).unwrap();
        Store::<Ledger>::with_keys(file.to_str().unwrap(), "nowhere".into()).read().is_ok()
    };
    let lines: Vec<&str> = text.lines().collect();
    let (mut holder, mut at) = (Holder::default(), Checkpoint::default());
    let (mut taken, mut refused) = (0, 0);
    for (i, line) in lines.iter().enumerate() {
        let above = text_at(&text, i);
        let (statement, signature) = lines::split_signature(line);
        let mut tries = vec![line.to_string(), statement.into(), format!("{statement} ~{}", "0".repeat(128))];
        tries.push(line.to_uppercase());
        tries.push(format!("{line}\r"));
        if let Some(signature) = signature {
            for at in [0, 63, 64, 127] {
                let other = if &signature[at..=at] == "0" { "1" } else { "0" };
                tries.push(format!("{statement} ~{}{other}{}", &signature[..at], &signature[at + 1..]));
            }
            tries.push(format!("{} ~{signature}", statement.replacen(['5', '2', 'a'], "3", 1)));
            tries.push(format!("{} ~{signature}", statement.replacen("bob", "ann", 1)));
            tries.push(format!("{statement}  ~{signature}"));
        }
        for before in &lines[..i] {
            // A line that was there already, and its signature under this one.
            tries.push(before.to_string());
            if let Some(signature) = lines::split_signature(before).1 {
                tries.push(format!("{statement} ~{signature}"));
            }
        }
        for (nth, tried) in tries.iter().enumerate() {
            let mut other = Holder::of(store_at(&text, i), &above).unwrap();
            assert!(*other.checkpoint() == at);
            let said = other.step(&Step::Line(tried.clone())).map_err(|refusal| refusal.code);
            assert_eq!(said.is_ok(), is_read(&format!("{above}{tried}\n")), "{tried} {said:?}");
            assert!(nth > 0 || said.is_ok());
            match said {
                Ok(_) => taken += 1,
                Err(code) => {
                    assert_eq!(code, Code::Signature, "{tried}");
                    refused += 1;
                }
            }
        }
        let witness = holder.step(&Step::Line(line.to_string())).unwrap();
        at = at.check(&Step::Line(line.to_string()), &witness).unwrap();
        while let Some(step) = holder.pending() {
            let witness = holder.step(&step).unwrap();
            at = at.check(&step, &witness).unwrap();
        }
    }
    println!("{taken} taken, {refused} not signed here");
    assert!(taken > lines.len() && refused > 300, "{taken} {refused}");
    assert_eq!(at.revision(), revision);
    assert!(at == *Holder::of(store.read().unwrap(), &text).unwrap().checkpoint());
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn the_key_that_counts_is_the_one_in_the_state() {
    let folder = std::env::temp_dir().join(format!("deals-keys-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let file = folder.join("a.deals");
    let mut store = Store::<Ledger>::with_fixture_keys(file.to_str().unwrap(), folder.join("keys"));
    store.key("bank").unwrap();
    for who in ["ann", "bob"] {
        let (statement, _) = store.key(who).unwrap();
        store.add(&statement).unwrap();
    }
    store.add("deposit ann 500\ndeposit bob 500\npay ann bob 5").unwrap();
    let text = std::fs::read_to_string(&file).unwrap();
    let last = text.lines().count() - 1;
    let holder = Holder::of(store_at(&text, last), &text_at(&text, last)).unwrap();
    let step = Step::Line(text.lines().last().unwrap().into());
    let first = holder.checkpoint().first;
    let person = |tree: &Tree, who: &str| match tree.get(&first, &Key::Person(who.into())) {
        Ok(Some(Value::Person(person))) => person.clone(),
        other => panic!("{other:?}"),
    };
    let keys = ["ann", "bob"].map(|who| person(&holder.tree, who).key);
    let code = |key: Option<Hash>| {
        let Holder { mut tree, .. } = Holder::of(store_at(&text, last), &text_at(&text, last)).unwrap();
        let mut at = holder.checkpoint().clone();
        let ann = Value::Person(Person { key, ..person(&tree, "ann") });
        tree.set(&first, Key::Person("ann".into()), Some(ann)).unwrap();
        at.root = tree.root();
        let paths = ["ann", "bob"].map(|who| Key::Person(who.into()).path(&first));
        let mut witness = vec![0];
        tree.show(&touching(paths.into(), true), 0, &mut witness);
        at.check(&step, &witness).map(|_| ()).map_err(|refusal| refusal.code)
    };
    assert_eq!(code(keys[0]), Ok(()));
    // The same line at the same place, and all else as it was.
    assert_eq!(code(keys[1]), Err(Code::Signature));
    assert_eq!(code(None), Err(Code::Signature));
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn whatever_is_added_is_covered_and_nothing_that_means_something_is_too_long() {
    let signature = 130;
    for event in &EVENTS {
        let longest = event.0.split(' ').map(|word| match word.trim_matches(['[', ']']) {
            "NAME" => LONG_NAME,
            "WHO" => NAME,
            "HEX" => 2 * PROOF_BYTES as usize,
            "N" => u64::MAX.to_string().len(),
            "sha256-HASH|check-HASH" => "sha256-".len() + 64,
            verb => {
                assert!(event.is_called(verb), "how long is {verb}?");
                verb.len()
            }
        });
        assert!(longest.map(|n| n + 1).sum::<usize>() + signature < LINE_BYTES, "{}", event.0);
    }
    let folder = std::env::temp_dir().join(format!("deals-longest-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let file = folder.join("deals").to_str().unwrap().to_string();
    let mut store = lines::Store::<Ledger>::with_fixture_keys(&file, folder.join("keys"));
    let (id, who, text) = ("n".repeat(LONG_NAME), "w".repeat(NAME), vec![b'x'; PROOF_BYTES as usize]);
    store.key("ann").unwrap();
    let key = store.key(&who).unwrap().0;
    store.add(&key).unwrap();
    store
        .add(&format!(
            "deposit ann 100\ndeposit {who} 100\noffer {id} ann 9 {who} sha256-{}\noffer c ann 9",
            sha(&text)
        ))
        .unwrap();
    store.add(&format!("prove {id} {who} {}", lines::to_hex(&text))).unwrap();
    let remark = |bytes: usize| format!("#{}", "x".repeat(bytes - 1));
    store.add(&remark(LINE_BYTES)).unwrap();
    let before = std::fs::read_to_string(&file).unwrap();
    for (long, why) in [
        (remark(LINE_BYTES + 1), "line_too_long: at most 16384 bytes"),
        (format!("deposit ann 1 {}", remark(LINE_BYTES - signature)), "line_too_long: at most 16384 bytes"),
        (format!("claim c {who} {}", "00".repeat(LINE_BYTES)), "this has more than 4096 bytes"),
    ] {
        let said = store.add(&long).unwrap_err();
        assert!(said.contains(why), "{said}");
    }
    assert_eq!(std::fs::read_to_string(&file).unwrap(), before);
    let mut holder = Holder::default();
    before.lines().for_each(|line| {
        holder.step(&Step::Line(line.into())).unwrap_or_else(|why| panic!("{why:?}: {}", &line[..20.min(line.len())]));
    });
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn a_checkpoint_whose_hash_has_counted_too_much_is_malformed() {
    let pair = Pair::of(&["deposit u0 900", &format!("#{}", "x".repeat(100))]);
    let bytes = pair.holder.checkpoint().bytes();
    assert_eq!(bytes[COUNT..COUNT + 8], 1u64.to_le_bytes());
    for (at, byte) in [(0, 2), (6, 128), (7, 255)] {
        let mut bytes = bytes.clone();
        bytes[COUNT + at] = byte;
        assert_eq!(Checkpoint::read(&bytes).unwrap_err().code, Code::Malformed);
    }
}
