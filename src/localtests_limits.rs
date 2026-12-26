use super::*;

#[test]
fn a_witness_is_of_one_state_and_has_each_leaf_once() {
    let people = [("u0", 900), ("u1", 900), ("u2", 900), ("u3", 900), ("u4", 900)];
    let mut later = people;
    later.iter_mut().for_each(|person| person.1 -= 100);
    let (old, new) = (holding(&people), holding(&later));
    let (one, two) = (whole(&people).1, whole(&later).1);
    let ([left, right], [new_left, new_right]) = (branches(&one), branches(&two));
    let step = Step::Line("pay u0 u1 100".into());
    let code = |at: &Checkpoint, tree: &[&[u8]]| {
        at.check(&step, &[&[0][..], &tree.concat()].concat()).map(|_| ()).map_err(|refusal| refusal.code)
    };
    assert_eq!(code(&old, &[&[2], left, right]), Ok(()));
    assert_eq!(code(&new, &[&[2], new_left, new_right]), Ok(()));
    for at in [&old, &new] {
        assert_eq!(code(at, &[&[2], left, new_right]), Err(Code::OtherState), "two states mixed");
        assert_eq!(code(at, &[&[2], new_left, right]), Err(Code::OtherState), "two states mixed");
        assert_eq!(code(at, &[&[2], left, left]), Err(Code::OtherState), "a branch twice");
        assert_eq!(code(at, &[&[2], right, left]), Err(Code::OtherState), "a branch at the place of the other");
        assert_eq!(code(at, &[&[2], left, &[0]]), Err(Code::OtherState), "a branch dropped");
    }
    for gone in 0..people.len() {
        let rest: Vec<_> = people.iter().enumerate().filter(|(i, _)| *i != gone).map(|(_, person)| *person).collect();
        assert_eq!(code(&old, &[&whole(&rest).1[1..]]), Err(Code::OtherState), "a leaf dropped");
    }
    let one = whole(&people[..1]).1;
    assert_eq!(code(&holding(&people[..1]), &[&[2], &one[1..], &one[1..]]), Err(Code::OtherState), "a leaf twice");
    // The totals of a branch that isn't shown are part of the hash above it.
    let cut = |change: u64| {
        let mut root = Tree::read(&mut Reader(right), &SOME, 1).unwrap().root();
        root.sums.held.earned += change;
        let mut bytes = vec![3];
        root.write(&mut bytes);
        bytes
    };
    assert_ne!(code(&old, &[&[2], left, &cut(0)]), Err(Code::OtherState));
    assert_eq!(code(&old, &[&[2], left, &cut(1)]), Err(Code::OtherState), "wrong totals");
}

#[test]
fn a_step_counts_only_at_its_place_and_in_its_season() {
    let mut pair = Pair::of(&["grant u0 50", "grant u1 60"]);
    let start = pair.holder.checkpoint().clone();
    let from = pair.shown.len();
    ["pay u0 u1 30", "pay u1 u0 40", "season", "grant u0 50", "season"].iter().for_each(|line| assert!(pair.add(line)));
    let shown = &pair.shown[from..];
    let code = |at: &Checkpoint, (_, step, witness): &Shown| at.check(step, witness).unwrap_err().code;
    assert_eq!(code(&start, &shown[1]), Code::OtherState, "the second before the first");
    let after = start.check(&shown[0].1, &shown[0].2).unwrap();
    assert_eq!(code(&after, &shown[0]), Code::OtherState, "one twice");
    let expiries: Vec<&Shown> = shown.iter().filter(|step| matches!(step.1, Step::Expire(_))).collect();
    assert_eq!(expiries.len(), 3);
    assert_eq!(code(&start, expiries[0]), Code::OtherState, "before its season");
    assert_eq!(code(&expiries[2].0, expiries[0]), Code::OtherState, "a season later");
    // Also with the right witness nothing ends while no season does, and nothing else happens while one does.
    assert_eq!(refusal(&mut Pair::of(&["grant u0 50"]).holder, Step::Expire(Key::Person("u0".into()))), Code::Rule);
    let mut holder = Pair::of(&["grant u0 50"]).holder;
    holder.step(&Step::Line("season".into())).unwrap();
    assert_eq!(refusal(&mut holder, Step::Line("grant u0 1".into())), Code::Unfinished);
    assert_eq!(refusal(&mut holder, Step::Expire(Key::Person("u1".into()))), Code::Rule);
    // Two ledgers with the same people and amounts are still two.
    let seasons = |lines: &[&str]| Pair::of(lines).holder.checkpoint().clone();
    let (one, two) = (seasons(&["season"]), seasons(&["season", "season"]));
    assert_eq!((one.root, one.seasons, two.seasons), (two.root, 1, 2));
    assert_ne!(one.hash(), two.hash());
    assert_eq!(one.hash().len(), 64);
    assert_eq!(Checkpoint::read(&two.bytes()).unwrap().seasons, 2);
}

#[test]
fn one_person_on_both_sides_is_refused_as_in_the_whole_ledger() {
    let proof = format!("sha256-{}", sha(b"1"));
    let offer = format!("offer c1 u0 50 {proof}");
    let mut pair = Pair::of(&["deposit u0 900", "deposit u1 900", "judge u0", "judge u1", "offer c0 u0 50", &offer]);
    let own = format!("offer c9 u0 50 u0 {proof}");
    for line in ["pay u0 u0 50", "offer c9 u0 50 u0", &own, "claim c0 u0", "prove c1 u0 31"] {
        assert!(!pair.add(line), "{line}");
    }
    assert!(pair.add("claim c0 u1"));
    assert!(!pair.add("dispute c0 u1"), "the maker about their own work");
    assert!(pair.add("dispute c0 u0"));
    for line in ["clear c0 u0", "clear c0 u1", "refute c0 u0", "refute c0 u1"] {
        assert!(!pair.add(line), "{line}: who is part of it can't judge it");
    }
}

#[test]
fn nothing_overflows_and_what_is_too_much_is_refused() {
    let mut pair = Pair::of(&["deposit u0 900"]);
    for n in [u64::MAX.to_string(), "18446744073709551616".into(), (1_u64 << 63).to_string(), "1000000001".into()] {
        for line in ["grant u0 N", "deposit u0 N", "pay u0 u1 N", "withdraw u0 N", "offer c0 u0 N"] {
            assert!(!pair.add(&line.replace('N', &n)), "{line} {n}");
        }
    }
    // From a commitment in which something is missing already, nobody goes on.
    let mut wrong = holding(&[("u0", 900)]);
    wrong.issued.earned += 1;
    let after = wrong.check(&Step::Line("pay u0 u1 100".into()), &whole(&[("u0", 900)]).1);
    assert_eq!(after.unwrap_err().code, Code::Unbalanced);
    // A count is one for each line at most, and no text is that long. Also then nobody makes a checkpoint that can't be read.
    for (line, code) in [("day", Code::TooLarge), ("season", Code::TooLarge), ("deposit u0 1", Code::TooLarge)] {
        let mut late = holding(&[("u0", 900)]);
        (late.day, late.seasons, late.length) = (MOST, MOST, MOST - 2);
        let mut bytes = late.bytes();
        bytes[COUNT..COUNT + 8].copy_from_slice(&(late.length / 64).to_le_bytes());
        let late = Checkpoint::read(&bytes).unwrap();
        let after = late.check(&Step::Line(line.into()), &whole(&[("u0", 900)]).1);
        assert_eq!(after.unwrap_err().code, code, "{line}");
    }
}

/// What was issued, what people have and what they took out go as far as the ledger itself can count. Where it stops, the
/// check refuses, and every checkpoint before that reads.
#[test]
fn totals_go_as_far_as_those_of_the_ledger() {
    let text = "# a ledger\n";
    let earned = |earned| Purse { free: 0, earned };
    let most = u64::MAX;
    let cases = [
        (earned(20), earned(MOST - 20)),
        (earned(MOST), earned(MOST)),
        (earned(1000), earned(most - 1005)),
        (earned(most - 5), earned(0)),
        (Purse { free: 3, earned: most - 8 }, earned(0)),
        (Purse { free: most - 1005, earned: 1000 }, earned(0)),
    ];
    let lines =
        ["deposit u0 1", "deposit u0 5", "deposit u0 6", "deposit u1 5", "deposit u1 6", "grant u0 5", "grant u0 6"];
    let more = ["grant u1 6", "pay u0 u1 1000", "withdraw u0 20", "withdraw u0 1000", "offer c0 u0 1000", "judge u0"];
    let mut counts = [0; 3];
    for (purse, withdrawn) in cases {
        for line in lines.into_iter().chain(more) {
            let real = std::panic::catch_unwind(|| {
                let mut whole = ledger();
                whole.hold("u0", purse, withdrawn);
                whole.add(text.len() as u64, line)?;
                whole.settle();
                Ok::<_, String>(whole)
            });
            let mut whole = ledger();
            whole.hold("u0", purse, withdrawn);
            let mut holder = Holder::of(&whole, text).unwrap();
            assert!(Checkpoint::read(&holder.checkpoint().bytes()).unwrap() == *holder.checkpoint());
            let mine = holder.step(&Step::Line(line.into())).map_err(|refusal| refusal.code);
            match real {
                Ok(Ok(whole)) => {
                    assert_eq!(mine.map(|_| ()), Ok(()), "{purse:?} {withdrawn:?} {line}");
                    let after = Holder::of(&whole, &format!("{text}{line}\n")).unwrap();
                    assert!(after.checkpoint() == holder.checkpoint(), "{line}");
                    assert!(Checkpoint::read(&holder.checkpoint().bytes()).unwrap() == *holder.checkpoint());
                    counts[0] += 1;
                }
                Ok(Err(_)) => {
                    assert_eq!(mine, Err(Code::Rule), "{purse:?} {line}");
                    counts[1] += 1;
                }
                Err(_) => {
                    assert_eq!(mine, Err(Code::TooLarge), "{purse:?} {withdrawn:?} {line}");
                    counts[2] += 1;
                }
            }
        }
    }
    println!("taken, refused, more than the ledger can count: {counts:?}");
    assert!(counts.iter().all(|count| *count > 2), "{counts:?}");
    let (mut tree, _) = whole(&[("ann", u64::MAX)]);
    let bob = Value::Person(Person { purse: Purse { free: 0, earned: 1 }, ..Person::default() });
    assert_eq!(tree.set(&SOME, Key::Person("bob".into()), Some(bob)), Err(Fault::TooLarge));
}

/// What one gives to another never counts for both, not even while a step is written.
#[test]
fn a_payment_of_nearly_all_there_can_be_is_taken_whoever_comes_first() {
    for (maker, room, n) in
        [("z", 5, 1000), ("a", 5, 1000), ("a", 949, 1000), ("a", 950, 1000), ("a", 0, 1_000_000_000)]
    {
        let (line, mut whole) = (format!("pay m {maker} {n}"), ledger());
        whole.hold("m", Purse { free: 0, earned: u64::MAX - room }, Purse::default());
        let mut holder = Holder::of(&whole, "# a\n").unwrap();
        whole.add(4, &line).unwrap();
        whole.settle();
        holder.step(&Step::Line(line.clone())).unwrap_or_else(|why| panic!("{line}, {room}: {why:?}"));
        assert!(holder.checkpoint() == Holder::of(&whole, &format!("# a\n{line}\n")).unwrap().checkpoint(), "{line}");
    }
}

/// An order gives back what doesn't end with the season. Its payer may have no room for it until their free tokens are
/// gone, and which leaf comes first depends on the first line.
#[test]
fn a_season_ends_in_the_order_of_pending_also_near_all_there_can_be() {
    for nth in 0..8 {
        let mut pair = Pair::new();
        pair.text = format!("# season {nth}\n");
        pair.whole.hold("m", Purse { free: 1000, earned: u64::MAX - 1000 }, Purse::default());
        pair.holder = Holder::of(&pair.whole, &pair.text).unwrap();
        for line in ["offer c m 1500", "grant m 1400", "season"] {
            assert!(pair.add(line), "{nth}: {line}");
        }
    }
}
