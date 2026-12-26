use super::*;

fn hostile_round(round: u64, dice: &mut Dice) -> [u64; 6] {
    let (mut pair, names) = (Pair::new(), Names::few());
    while pair.shown.len() < 60 {
        for line in line(dice, &pair.whole, &names).split('\n').take(1 + round as usize % 8) {
            pair.add(line);
        }
    }
    lie(&pair, dice, &names)
}

/// Shows something else for every step of this ledger, and says how often that was refused.
pub fn lie(pair: &Pair, dice: &mut Dice, names: &Names) -> [u64; 6] {
    let mut counts = [0; 6];
    let mut attack = |kind: usize, at: &Checkpoint, step: &Step, witness: &[u8], right: &Checkpoint| {
        // Whatever the witness, there is one next state or none.
        match at.check(step, witness) {
            Ok(next) => assert!(next == *right, "{kind} {step:?}"),
            Err(refusal) => {
                assert_ne!(refusal.code, Code::Unbalanced);
                counts[kind] += 1;
            }
        }
    };
    for (i, (at, step, witness)) in pair.shown.iter().enumerate() {
        let right = pair.shown.get(i + 1).map_or(pair.holder.checkpoint(), |next| &next.0);
        for _ in 0..4 {
            let mut changed = witness.clone();
            changed[dice.roll(witness.len() as u64) as usize] ^= 1 << dice.roll(8);
            attack(0, at, step, &changed, right);
        }
        attack(1, at, step, &witness[..dice.roll(witness.len() as u64) as usize], right);
        attack(1, at, step, &[&witness[..], b"\0"].concat(), right);
        // The witness of another step, or for another time.
        let (_, _, other) = &pair.shown[dice.roll(pair.shown.len() as u64) as usize];
        attack(2, at, step, other, right);
        // Two people change places, or two branches.
        let text = |name: &str| [&[1, name.len() as u8][..], name.as_bytes()].concat();
        let (a, b) = (text(&pick(dice, &names.people)), text(&pick(dice, &names.people)));
        let mut swapped = witness.clone();
        for place in 0..if a.len() == b.len() { swapped.len() } else { 0 } {
            for (one, other) in [(&a, &b), (&b, &a)] {
                if witness[place..].starts_with(one) {
                    swapped[place..place + one.len()].copy_from_slice(other);
                }
            }
        }
        attack(3, at, step, &swapped, right);
        let mut from = Reader(witness);
        let length = from.number().unwrap() as usize;
        let program = from.bytes(length).unwrap();
        let tree = Tree::read(&mut Reader(from.0), &at.first, 0).unwrap();
        if from.byte() == Ok(2) {
            let both = from.0;
            Tree::read(&mut from, &at.first, 1).unwrap();
            let (left, right_side) = both.split_at(both.len() - from.0.len());
            attack(4, at, step, &[&[0, 2][..], right_side, left].concat(), right);
        }
        // One thing that is shown, or shown not to be there, is cut off, or shown as a leaf that is only beside the way: the
        // hash is right, and nobody may take it for nothing. That matters most for what is only read, like whether
        // somebody judges.
        let mut keys = names.keys();
        tree.each(&mut |key, _| keys.push(key.clone()));
        keys.sort_unstable();
        keys.dedup();
        let is_shown = |key: &&Key| tree.get(&at.first, key).is_ok();
        let shown: Vec<Hash> = keys.iter().filter(is_shown).map(|key| key.path(&at.first)).collect();
        for hidden in 0..shown.len() {
            let rest = [&shown[..hidden], &shown[hidden + 1..]].concat();
            let mut beside = shown[hidden];
            beside[31] ^= 1;
            for (paths, stay) in [(rest.clone(), true), (rest.clone(), false), ([&rest[..], &[beside]].concat(), true)]
            {
                let mut lean = Vec::new();
                write_number(&mut lean, length as u64);
                lean.extend(program);
                tree.show(&touching(paths, stay), 0, &mut lean);
                attack(5, at, step, &lean, right);
            }
        }
    }
    counts
}

#[test]
fn a_witness_that_was_changed_never_leads_to_another_state() {
    let counts = rounds(400, hostile_round);
    println!("refused: bits, lengths, other steps, names, branches, left out: {counts:?}");
    assert!(counts.iter().all(|count| *count > 5000), "{counts:?}");
}

#[test]
fn a_reader_of_bytes_from_anybody_only_ever_refuses() {
    let pair = Pair::of(&["deposit u0 900", "deposit u1 900", "offer c0 u0 20", "claim c0 u1 00"]);
    let bytes = pair.holder.checkpoint().bytes();
    let mut dice = Dice(5);
    let mut read = 0;
    for n in 0..200_000 {
        let mut any: Vec<u8> = if n % 2 == 0 { bytes.clone() } else { pair.shown[3].2.clone() };
        for _ in 0..1 + dice.roll(4) {
            let at = dice.roll(any.len() as u64) as usize;
            any[at] = [0, 1, 2, 3, 127, 128, 255, dice.roll(256) as u8][dice.roll(8) as usize];
        }
        any.truncate(1 + dice.roll(2 * any.len() as u64) as usize);
        // Also with a commitment that somebody made up, nothing overflows.
        if let Ok(at) = Checkpoint::read(&any) {
            read += 1;
            for (_, step, witness) in &pair.shown {
                _ = at.check(step, witness);
            }
        } else {
            let mut at = pair.shown[3].0.clone();
            let tree = Tree::read(&mut Reader(any.get(1..).unwrap_or_default()), &at.first, 0);
            let root = tree.as_ref().map_or(Tree::Empty.root(), Tree::root);
            at.root = root;
            _ = at.check(&pair.shown[3].1, &any);
        }
    }
    assert!(read > 1000, "{read}");
    let deep = [&[0][..], &[2; 5000]].concat();
    assert_eq!(Checkpoint::default().check(&Step::Line("day".into()), &deep).unwrap_err().code, Code::Malformed);
    let long = vec![0; WITNESS_BYTES + 1];
    assert_eq!(Checkpoint::default().check(&Step::Line("day".into()), &long).unwrap_err().code, Code::TooLarge);
}

#[test]
fn a_number_is_written_in_one_way() {
    for n in [0, 1, 127, 128, 1 << 14, MOST - 1, MOST, MOST + 1, 1 << 63, u64::MAX - 1, u64::MAX] {
        let mut bytes = Vec::new();
        write_number(&mut bytes, n);
        let mut from = Reader(&bytes);
        assert_eq!((from.total(), from.0.len()), (Ok(n), 0));
        assert_eq!(Reader(&bytes).number().is_ok(), n <= MOST, "{n}");
        // The same with a byte of nothing at the end.
        *bytes.last_mut().unwrap() |= 128;
        bytes.push(0);
        assert!(Reader(&bytes).total().is_err(), "{n}");
    }
    let nine = [255; 9];
    assert_eq!(Reader(&[&nine[..], &[1]].concat()).total(), Ok(u64::MAX));
    for more in [&[2][..], &[127], &[129, 0], &[128, 1]] {
        assert!(Reader(&[&nine[..], more].concat()).total().is_err(), "{more:?}");
    }
}

#[test]
fn parts_that_touch_nothing_in_common_can_change_places() {
    let ours = ["deposit u0 900", "offer c0 u0 50 u1", "deposit u1 400", "claim c0 u1", "accept c0 u0", "pay u1 u0 30"];
    let theirs = ["grant u2 177", "deposit u3 400", "offer c1 u2 60", "claim c1 u3", "dispute c1 u2", "pay u3 u2 90"];
    let end = |lines: Vec<&str>| {
        // Whose ledger it is shows in the root.
        let pair = Pair::of(&[&["# ours"], &lines[..]].concat());
        let at = pair.holder.checkpoint();
        (at.root, at.fees, at.issued)
    };
    let one = end([ours, theirs].concat());
    assert_eq!(one, end([theirs, ours].concat()));
    assert_eq!(one, end(ours.into_iter().zip(theirs).flat_map(|(a, b)| [a, b]).collect()));
}

#[test]
fn a_tree_depends_on_its_leaves_alone_and_shows_what_is_not_in_it() {
    let mut dice = Dice(3);
    let value = |n: u64| Value::Person(Person { undecided: n, ..Person::default() });
    for _ in 0..300 {
        let mut tree = Tree::default();
        let mut wanted = std::collections::BTreeMap::new();
        for _ in 0..40 {
            let key = Key::Person(format!("{}", dice.roll(25)).into());
            let new = (dice.roll(2) == 0).then(|| value(1 + dice.roll(9)));
            // As a holder shows it, for this key alone.
            let mut shown = Vec::new();
            tree.show(&[(key.path(&SOME), new.is_some())], 0, &mut shown);
            let mut part = Tree::read(&mut Reader(&shown), &SOME, 0).unwrap();
            assert_eq!(part.root(), tree.root());
            assert_eq!(part.get(&SOME, &key).unwrap(), wanted.get(&key));
            if new.is_some() || wanted.contains_key(&key) {
                part.set(&SOME, key.clone(), new.clone()).unwrap();
                tree.set(&SOME, key.clone(), new.clone()).unwrap();
            }
            assert_eq!(part.root(), tree.root());
            match new {
                Some(new) => _ = wanted.insert(key, new),
                None => _ = wanted.remove(&key),
            }
            let mut other = Tree::default();
            wanted.iter().rev().for_each(|(key, value)| other.set(&SOME, key.clone(), Some(value.clone())).unwrap());
            assert_eq!(other.root(), tree.root());
        }
    }
}

#[test]
fn an_empty_branch_cannot_be_passed_off_as_one_that_is_not_shown() {
    let value = |n: u64| Some(Value::Person(Person { undecided: n, ..Person::default() }));
    let key = |n: u64| Key::Person(format!("{n}").into());
    // Two leaves that share the first bit of their paths: beside them there is nothing.
    let first = key(0).path(&SOME)[0] >> 7;
    let other = (1..).find(|n| key(*n).path(&SOME)[0] >> 7 == first).unwrap();
    let mut tree = Tree::default();
    tree.set(&SOME, key(0), value(1)).unwrap();
    tree.set(&SOME, key(other), value(2)).unwrap();
    let mut shown = Vec::new();
    tree.show(&touching([0, other].map(|n| key(n).path(&SOME)).into(), true), 0, &mut shown);
    let at = if first == 0 { shown.len() - 1 } else { 1 };
    assert_eq!(shown[at], 0, "nothing is there");
    let mut lie = vec![3];
    Tree::Empty.root().write(&mut lie);
    let hidden = [&shown[..at], &lie, &shown[at + 1..]].concat();
    // It has the right hash, and without the other leaf it would have made a tree that is no ledger's.
    assert!(Tree::read(&mut Reader(&hidden), &SOME, 0).is_err());
}
