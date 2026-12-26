//! What others can put beside the ways of a step: a rightful one can always be checked, and no leaf that goes takes
//! something with it. The first attacks here came from somebody who was asked to break the check.

use lines::Document;
use lines::dice::{Dice, rounds};
use sha2::{Digest, Sha256};

use crate::ledger::{Phase, Purse};
use crate::local::{Checkpoint, Code, Holder, Step, WAYS, WITNESS_BYTES};
use crate::localtests::{Names, Pair, TEXT_RULES, lie, line};
use crate::rules::{JUDGE_WINDOW, PROOF_BYTES, WINDOW};
use crate::tests::{hex, ledger, sha};
use crate::tree::{DEPTH, Hash, Key, NUMBER_BYTES, Sums, Tree, WAY_BYTES};
use crate::weigh::us;

/// Every kind of step at its largest: with the longest names, and where it can be, with a leaf that is taken out.
fn largest() -> Vec<(&'static str, Vec<String>, Step)> {
    let [payer, maker, other, judge, second] = ["p", "m", "o", "j", "k"].map(|who| who.repeat(100));
    let [id, next, fund, request] = ["i", "n", "f", "r"].map(|name| name.repeat(500));
    let program = format!("lacks {}", "x".repeat(PROOF_BYTES as usize - 6)).into_bytes();
    let (proof, check) = (format!("sha256-{}", sha(b"1")), format!("check-{}", sha(&program)));
    let days = |days: u64| vec!["day".to_string(); days as usize];
    let start = |lines: &[String]| {
        let people = [&payer, &maker, &other].map(|who| format!("deposit {who} 4000"));
        [&people[..], &[format!("judge {judge}"), format!("judge {second}")], lines].concat()
    };
    let offer = format!("offer {id} {payer} 1000 {maker}");
    let claim = format!("claim {id} {maker} 31");
    let open = [offer.clone(), claim.clone()];
    let disputed = [&open[..], &[format!("dispute {id} {other}")]].concat();
    let doubted = [&disputed[..], &[format!("refute {id} {judge}")]].concat();
    let joined = [format!("offer {id} {payer} 4000 {maker} {proof}"), format!("join {id} {payer} {fund} 9 2 4 4000")];
    let mixed = [format!("grant {payer} 9"), format!("offer {id} {payer} 4009 {proof}")];
    let mixed = [&mixed[..], &[format!("join {id} {payer} {fund} 9 2 4 4000")]].concat();
    let line = |line: String| Step::Line(line);
    let reserve = format!("reserve {fund} {maker} {request}");
    let with = |lines: &[String], more: Vec<String>| start(&[lines, &more].concat());
    vec![
        ("grant", start(&[]), line(format!("grant {payer} 1000"))),
        ("deposit", start(&[]), line(format!("deposit {payer} 1000 {id}"))),
        ("withdraw", start(&[]), line(format!("withdraw {payer} 4000 {id}"))),
        ("pay", start(&[]), line(format!("pay {payer} {maker} 4000 {id}"))),
        ("judge", start(&[]), line(format!("judge {payer}"))),
        ("check", start(&[]), line(format!("check {}", hex(&program)))),
        (
            "offer",
            with(&[], vec![format!("check {}", hex(&program))]),
            line(format!("offer {id} {payer} 4000 {maker} {check}")),
        ),
        ("cancel", start(&joined), line(format!("cancel {id} {payer}"))),
        (
            "cancel by the maker",
            with(&open[..1], vec![format!("withdraw {maker} 4000")]),
            line(format!("cancel {id} {maker}")),
        ),
        ("claim", start(&open[..1]), line(claim.clone())),
        (
            "prove",
            with(&[], vec![format!("check {}", hex(&program)), format!("offer {id} {payer} 4000 {maker} {check}")]),
            line(format!("prove {id} {maker} 31")),
        ),
        (
            "reuse",
            with(
                &[format!("offer {id} {payer} 1000 {maker} {proof}"), format!("prove {id} {maker} 31")],
                vec![format!("offer {next} {payer} 1000 {maker} {proof}")],
            ),
            line(format!("reuse {next} {maker} {id}")),
        ),
        ("dispute", with(&open, vec![format!("withdraw {other} 3000")]), line(format!("dispute {id} {other}"))),
        ("clear", start(&disputed), line(format!("clear {id} {judge}"))),
        ("refute", start(&disputed), line(format!("refute {id} {judge}"))),
        ("refute by the second", start(&doubted), line(format!("refute {id} {second}"))),
        ("accept", start(&disputed), line(format!("accept {id} {payer}"))),
        ("join", start(&joined[..1]), line(joined[1].clone())),
        ("reserve", start(&joined), line(reserve.clone())),
        ("day", start(&[]), line("day".into())),
        ("season", start(&[]), line("season".into())),
        ("assign", with(&joined, vec![reserve]), Step::Assign(id.as_str().into())),
        ("settle a fund", with(&joined, days(2)), Step::Settle(id.as_str().into())),
        ("settle a claim", with(&open, days(WINDOW)), Step::Settle(id.as_str().into())),
        ("settle a dispute", with(&disputed, days(JUDGE_WINDOW)), Step::Settle(id.as_str().into())),
        ("settle what one judge refuted", with(&doubted, days(WINDOW)), Step::Settle(id.as_str().into())),
        (
            "expire",
            with(&[], vec![format!("withdraw {payer} 4000"), format!("grant {payer} 9"), "season".into()]),
            Step::Expire(Key::Person(payer.as_str().into())),
        ),
        ("expire an order", with(&mixed, vec!["season".into()]), Step::Expire(Key::Order(id.as_str().into()))),
    ]
}

/// The state in which this step is next, by who holds it all.
fn before(lines: &[String], step: &Step) -> Holder {
    let mut holder = Holder::default();
    for (nth, line) in lines.iter().enumerate() {
        holder.step(&Step::Line(line.clone())).unwrap_or_else(|why| panic!("{line}: {why:?}"));
        while let Some(pending) = holder.pending().filter(|pending| nth + 1 < lines.len() || pending != step) {
            holder.step(&pending).unwrap();
        }
    }
    holder
}

/// Somebody has put a leaf beside each level of each way. Nobody can: a name for the last level takes 2^256 hashes. The
/// check can't tell, since these leaves are only beside the ways.
#[test]
fn a_step_can_be_checked_whatever_is_beside_its_ways_at_every_level() {
    let bound = NUMBER_BYTES + PROOF_BYTES as usize + WAYS * WAY_BYTES;
    assert_eq!(bound, WITNESS_BYTES);
    let much = Purse { free: 1 << 52, earned: 1 << 52 };
    let sums = Sums { held: much, escrow: much, judges: 1 << 52, ends: Some(1 << 59) };
    let (mut most, mut most_ways) = (0, 0);
    for (name, lines, step) in largest() {
        let mut holder = before(&lines, &step);
        let touched = holder.show(&step).unwrap_or_else(|why| panic!("{name}: {why:?}")).1.touched();
        let alone = holder.show(&step).unwrap().0.len();
        for (path, _) in &touched {
            for level in 0..DEPTH {
                let mut beside = *path;
                beside[level / 8] ^= 128 >> (level % 8);
                if touched.iter().all(|(other, _)| *other != beside) {
                    holder.tree.put_beside(beside, sums);
                }
            }
        }
        holder.at.root = holder.tree.root();
        let Sums { held, escrow, .. } = holder.at.root.sums;
        let places = [escrow, holder.at.fees, holder.at.expired, holder.at.withdrawn];
        holder.at.issued = places.into_iter().try_fold(held, Purse::plus).unwrap();
        let at = Checkpoint::read(&holder.checkpoint().bytes()).unwrap();
        let witness = holder.step(&step).unwrap_or_else(|why| panic!("{name}: {why:?}"));
        let mut after = at.clone();
        let time = us(|| after = at.check(&step, &witness).unwrap());
        assert!(after == *holder.checkpoint() && after.root == holder.tree.root(), "{name}");
        println!("{name}: {} ways, {alone} bytes alone, {} at most, {time:.0} us", touched.len(), witness.len());
        assert!(witness.len() <= NUMBER_BYTES + PROOF_BYTES as usize + touched.len() * WAY_BYTES, "{name}");
        (most, most_ways) = (most.max(witness.len()), most_ways.max(touched.len()));
    }
    println!("{most} bytes at most, of {WITNESS_BYTES}");
    assert_eq!(most_ways, WAYS);
    // The bound isn't far from what can be needed.
    assert!(most * 4 > WITNESS_BYTES * 3, "{most}");
}

/// How many bits two paths share from the start.
fn common(a: &Hash, b: &Hash) -> usize {
    a.iter().zip(b).position(|(x, y)| x != y).map_or(256, |i| i * 8 + (a[i] ^ b[i]).leading_zeros() as usize)
}

/// The day after its fund closes, an order ends, and with it the last one of its payer there. Others have put orders with
/// long names beside each way of that step. Such a name costs about 2^k hashes for level k, and once made the witness
/// larger than any may be: then nobody could check anything after it.
#[test]
fn others_cannot_make_the_witness_of_a_rightful_step_too_large_with_long_names() {
    const LEVELS: usize = 12;
    let first = "# ours";
    let ledger: Hash = Sha256::digest(first).into();
    let proof = format!("sha256-{}", sha(b"1"));
    let keys = [
        Key::Order("vo".into()),
        Key::Person("vic".into()),
        Key::Fund("vf".into()),
        Key::Backer("vf".into(), "vic".into()),
    ];
    let ways = keys.map(|key| key.path(&ledger));
    let (payer, maker, fund, stem) = ("A".repeat(100), "M".repeat(100), "G".repeat(500), "x".repeat(490));
    // Beside each way, an order at each level.
    let mut found = vec![vec![None; LEVELS]; ways.len()];
    for id in (0..).map(|n| format!("{stem}{n:010}")) {
        let path = Key::Order(id.as_str().into()).path(&ledger);
        for (way, levels) in ways.iter().zip(&mut found) {
            if let Some(place @ None) = levels.get_mut(common(way, &path)) {
                *place = Some(id.clone());
            }
        }
        if found.iter().flatten().all(Option::is_some) {
            break;
        }
    }
    let mut ids: Vec<String> = found.into_iter().flatten().flatten().collect();
    ids.sort_unstable();
    ids.dedup();
    let mut lines = vec![first.to_string(), format!("deposit {payer} {}", 21 * ids.len())];
    for id in &ids {
        lines.push(format!("offer {id} {payer} 21 {maker} {proof}"));
        lines.push(format!("join {id} {payer} {fund} 1 999999999 1000000000 21"));
    }
    let victim =
        ["deposit vic 100", &format!("offer vo vic 30 {proof}"), "join vo vic vf 1 3 9 30", "day", "day", "day"];
    lines.extend(victim.map(String::from));
    let step = Step::Settle("vo".into());
    let mut holder = before(&lines, &step);
    let at = holder.checkpoint().clone();
    let witness = holder.step(&step).unwrap();
    assert!(at.check(&step, &witness).unwrap() == *holder.checkpoint());
    // Whole, the leaves beside the ways would have taken 1300 bytes for each level of each way.
    println!("{} orders beside the ways, {} bytes", ids.len(), witness.len());
    assert!(witness.len() < ways.len() * (LEVELS + 8) * 100, "{}", witness.len());
}

#[derive(Default)]
struct Taken {
    beside_a_leaf: u64,
    beside_a_branch: u64,
    deep: u64,
}

fn deep_round(_: u64, dice: &mut Dice) -> [u64; 9] {
    let first = "# deep";
    let mut pair = Pair::new();
    assert!(pair.add(first));
    static NAMES: std::sync::OnceLock<Names> = std::sync::OnceLock::new();
    let names = NAMES.get_or_init(|| Names::deep(&Sha256::digest(first).into()));
    for judge in names.judges().iter().take(dice.roll(4) as usize) {
        assert!(pair.add(&format!("judge {judge}")));
    }
    let ledger = pair.holder.checkpoint().first;
    let leaves = |pair: &Pair| {
        let mut leaves = Vec::new();
        pair.holder.tree.each(&mut |key, _| leaves.push(key.path(&ledger)));
        leaves
    };
    let (mut counts, mut there) = (Taken::default(), leaves(&pair));
    for _ in 0..120 {
        for line in line(dice, &pair.whole, names).split('\n') {
            pair.add(line);
            let now = leaves(&pair);
            for gone in there.iter().filter(|path| !now.contains(path)) {
                let shared = || there.iter().filter(|other| *other != gone).map(|other| common(gone, other));
                let most = shared().max().unwrap_or(0);
                let beside = shared().filter(|bits| *bits == most).count();
                counts.beside_a_leaf += u64::from(beside == 1);
                counts.beside_a_branch += u64::from(beside > 1);
                counts.deep += u64::from(most >= 11);
            }
            there = now;
        }
    }
    let lies = lie(&pair, dice, names);
    let Taken { beside_a_leaf, beside_a_branch, deep } = counts;
    let mut counts = [beside_a_leaf, beside_a_branch, deep, 0, 0, 0, 0, 0, 0];
    counts[3..].copy_from_slice(&lies);
    counts
}

#[test]
fn ledgers_with_long_shared_paths_are_checked_as_they_are_replayed() {
    let counts = rounds(60, deep_round);
    println!("taken out beside a leaf, beside a branch, at level 12 or more: {:?}", &counts[..3]);
    println!("refused: bits, lengths, other steps, names, branches, left out: {:?}", &counts[3..]);
    assert!(counts.iter().all(|count| *count > 10), "{counts:?}");
}

/// Rare states, each line taken or refused by both, with the same state after it.
#[test]
fn rare_sequences_are_checked_as_they_are_replayed() {
    let h = format!("sha256-{}", sha(b"1"));
    let [id, who, other, name] = [("i", 500), ("w", 100), ("o", 100), ("n", 500)].map(|(c, n)| c.repeat(n));
    let check = format!("check-{}", sha(TEXT_RULES.as_bytes()));
    let program = hex(TEXT_RULES.as_bytes());
    let sequences = [
        // A reserved order holds free and earned tokens when the season ends, and is proved after.
        format!(
            "grant u1 10|deposit u1 100|offer o1 u1 50 {h}|join o1 u1 f 1 5 9 40|reserve f u2 r|season|prove o1 u2 31|\
             season"
        ),
        // The same, and nobody proves it before it is due.
        format!(
            "grant u1 10|deposit u1 100|offer o1 u1 50 {h}|join o1 u1 f 1 5 9 40|reserve f u2 r|season|day|day|day|day|\
             day|day|day|day|day|day|prove o1 u2 31"
        ),
        // Free tokens only: the order can't join, and a season ends it.
        format!("grant u1 100|offer o1 u1 50 {h}|join o1 u1 f 1 5 9 0|season|day"),
        // Who disputes with all they have leaves nothing when a judge clears it.
        "deposit u0 10|deposit u1 900|judge u3|offer c0 u0 10|claim c0 u1|dispute c0 u0|clear c0 u3|cancel c0 u0|\
         dispute c0 u0"
            .into(),
        // The same with a refute by the only judge, and then a second judge.
        "deposit u0 10|deposit u1 900|judge u3|offer c0 u0 10|claim c0 u1|dispute c0 u0|refute c0 u3|judge u4|\
         offer c1 u0 9"
            .into(),
        // A payer, maker, judge and backer at once, against two judges.
        format!(
            "judge u2|judge u3|judge u4|deposit u2 900|deposit u1 900|grant u2 33|offer a u2 50 {h}|join a u2 g 1 3 6 50|\
             offer b u1 60 {h}|join b u1 f 1 4 8 60|reserve f u2 r|offer c u2 40|claim c u1|dispute c u2|refute c u3|\
             clear c u4|refute c u2|dispute c u4|refute c u3|refute c u2|day|day|day|prove b u2 31|reserve g u1 s{}",
            "|day".repeat(15)
        ),
        // A name for a person, an order, a fund and a request, the longest names, and letters of 가-힣.
        format!(
            "deposit x 900|deposit 가나다 900|offer x 가나다 30 {h}|join x 가나다 x 1 3 5 30|pay x 가나다 20 x|\
             reserve x x x|prove x x 31|deposit {who} 1000000000|offer {id} {who} 1000000000 {other} {check}|\
             check {program}|offer {id} {who} 1000000000 {other} {check}|join {id} {who} {id} 1 3 5 1000000000|\
             reserve {id} {other} {id}|prove {id} {other} 31|withdraw {other} 950000000 {name}|\
             withdraw {other} 950000000 {name}"
        ),
        // Amounts at the edges, and a pay that empties the payer.
        "deposit u0 1000000000|deposit u0 1000000000|pay u0 u1 2000000000|pay u0 u1 1000000000|pay u0 u1 1000000000|\
         pay u1 u0 21|pay u1 u0 20|withdraw u0 19|withdraw u0 1|offer z u1 1|offer z u1 19|offer z u1 21|cancel z u1|\
         offer z u1 21"
            .into(),
        // What is written oddly: remarks, other spaces, a line end, a statement in capitals.
        "deposit u0 900 # a remark|deposit\u{3000}u1\t900|day\r|#|   |Day|deposit u0 0900|deposit u0 +9|pay u0 u1 21#x|\
         offer c0 u0 21 SHA256-AB"
            .into(),
    ];
    let mut counts = [0; 2];
    for lines in &sequences {
        let mut pair = Pair::new();
        for line in lines.split('|') {
            counts[usize::from(!pair.add(line))] += 1;
        }
        lie(&pair, &mut Dice(7), &Names::few());
    }
    println!("taken, refused: {counts:?}");
    assert!(counts[0] > 80 && counts[1] > 20, "{counts:?}");
}

/// Branches with nothing in them take a byte each and would take a hash each, as many as there is room for.
#[test]
fn bytes_that_only_ask_for_work_are_refused_after_a_bounded_amount_of_it() {
    fn nothing(depth: usize) -> Vec<u8> {
        if depth == 0 { vec![0] } else { [vec![2], nothing(depth - 1), nothing(depth - 1)].concat() }
    }
    let bytes = [vec![0], nothing(16)].concat();
    assert!(bytes.len() <= WITNESS_BYTES && bytes.len() * 2 > WITNESS_BYTES);
    let mut said = None;
    let time = us(|| said = Checkpoint::default().check(&Step::Line("day".into()), &bytes).err());
    println!("{} bytes refused after {time:.0} us", bytes.len());
    assert_eq!(said.unwrap().code, Code::Malformed);
}

/// The totals at the root don't tell where something is, or that of two days somebody changed the later one.
#[test]
fn what_each_branch_holds_is_in_the_hash_above_it() {
    let root = |ends: [u64; 2], free: [u64; 2]| {
        let mut tree = Tree::default();
        for (side, first) in [0, 128].into_iter().enumerate() {
            let held = Purse { free: free[side], earned: 0 };
            tree.put_beside([first; 32], Sums { held, ends: Some(ends[side]), ..Sums::default() });
        }
        tree.root()
    };
    for [one, other] in [
        [root([5, 9], [1, 2]), root([5, 8], [1, 2])],
        [root([9, 5], [1, 2]), root([8, 5], [1, 2])],
        [root([5, 5], [1, 2]), root([5, 5], [2, 1])],
    ] {
        assert_eq!(one.sums, other.sums);
        assert_ne!(one.hash, other.hash);
    }
}

/// The path of a name says nothing about where it is in another ledger.
#[test]
fn names_that_are_close_in_one_ledger_are_not_in_another() {
    let [one, two] = ["# one", "# two"].map(|first| {
        let mut holder = Holder::of(&ledger(), "").unwrap();
        holder.step(&Step::Line(first.into())).unwrap();
        holder.checkpoint().first
    });
    let path = |ledger: &Hash, n: u64| Key::Person(format!("p{n}").into()).path(ledger);
    let close = (1..1 << 12).max_by_key(|n| common(&path(&one, 0), &path(&one, *n))).unwrap();
    assert!(common(&path(&one, 0), &path(&one, close)) >= 9);
    assert!(common(&path(&two, 0), &path(&two, close)) < 9);
    // The leaves of a ledger are where its first line puts them, also if that line touches somebody.
    let mut whole = ledger();
    whole.add(0, "deposit p0 9").unwrap();
    let mut holder = Holder::default();
    holder.step(&Step::Line("deposit p0 9".into())).unwrap();
    assert!(holder.checkpoint() == Holder::of(&whole, "deposit p0 9\n").unwrap().checkpoint());
    assert_eq!(whole.claims().values().filter(|claim| claim.phase == Phase::Offered).count(), 0);
}

#[test]
fn each_child_hash_counts_even_when_the_totals_match() {
    let root = |left, right| {
        let mut tree = Tree::default();
        tree.put_beside([left; 32], Sums::default());
        tree.put_beside([right; 32], Sums::default());
        tree.root()
    };
    let original = root(0, 128);
    for changed in [root(1, 128), root(0, 129)] {
        assert_eq!(original.sums, changed.sums);
        assert_ne!(original.hash, changed.hash);
    }
}
