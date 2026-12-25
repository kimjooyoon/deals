//! Attacks on the check of one step. Two cases that the claims say cannot happen, and random ledgers whose trees have
//! long shared paths, so that leaves are taken out beside branches that are not shown.
//! BREAK_GRIND (log2 of the hashes spent on paths, default 30), BREAK_ROUNDS and BREAK_OFFSET (random rounds).

use std::collections::{BTreeMap, BTreeSet};

use lines::dice::{Dice, rounds};
use lines::{Document, Name};
use sha2::{Digest, Sha256};

use crate::Claim;
use crate::ledger::{Ledger, Phase, Purse};
use crate::local::{Checkpoint, Code, Holder, Step, WAYS, WITNESS_BYTES};
use crate::localtests::TEXT_RULES;
use crate::rules::{JUDGE_WINDOW, WINDOW};
use crate::tests::{hex, ledger, sha};
use crate::tree::{Fault, Hash, Key, MOST, Person, Reader, Root, Sums, Touched, Tree, Value, write_number};

fn env(name: &str, default: u64) -> u64 {
    std::env::var(name).ok().and_then(|value| value.parse().ok()).unwrap_or(default)
}

/// How many bits two paths share from the start.
fn common(a: &Hash, b: &Hash) -> usize {
    a.iter().zip(b).position(|(x, y)| x != y).map_or(256, |i| i * 8 + (a[i] ^ b[i]).leading_zeros() as usize)
}

fn head(a: &Hash) -> u64 {
    u64::from_be_bytes(a[..8].try_into().unwrap())
}

const DIGITS: &[u8; 62] = b"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";

fn nonce(mut n: u64, out: &mut [u8; 10]) {
    for byte in out.iter_mut().rev() {
        *byte = DIGITS[(n % 62) as usize];
        n /= 62;
    }
}

/// Ids of orders, `stem` and ten more letters, each the first found whose path shares exactly k bits with a target,
/// for each target and each k below `most`; then only those that are alone in the branch beside the target.
fn grind(salt: &Hash, stem: &str, targets: &[Hash], most: usize, tries: u64) -> Vec<String> {
    let mut start = [&b"K"[..], salt, &[2]].concat();
    write_number(&mut start, (stem.len() + 10) as u64);
    start.extend(stem.as_bytes());
    let start = Sha256::new_with_prefix(&start);
    let heads: Vec<u64> = targets.iter().map(head).collect();
    let workers = std::thread::available_parallelism().map_or(1, |n| n.get()) as u64;
    let found: Vec<Vec<Vec<Option<u64>>>> = std::thread::scope(|scope| {
        let running: Vec<_> = (0..workers)
            .map(|worker| {
                let (start, heads) = (start.clone(), &heads);
                scope.spawn(move || {
                    let mut slots = vec![vec![None; most]; heads.len()];
                    let mut tail = [0; 10];
                    for n in tries * worker / workers..tries * (worker + 1) / workers {
                        nonce(n, &mut tail);
                        let path: Hash = start.clone().chain_update(tail).finalize().into();
                        let first = head(&path);
                        for (slot, target) in slots.iter_mut().zip(heads) {
                            let k = (first ^ target).leading_zeros() as usize;
                            if k < most && slot[k].is_none() {
                                slot[k] = Some(n);
                            }
                        }
                    }
                    slots
                })
            })
            .collect();
        running.into_iter().map(|one| one.join().unwrap()).collect()
    });
    let mut chosen: Vec<(usize, Hash, String)> = Vec::new();
    for k in (0..most).rev() {
        for t in 0..targets.len() {
            let Some(n) = found.iter().filter_map(|slots| slots[t][k]).min() else { continue };
            let mut tail = [0; 10];
            nonce(n, &mut tail);
            let id = format!("{stem}{}", std::str::from_utf8(&tail).unwrap());
            let path = Key::Order(id.as_str().into()).path(salt);
            assert_eq!(common(&path, &targets[t]), k);
            let alone = chosen.iter().all(|(other, there, _)| common(&path, there) <= k.min(*other))
                && targets.iter().all(|target| common(&path, target) <= k);
            if alone {
                chosen.push((k, path, id));
            }
        }
    }
    chosen.into_iter().map(|(.., id)| id).collect()
}

fn written(lines: &[String]) -> (Ledger, String) {
    let (mut whole, mut text) = (ledger(), String::new());
    for line in lines {
        whole.add(text.len() as u64, line).unwrap_or_else(|why| panic!("{line}: {why}"));
        whole.settle();
        text += line;
        text.push('\n');
    }
    (whole, text)
}

/// Claim 2 and 7: the ledger ends an order of `vic` when its fund closes, and with it the last order of `vic` in it.
/// Others have put an order with long names beside each of the four paths at each depth; that costs about 2^(k+2)
/// hashes for depth k, and orders of 21 tokens that come back. Before 309fb98 the witness was then larger than any may be.
/// The names are ground for the first line of this ledger.
#[test]
#[ignore = "spends 2^BREAK_GRIND hashes, 2^30 without it"]
fn others_can_lengthen_the_paths_of_a_rightful_step_until_its_witness_is_too_large() {
    let tries = 1u64 << env("BREAK_GRIND", 30);
    let proof = format!("sha256-{}", sha(b"1"));
    let (payer, maker, fund) = ("A".repeat(100), "M".repeat(100), "G".repeat(500));
    let keys = [
        Key::Order("vo".into()),
        Key::Person("vic".into()),
        Key::Fund("vf".into()),
        Key::Backer("vf".into(), "vic".into()),
    ];
    let first = "# the second round";
    let salt: Hash = Sha256::digest(first).into();
    let targets: Vec<Hash> = keys.iter().map(|key| key.path(&salt)).collect();
    let start = std::time::Instant::now();
    let ids = grind(&salt, &"y".repeat(489), &targets, 48, tries);
    println!("{} ids beside the four paths from {tries} hashes in {:?}", ids.len(), start.elapsed());
    let victim = ["deposit vic 100".to_string(), format!("offer vo vic 30 {proof}"), "join vo vic vf 1 3 9 30".into()];
    let mut others = vec![format!("deposit {payer} {}", 21 * ids.len().max(1))];
    for id in &ids {
        others.push(format!("offer {id} {payer} 21 {maker} {proof}"));
        others.push(format!("join {id} {payer} {fund} 1 999999999 1000000000 21"));
    }
    let mut sizes = Vec::new();
    for lines in [victim.to_vec(), [&others[..], &victim[..]].concat()] {
        let (mut whole, text) = written(&[&[first.into()], &lines[..], &["day".into(), "day".into()]].concat());
        let mut holder = Holder::of(&whole, &text).unwrap();
        whole.add(text.len() as u64, "day").unwrap();
        whole.settle();
        assert_eq!(whole.claims()["vo"].phase, Phase::Cancelled, "the ledger takes the day and ends vo");
        holder.step(&Step::Line("day".into())).unwrap();
        assert_eq!(holder.pending(), Some(Step::Settle("vo".into())));
        let size = holder.show(&Step::Settle("vo".into())).unwrap().0.len();
        let depths: Vec<usize> = targets
            .iter()
            .map(|path| {
                let mut most = 0;
                holder.tree.each(&mut |key, _| {
                    let other = key.path(&salt);
                    if other != *path {
                        most = most.max(common(&other, path));
                    }
                });
                most + 1
            })
            .collect();
        println!("{} lines: the four paths have depths {depths:?}, the witness {size} bytes", lines.len());
        sizes.push(size);
        let result = holder.step(&Step::Settle("vo".into()));
        assert_eq!(result.map(|_| ()).map_err(|refusal| refusal.code), Ok(()), "{sizes:?}, at most {WITNESS_BYTES}");
    }
}

/// Claim 3 and 5: before 309fb98 a checkpoint that reads took a deposit to what no checkpoint may say.
#[test]
fn what_was_issued_passes_two_to_the_sixty_and_the_next_checkpoint_does_not_read() {
    let mut tree = Tree::default();
    let person = Person { purse: Purse { free: 0, earned: 20 }, ..Person::default() };
    let mut at = Checkpoint::default();
    (at.first, at.length) = ([7; 32], 9);
    tree.set(&at.first, Key::Person("w7".into()), Some(Value::Person(person))).unwrap();
    (at.root, at.issued.earned, at.withdrawn.earned) = (tree.root(), MOST, MOST - 20);
    let at = Checkpoint::read(&at.bytes()).expect("a checkpoint that reads");
    let mut witness = vec![0];
    tree.show(&[(Key::Person("w7".into()).path(&at.first), true)], 0, &mut witness);
    let next = at.check(&Step::Line("deposit w7 1".into()), &witness).expect("taken");
    assert!(next.issued.earned > MOST);
    assert!(Checkpoint::read(&next.bytes()).is_ok(), "issued {} and it does not read", next.issued.earned);
}

/// Claim 2: `commit` puts in what stays before it takes out what goes, and in the order of the keys. Somebody pays whose
/// name comes after that of whom they pay, or pays all they have: for a moment both have it, and the total above them
/// passes 2^64 though it is no larger before or after. The ledger takes the line.
#[test]
fn a_payment_near_the_most_that_can_be_counted_is_taken_whoever_comes_first() {
    let text = "# a ledger\n";
    let mut said = Vec::new();
    // Who pays, whom, how much of 2^64 - 1 - `room` they have, and how much they pay.
    for (payer, maker, room, n) in
        [("m", "z", 5, 1000), ("m", "a", 5, 1000), ("m", "a", 949, 1000), ("m", "a", 950, 1000), ("m", "a", 0, 1_000_000_000)]
    {
        let line = format!("pay {payer} {maker} {n}");
        let mut whole = ledger();
        whole.hold(payer, Purse { free: 0, earned: u64::MAX - room }, Purse::default());
        let mut holder = Holder::of(&whole, text).unwrap();
        whole.add(text.len() as u64, &line).unwrap();
        whole.settle();
        let after = Holder::of(&whole, &format!("{text}{line}\n")).unwrap();
        let mine = holder.step(&Step::Line(line.clone())).map(|_| ()).map_err(|refusal| refusal.code);
        println!("{line} with {room} less than 2^64 - 1: the ledger takes it, the check says {mine:?}");
        assert!(mine.is_err() || holder.checkpoint() == after.checkpoint());
        said.push(mine);
    }
    assert!(said.iter().all(Result::is_ok), "{said:?}");
}

/// Claim 2: a season ends, which the ledger takes, and the check takes the line too. Then `pending` names an order whose
/// earned part goes back to somebody who still has free tokens: for a moment they would have more than 2^64 - 1, and the
/// step is refused. `pending` names it again and again, though the steps in another order lead to the right state.
#[test]
fn a_season_near_the_most_that_can_be_counted_ends_in_the_order_that_pending_gives() {
    let mut stuck = Vec::new();
    for nth in 0..8 {
        let first = format!("# season {nth}");
        let mut text = format!("{first}\n");
        let mut whole = ledger();
        whole.hold("m", Purse { free: 1000, earned: u64::MAX - 1000 }, Purse::default());
        let mut holder = Holder::of(&whole, &text).unwrap();
        for line in ["offer c m 1500", "grant m 1400", "season"] {
            whole.add(text.len() as u64, line).unwrap();
            whole.settle();
            holder.step(&Step::Line(line.into())).unwrap();
            text += &format!("{line}\n");
        }
        let after = Holder::of(&whole, &text).unwrap();
        while let Some(step) = holder.pending() {
            if let Err(refusal) = holder.step(&step) {
                assert_eq!(holder.pending(), Some(step.clone()));
                stuck.push((nth, step, refusal.code));
                // Whoever has free tokens first, and then the order.
                holder.step(&Step::Expire(Key::Person("m".into()))).unwrap();
            }
        }
        assert!(holder.checkpoint() == after.checkpoint(), "{first}");
    }
    assert!(stuck.is_empty(), "{stuck:?}");
}

/// Names whose paths share their first 12 bits in two groups, beside names that share nothing.
struct Names {
    people: Vec<String>,
    ids: Vec<String>,
    funds: Vec<String>,
}

/// What a ledger can start with: the paths of all its names depend on it.
const FIRSTS: [&str; 8] = ["# deep", "", "   ", "\r", "day", "deposit q0 500", "\u{3000}# 가", "judge q1 # x"];

fn names(first: usize) -> &'static Names {
    static NAMES: [std::sync::OnceLock<Names>; 8] = [const { std::sync::OnceLock::new() }; 8];
    NAMES[first].get_or_init(|| {
        let salt: Hash = Sha256::digest(FIRSTS[first]).into();
        let top = |key: Key| head(&key.path(&salt)) >> 52;
        let mut groups: BTreeMap<u64, Vec<String>> = BTreeMap::new();
        for n in 0..1 << 16 {
            let name = format!("p{n}");
            groups.entry(top(Key::Person(name.as_str().into()))).or_default().push(name);
        }
        let mut largest: Vec<(u64, Vec<String>)> = groups.into_iter().collect();
        largest.sort_by_key(|(_, names)| std::cmp::Reverse(names.len()));
        let (a, b) = (largest[0].0, largest[1].0);
        let mut people: Vec<String> = largest[0].1[..5].to_vec();
        people.extend(largest[1].1[..3].iter().cloned());
        people.extend(["q0".into(), "q1".into()]);
        let near = |kind: fn(Name) -> Key, prefix: &str, count: usize| {
            let numbers = (0..).map(|n| format!("{prefix}{n}"));
            numbers.filter(|name| [a, b].contains(&top(kind(name.as_str().into())))).take(count).collect::<Vec<_>>()
        };
        let mut ids = near(Key::Order, "c", 24);
        ids.extend((0..24).map(|n| format!("d{n}")));
        let mut funds = near(Key::Fund, "f", 2);
        funds.extend(["g0".into(), "g1".into()]);
        Names { people, ids, funds }
    })
}

fn pick<'a>(dice: &mut Dice, from: &'a [String]) -> &'a str {
    &from[dice.roll(from.len() as u64) as usize]
}

/// As the line of `localtests`, with these names.
fn line(dice: &mut Dice, ledger: &Ledger, names: &Names) -> String {
    let known = ledger.claims();
    let ids: Vec<&String> = known.keys().collect();
    let who = |dice: &mut Dice| pick(dice, &names.people).to_string();
    let (a, b) = (who(dice), who(dice));
    let (id, about) = match dice.roll(8) {
        0 => (pick(dice, &names.ids).to_string(), None),
        _ if ids.is_empty() => (names.ids[0].clone(), None),
        _ => {
            let id = ids[dice.roll(ids.len() as u64) as usize];
            (id.clone(), known.get(id))
        }
    };
    let new = pick(dice, &names.ids).to_string();
    let n = match dice.roll(12) {
        0 => [0, 1, 2, 3, 19, 20, 21, 1_000_000_000, 1_000_000_001][dice.roll(9) as usize],
        1 => 1 + dice.roll(1_000_000_000),
        _ => 1 + dice.roll(60),
    };
    let party = |dice: &mut Dice, right: Option<&str>| match right {
        Some(right) if !right.is_empty() && dice.roll(5) > 0 => right.to_string(),
        _ => who(dice),
    };
    let payer = party(dice, about.map(|c| &*c.payer));
    let maker = party(dice, about.map(|c| &*c.by));
    let hash = |dice: &mut Dice| match dice.roll(3) {
        0 => format!("check-{}", sha(TEXT_RULES.as_bytes())),
        _ => format!("sha256-{}", sha(format!("{}", dice.roll(3)).as_bytes())),
    };
    let judge = names.people[2 + dice.roll(3) as usize].clone();
    // A season or days while a reserved order holds free tokens, which is rare otherwise.
    let reserved = known.iter().any(|(id, c)| c.phase == Phase::Offered && c.reward.free > 0 && ledger.fund_of(id).is_some());
    if reserved && dice.roll(3) == 0 {
        return if dice.roll(2) == 0 { "season".into() } else { "day".into() };
    }
    if let Some(claim) = about.filter(|_| dice.roll(2) == 0) {
        match (claim.phase, dice.roll(4)) {
            (Phase::Offered, 0..=2) if claim.proof.is_empty() => return format!("claim {id} {maker}"),
            (Phase::Open, 0) => return format!("dispute {id} {payer}"),
            (Phase::Open, 1) => return format!("dispute {id} {b}"),
            (Phase::Disputed, 0) => return format!("clear {id} {judge}"),
            (Phase::Disputed, 1 | 2) => return format!("refute {id} {judge}"),
            (Phase::Open | Phase::Disputed, _) if dice.roll(3) == 0 => {
                let days = [WINDOW - 1, WINDOW, JUDGE_WINDOW - 1, JUDGE_WINDOW][dice.roll(4) as usize];
                return vec!["day"; days as usize].join("\n");
            }
            _ => {}
        }
    }
    match dice.roll(46) {
        40..=43 => return join(dice, ledger, &known, names),
        44..=45 => {
            let is_ready = |name: &&String| {
                ledger
                    .fund(name)
                    .is_some_and(|fund| fund.state(ledger.day) == "open" && ledger.raised(name).1 >= fund.target)
            };
            let ready = names.funds.iter().find(is_ready).filter(|_| dice.roll(4) > 0);
            let fund = ready.cloned().unwrap_or_else(|| pick(dice, &names.funds).to_string());
            let by = ledger.fund(&fund).map_or(Name::default(), |fund| fund.by);
            return format!("reserve {fund} {} r{}", party(dice, Some(&*by)), dice.roll(40));
        }
        _ => {}
    }
    match dice.roll(40) {
        0..=1 => format!("grant {a} {}", n * 9),
        2..=4 => format!("deposit {a} {}", n * 40),
        5 => format!("pay {a} {b} {n}"),
        6 => format!("pay {a} {b} {n} {id}"),
        7 => format!("withdraw {a} {n}"),
        8 => format!("deposit {a} {n} {new}"),
        9..=11 => format!("offer {new} {a} {n}"),
        12 => format!("offer {new} {a} {n} {b}"),
        // Half of them with free tokens beside earned ones, so that the free part of an order in a fund can end.
        13..=15 if dice.roll(2) == 0 => format!("grant {a} {}\noffer {new} {a} {} {}", 1 + n / 2, n + 20, hash(dice)),
        13..=15 => format!("offer {new} {a} {n} {}", hash(dice)),
        16 => format!("offer {new} {a} {n} {b} {}", hash(dice)),
        17 => format!("cancel {id} {payer}"),
        18 => format!("cancel {id} {maker}"),
        19..=21 => format!("claim {id} {maker}"),
        22 => format!("claim {id} {maker} {}", hex(b"done")),
        23..=25 => format!("prove {id} {maker} {}", hex(format!("{}", dice.roll(3)).as_bytes())),
        26..=27 => {
            let fits = |paid: &Claim, next: &Claim| {
                (paid.phase, next.phase) == (Phase::Paid, Phase::Offered)
                    && paid.proof == next.proof
                    && (next.by.is_empty() || next.by == paid.by)
            };
            let mut pairs = known.iter().flat_map(|paid| known.iter().map(move |next| (paid, next)));
            match pairs.find(|(paid, next)| !paid.1.proof.is_empty() && fits(paid.1, next.1)) {
                Some((paid, next)) if dice.roll(9) > 0 => format!("reuse {} {} {}", next.0, paid.1.by, paid.0),
                _ => format!("reuse {id} {maker} {new}"),
            }
        }
        28 => format!("judge {a}"),
        29 => format!("check {}", hex(TEXT_RULES.as_bytes())),
        30..=31 => format!("dispute {id} {}", if dice.roll(2) == 0 { payer } else { b }),
        32 => format!("clear {id} {a}"),
        33 => format!("refute {id} {a}"),
        34 => format!("accept {id} {payer}"),
        35 if dice.roll(2) == 0 => "season".into(),
        36 => format!("withdraw {a} {n} {new}"),
        37 => ["", "# a remark", "  day # with a remark", "day day"][dice.roll(4) as usize].into(),
        38 => "day".into(),
        _ => format!("judge {judge}"),
    }
}

fn join(dice: &mut Dice, ledger: &Ledger, known: &BTreeMap<String, Claim>, names: &Names) -> String {
    let fits = |claim: &Claim| claim.phase == Phase::Offered && !claim.proof.is_empty() && claim.reward.earned > 0;
    let offers: Vec<_> = known.iter().filter(|(_, claim)| fits(claim)).collect();
    if offers.is_empty() {
        return format!("offer {} {} 30 sha256-{}", pick(dice, &names.ids), pick(dice, &names.people), sha(b"1"));
    }
    let (id, claim) = offers[dice.roll(offers.len() as u64) as usize];
    let funds = names.funds.iter().filter_map(|name| Some((ledger.fund(name)?, name)));
    let same = funds
        .filter(|(fund, _)| fund.state(ledger.day) == "open" && (&fund.proof, &fund.by) == (&claim.proof, &claim.by));
    let (mut terms, fund) = match same.last().filter(|_| dice.roll(6) > 0) {
        Some((fund, name)) => ([fund.target, fund.closes, fund.due], name.clone()),
        None => {
            let closes = ledger.day + 1 + dice.roll(4);
            ([dice.roll(60), closes, closes + 1 + dice.roll(4)], pick(dice, &names.funds).to_string())
        }
    };
    if dice.roll(12) == 0 {
        terms[dice.roll(3) as usize] = [0, 1, ledger.day, 1_000_000_000, 1_000_000_001][dice.roll(5) as usize];
    }
    let earned = claim.reward.earned + u64::from(dice.roll(12) == 0);
    format!("join {id} {} {fund} {} {} {} {earned}", claim.payer, terms[0], terms[1], terms[2])
}

/// A ledger read as a whole beside a holder, every step with its witness and the checkpoints before and after.
struct Duo {
    whole: Ledger,
    text: String,
    holder: Holder,
    shown: Vec<(Checkpoint, Step, Vec<u8>, Checkpoint)>,
    counts: [u64; COUNTS],
}

const COUNTS: usize = SEEN + 3 * KINDS.len();
const SEEN: usize = 18;
const NAMES: [&str; SEEN] = [
    "lines taken",
    "lines refused",
    "settled",
    "expired",
    "assigned",
    "steps that take a leaf out",
    "leaves taken out beside a leaf, which moves up",
    "leaves taken out beside a branch",
    "leaves taken out at depth 12 or more",
    "steps that take two leaves out",
    "changed witnesses refused",
    "changed witnesses that lead to the right state",
    "rounds with somebody who pays, makes, judges and waits in a fund",
    "reserved orders whose free part ended with a season",
    "witnesses of more than 8 KiB",
    "proofs checked by a program",
    "steps that touch five keys",
    "steps that touch six keys",
];

/// A witness taken apart: branches, and everything else as it is written.
#[derive(Clone)]
enum Shape {
    Raw(Vec<u8>),
    Branch(Box<[Shape; 2]>),
}

const KINDS: [&str; 12] = [
    "other sums",
    "a closed leaf with another path",
    "a closed leaf with other content",
    "shown as a cut branch",
    "an open leaf closed",
    "shown as nothing",
    "branches change sides",
    "a part moved up",
    "a leaf moved down",
    "a cut branch shown as a closed leaf",
    "a part twice",
    "a part of another witness",
];

fn raw(bytes: &[u8], salt: &Hash) -> Tree {
    Tree::read(&mut Reader(bytes), salt, 0).unwrap()
}

impl Shape {
    fn parse(from: &mut Reader, salt: &Hash) -> Self {
        let there = from.0;
        if there[0] == 2 {
            from.byte().unwrap();
            let left = Self::parse(from, salt);
            return Self::Branch(Box::new([left, Self::parse(from, salt)]));
        }
        Tree::read(from, salt, 0).unwrap();
        Self::Raw(there[..there.len() - from.0.len()].to_vec())
    }

    fn write(&self, out: &mut Vec<u8>) {
        match self {
            Self::Raw(bytes) => out.extend(bytes),
            Self::Branch(both) => {
                out.push(2);
                both.iter().for_each(|one| one.write(out));
            }
        }
    }

    fn size(&self) -> u64 {
        if let Self::Branch(both) = self { 1 + both[0].size() + both[1].size() } else { 1 }
    }

    /// The part with this number, from above and from the left.
    fn part(&mut self, nth: u64) -> &mut Self {
        if nth == 0 {
            return self;
        }
        let Self::Branch(both) = self else { unreachable!() };
        let [left, right] = &mut **both;
        let there = left.size();
        if nth <= there { left.part(nth - 1) } else { right.part(nth - 1 - there) }
    }

    /// One change of this kind, or None where there is nothing of it.
    fn change(&mut self, kind: usize, dice: &mut Dice, salt: &Hash, paths: &[Hash], other: &Self) -> Option<()> {
        let any = |dice: &mut Dice| {
            let mut path = if paths.is_empty() { *salt } else { paths[dice.roll(paths.len() as u64) as usize] };
            if dice.roll(3) > 0 {
                let bit = if dice.roll(2) == 0 { dice.roll(16) } else { dice.roll(256) } as usize;
                path[bit / 8] ^= 128 >> (bit % 8);
            }
            path
        };
        let tag = if let Self::Raw(bytes) = self { bytes[0] } else { 2 };
        let fixed = match tag {
            3 => 33,
            4 => 65,
            _ => 0,
        };
        let shown = |shape: &Self| {
            let mut bytes = Vec::new();
            shape.write(&mut bytes);
            raw(&bytes, salt)
        };
        *self = match (kind, tag) {
            (0, 3 | 4) => {
                let Self::Raw(bytes) = &*self else { unreachable!() };
                let mut sums = raw(bytes, salt).root().sums;
                match dice.roll(6) {
                    0 => sums.held.free ^= 1 << dice.roll(20),
                    1 => std::mem::swap(&mut sums.held, &mut sums.escrow),
                    2 => sums.judges ^= 1,
                    3 => sums.ends = if sums.ends.is_none() { Some(1 + dice.roll(9)) } else { None },
                    4 => sums = Sums::default(),
                    _ => sums.held.earned = sums.held.earned.wrapping_add(1),
                }
                let mut end = Vec::new();
                Root { hash: Hash::default(), sums }.write(&mut end);
                Self::Raw([&bytes[..fixed], &end[32..]].concat())
            }
            (1 | 2, 4) => {
                let Self::Raw(bytes) = &*self else { unreachable!() };
                let mut bytes = bytes.clone();
                if kind == 1 {
                    bytes[1..33].copy_from_slice(&any(dice));
                } else {
                    bytes[33 + dice.roll(32) as usize] ^= 1 << dice.roll(8);
                }
                Self::Raw(bytes)
            }
            (3, 1 | 2 | 4) => {
                let mut cut = vec![3];
                shown(self).root().write(&mut cut);
                Self::Raw(cut)
            }
            (4, 1) => {
                let mut closed = Vec::new();
                shown(self).show(&[([0xab; 32], true)], 0, &mut closed);
                Self::Raw(closed)
            }
            (5, 1..) => Self::Raw(vec![0]),
            (6, 2) | (7, 2) | (10, 2) => {
                let Self::Branch(both) = &*self else { unreachable!() };
                let [left, right] = &**both;
                let (one, two) = if dice.roll(2) == 0 { (left, right) } else { (right, left) };
                match kind {
                    6 => Self::Branch(Box::new([right.clone(), left.clone()])),
                    7 => one.clone(),
                    _ => {
                        _ = two;
                        Self::Branch(Box::new([one.clone(), one.clone()]))
                    }
                }
            }
            (8, 1 | 4) => {
                let both = [self.clone(), Self::Raw(vec![0])];
                let [leaf, nothing] = both;
                Self::Branch(Box::new(if dice.roll(2) == 0 { [leaf, nothing] } else { [nothing, leaf] }))
            }
            (9, 3) => {
                let Self::Raw(bytes) = &*self else { unreachable!() };
                Self::Raw([&[4][..], &any(dice), &bytes[1..]].concat())
            }
            (11, _) => {
                let mut other = other.clone();
                let nth = dice.roll(other.size());
                other.part(nth).clone()
            }
            _ => return None,
        };
        Some(())
    }
}

impl Duo {
    fn new() -> Self {
        Self { whole: ledger(), text: String::new(), holder: Holder::default(), shown: Vec::new(), counts: [0; COUNTS] }
    }

    fn leaves(&self) -> BTreeMap<Key, Hash> {
        let (mut leaves, first) = (BTreeMap::new(), self.holder.checkpoint().first);
        self.holder.tree.each(&mut |key, _| _ = leaves.insert(key.clone(), key.path(&first)));
        leaves
    }

    fn step(&mut self, step: Step) -> Result<(), crate::local::Refusal> {
        let before = self.holder.checkpoint().clone();
        let leaves = self.leaves();
        if let Step::Expire(Key::Order(id)) = &step
            && let Ok(Some(Value::Order(order))) = self.holder.tree.get(&before.first, &Key::Order(id.clone()))
            && order.claim.phase == Phase::Offered
            && !order.fund.is_empty()
        {
            self.counts[13] += 1;
        }
        let touched = self.holder.show(&step)?.1.touched().len();
        assert!(touched <= WAYS, "{step:?} touches {touched} keys");
        let witness = self.holder.step(&step)?;
        self.counts[16] += u64::from(touched == 5);
        self.counts[17] += u64::from(touched == 6);
        let after = self.leaves();
        let gone: Vec<&Hash> = leaves.iter().filter(|(key, _)| !after.contains_key(*key)).map(|(_, path)| path).collect();
        self.counts[5] += u64::from(!gone.is_empty());
        self.counts[9] += u64::from(gone.len() > 1);
        for path in &gone {
            let shared: Vec<usize> = leaves.values().filter(|other| other != path).map(|other| common(path, other)).collect();
            let depth = shared.iter().max().map_or(0, |most| most + 1);
            let beside = shared.iter().filter(|bits| **bits + 1 == depth).count();
            self.counts[6] += u64::from(beside == 1);
            self.counts[7] += u64::from(beside > 1);
            self.counts[8] += u64::from(depth >= 12);
        }
        self.counts[14] += u64::from(witness.len() > 8192);
        self.counts[15] += u64::from(witness.first().is_some_and(|length| *length > 0));
        let next = self.holder.checkpoint().clone();
        assert!(Checkpoint::read(&next.bytes()).unwrap() == next);
        self.shown.push((before, step, witness, next));
        Ok(())
    }

    fn add(&mut self, line: &str) -> bool {
        let mine = self.step(Step::Line(line.into()));
        let real = self.whole.add(self.text.len() as u64, line);
        assert_eq!(mine.is_ok(), real.is_ok(), "{}{line}\n{mine:?} {real:?}", self.text);
        if let Err(refusal) = mine {
            assert_eq!(refusal.code, Code::Rule, "{line}: {refusal:?}");
            self.counts[1] += 1;
            return false;
        }
        self.counts[0] += 1;
        self.whole.settle();
        self.text += &format!("{line}\n");
        while let Some(step) = self.holder.pending() {
            let kind = match step {
                Step::Settle(_) => 2,
                Step::Expire(_) => 3,
                _ => 4,
            };
            self.counts[kind] += 1;
            self.step(step).unwrap_or_else(|why| panic!("{}: {why:?}", self.text));
        }
        assert!(self.holder.checkpoint().is_finished(), "{line}");
        let whole = Holder::of(&self.whole, &self.text).unwrap();
        assert!(self.holder.checkpoint() == whole.checkpoint(), "{}", self.text);
        true
    }

    /// Whatever the witness, the step leads to the one right state or to none.
    fn attack(&mut self, dice: &mut Dice) {
        let shown = std::mem::take(&mut self.shown);
        // 0 if it was taken, 1 if it was of another state, 2 if that was not enough to tell.
        let tried = |counts: &mut [u64; COUNTS], at: &Checkpoint, step: &Step, witness: &[u8], right: &Checkpoint| -> usize {
            match at.check(step, witness) {
                Ok(next) => {
                    assert!(next == *right, "{step:?}");
                    counts[11] += 1;
                    0
                }
                Err(refusal) => {
                    assert_ne!(refusal.code, Code::Unbalanced, "{step:?}");
                    assert_ne!(refusal.code, Code::Rule, "{step:?}: {refusal:?}");
                    counts[10] += 1;
                    if refusal.code == Code::OtherState { 1 } else { 2 }
                }
            }
        };
        for (at, step, witness, right) in &shown {
            let at = Checkpoint::read(&at.bytes()).unwrap();
            tried(&mut self.counts, &at, step, witness, right);
            let mut changed = witness.clone();
            changed[dice.roll(witness.len() as u64) as usize] ^= 1 << dice.roll(8);
            tried(&mut self.counts, &at, step, &changed, right);
            let other = &shown[dice.roll(shown.len() as u64) as usize].2;
            tried(&mut self.counts, &at, step, other, right);
            let mut from = Reader(witness);
            let length = from.number().unwrap() as usize;
            let program = from.bytes(length).unwrap();
            let start = [&witness[..witness.len() - from.0.len() - length], program].concat();
            let shape = Shape::parse(&mut Reader(from.0), &at.first);
            let tree = Tree::read(&mut from, &at.first, 0).unwrap();
            let mut paths = Vec::new();
            tree.each(&mut |key, _| paths.push(key.path(&at.first)));
            paths.sort_unstable();
            for stays in [false, true] {
                for hidden in 0..paths.len() {
                    let rest = [&paths[..hidden], &paths[hidden + 1..]].concat();
                    let rest: Vec<Touched> = rest.into_iter().map(|path| (path, stays)).collect();
                    let mut lean = start.clone();
                    tree.show(&rest, 0, &mut lean);
                    tried(&mut self.counts, &at, step, &lean, right);
                }
            }
            let mut from = Reader(other);
            let length = from.number().unwrap() as usize;
            from.bytes(length).unwrap();
            let other = Shape::parse(&mut from, &at.first);
            for kind in 0..KINDS.len() {
                if kind > 4 && dice.roll(3) > 0 {
                    continue;
                }
                // The part is picked until there is one that can be changed so, but not for long.
                for _ in 0..4 {
                    let mut changed = shape.clone();
                    let nth = dice.roll(changed.size());
                    if changed.part(nth).change(kind, dice, &at.first, &paths, &other).is_some() {
                        let mut bytes = start.clone();
                        changed.write(&mut bytes);
                        if bytes != *witness {
                            let said = tried(&mut self.counts, &at, step, &bytes, right);
                            self.counts[SEEN + 3 * kind + said] += 1;
                        }
                        break;
                    }
                }
            }
        }
    }
}

fn random_round(round: u64, _: &mut Dice) -> [u64; COUNTS] {
    let mut dice = Dice::for_round(env("BREAK_OFFSET", 0) + round);
    let first = (round % FIRSTS.len() as u64) as usize;
    let names = names(first);
    let mut duo = Duo::new();
    assert!(duo.add(FIRSTS[first]), "{:?}", FIRSTS[first]);
    for judge in names.people[2..5].iter().take(dice.roll(4) as usize) {
        assert!(duo.add(&format!("judge {judge}")));
    }
    for _ in 0..120 {
        for line in line(&mut dice, &duo.whole, names).split('\n') {
            duo.add(line);
        }
        if duo.shown.len() > 40 {
            duo.attack(&mut dice);
        }
    }
    duo.attack(&mut dice);
    let mut roles: BTreeMap<String, BTreeSet<u8>> = BTreeMap::new();
    duo.holder.tree.each(&mut |key, value| match (key, value) {
        (Key::Order(_), Value::Order(order)) => {
            roles.entry(order.claim.payer.to_string()).or_default().insert(0);
            roles.entry(order.claim.by.to_string()).or_default().insert(1);
        }
        (Key::Person(who), Value::Person(person)) if person.judges => {
            roles.entry(who.to_string()).or_default().insert(2);
        }
        (Key::Backer(_, payer), _) => _ = roles.entry(payer.to_string()).or_default().insert(3),
        _ => {}
    });
    duo.counts[12] = u64::from(roles.values().any(|roles| roles.len() == 4));
    duo.counts
}

fn owned(lines: &[&str]) -> Vec<String> {
    lines.iter().map(|line| line.to_string()).collect()
}

/// Rare states, each line taken or refused by both, with the same state after it.
#[test]
fn rare_sequences_are_checked_as_they_are_replayed() {
    let h = format!("sha256-{}", sha(b"1"));
    let long = |c: &str, n: usize| c.repeat(n);
    let (id, who, other) = (long("i", 500), long("w", 100), long("o", 100));
    let check = format!("check-{}", sha(TEXT_RULES.as_bytes()));
    let sequences: Vec<Vec<String>> = vec![
        // A reserved order holds free and earned tokens when the season ends, and is proved after.
        owned(&["grant u1 10", "deposit u1 100", &format!("offer o1 u1 50 {h}"), "join o1 u1 f 1 5 9 40", "reserve f u2 r",
            "season", "prove o1 u2 31", "season"]),
        // The same, and nobody proves it before it is due.
        owned(&["grant u1 10", "deposit u1 100", &format!("offer o1 u1 50 {h}"), "join o1 u1 f 1 5 9 40", "reserve f u2 r",
            "season", "day", "day", "day", "day", "day", "day", "day", "day", "day", "prove o1 u2 31"]),
        // Free tokens only: the order can't join, and a season ends it.
        owned(&["grant u1 100", &format!("offer o1 u1 50 {h}"), "join o1 u1 f 1 5 9 0", "season", "day"]),
        // Who disputes with all they have leaves nothing when a judge clears it.
        owned(&["deposit u0 10", "deposit u1 900", "judge u3", "offer c0 u0 10", "claim c0 u1", "dispute c0 u0", "clear c0 u3",
            "cancel c0 u0", "dispute c0 u0"]),
        // The same with a refute by the only judge, and then a second judge.
        owned(&["deposit u0 10", "deposit u1 900", "judge u3", "offer c0 u0 10", "claim c0 u1", "dispute c0 u0", "refute c0 u3",
            "judge u4", "offer c1 u0 9"]),
        // A payer, maker, judge and backer at once, against two judges.
        owned(&["judge u2", "judge u3", "judge u4", "deposit u2 900", "deposit u1 900", "grant u2 33",
            &format!("offer a u2 50 {h}"), "join a u2 g 1 3 6 50", &format!("offer b u1 60 {h}"),
            "join b u1 f 1 4 8 60", "reserve f u2 r", "offer c u2 40", "claim c u1", "dispute c u2", "refute c u3",
            "clear c u4", "refute c u2", "dispute c u4", "refute c u3", "refute c u2", "day", "day", "day", "prove b u2 31",
            "reserve g u1 s", "day", "day", "day", "day", "day", "day", "day", "day", "day", "day", "day", "day", "day", "day",
            "day"]),
        // A name for a person, an order, a fund and a request, the longest names, and letters of 가-힣.
        vec!["deposit x 900".into(), "deposit 가나다 900".into(), format!("offer x 가나다 30 {h}"), "join x 가나다 x 1 3 5 30".into(),
            "pay x 가나다 20 x".into(), "reserve x x x".into(), "prove x x 31".into(), format!("deposit {who} 1000000000"),
            format!("offer {id} {who} 1000000000 {other} {check}"), format!("check {}", hex(TEXT_RULES.as_bytes())),
            format!("offer {id} {who} 1000000000 {other} {check}"), format!("join {id} {who} {id} 1 3 5 1000000000"),
            format!("reserve {id} {other} {id}"), format!("prove {id} {other} 31"), format!("withdraw {other} 950000000 {}", long("n", 500)),
            format!("withdraw {other} 950000000 {}", long("n", 500))],
        // Amounts at the edges, and a pay that empties the payer.
        owned(&["deposit u0 1000000000", "deposit u0 1000000000", "pay u0 u1 2000000000", "pay u0 u1 1000000000", "pay u0 u1 1000000000",
            "pay u1 u0 21", "pay u1 u0 20", "withdraw u0 19", "withdraw u0 1", "offer z u1 1", "offer z u1 19", "offer z u1 21",
            "cancel z u1", "offer z u1 21"]),
        // What is written oddly: remarks, other spaces, a line end, a statement in capitals.
        owned(&["deposit u0 900 # a remark", "deposit\u{3000}u1\t900", "day\r", "#", "   ", "Day", "deposit u0 0900", "deposit u0 +9",
            "pay u0 u1 21#x", "offer c0 u0 21 SHA256-AB"]),
    ];
    let mut taken = 0;
    for lines in &sequences {
        let mut duo = Duo::new();
        for line in lines {
            taken += u64::from(duo.add(line));
        }
        duo.attack(&mut Dice(7));
    }
    println!("{taken} lines taken of {}", sequences.iter().map(Vec::len).sum::<usize>());
}

#[test]
fn random_ledgers_with_long_shared_paths_are_checked_as_they_are_replayed() {
    let counts = rounds(env("BREAK_ROUNDS", 60), random_round);
    for (name, count) in NAMES.iter().zip(counts) {
        println!("{name}: {count}");
    }
    say_kinds(&counts[SEEN..]);
    assert!(counts[7] > 0 && counts[6] > 0 && counts[8] > 0, "{counts:?}");
}

fn say_kinds(counts: &[u64]) {
    for (kind, said) in KINDS.iter().zip(counts.chunks(3)) {
        println!("changed, {kind}: {} right, {} of another state, {} refused later", said[0], said[1], said[2]);
    }
}

/// Keys whose paths come in groups, to be put in, changed and taken out many at once.
struct Universe {
    salt: Hash,
    keys: Vec<(Hash, Key)>,
}

fn universe() -> &'static Universe {
    static UNIVERSE: std::sync::OnceLock<Universe> = std::sync::OnceLock::new();
    UNIVERSE.get_or_init(|| {
        let salt: Hash = Sha256::digest("# sets").into();
        let mut groups: BTreeMap<u64, Vec<(Hash, Key)>> = BTreeMap::new();
        for n in 0..1 << 17 {
            let name = Name::from(format!("s{n}"));
            let key = if n % 3 == 0 { Key::Check(name) } else { Key::Person(name) };
            let path = key.path(&salt);
            groups.entry(head(&path) >> 51).or_default().push((path, key));
        }
        let mut largest: Vec<_> = groups.into_values().collect();
        largest.sort_by_key(|keys| std::cmp::Reverse(keys.len()));
        let keys = [&largest[0][..9], &largest[1][..7], &largest[2][..2]].concat();
        let far = largest[3..].iter().rev().take(8).map(|keys| keys[0].clone());
        Universe { salt, keys: keys.into_iter().chain(far).collect() }
    })
}

type Edit = (Key, Option<Value>);

/// As `commit` does it.
fn apply(tree: &mut Tree, salt: &Hash, edits: &[Edit]) -> Result<(), Fault> {
    let mut changes = Vec::new();
    for (key, value) in edits {
        if tree.get(salt, key)? != value.as_ref() {
            changes.push((key.clone(), value.clone()));
        }
    }
    tree.apply(salt, changes)
}

const SETS: usize = 12;
const SET_NAMES: [&str; SETS] = [
    "sets of edits",
    "with two leaves out or more",
    "with four leaves out or more",
    "with leaves out and leaves in",
    "that leave nothing",
    "with keys that are not there and do not come",
    "leaves out beside a closed leaf of others",
    "at level 100 or deeper",
    "witnesses with a closed leaf",
    "trees of one leaf before",
    "changed witnesses refused",
    "changed witnesses that lead to the right tree",
];

fn set_round(round: u64, _: &mut Dice) -> [u64; SETS + 3 * KINDS.len()] {
    let mut dice = Dice::for_round(env("BREAK_OFFSET", 0) + round);
    let Universe { salt, keys } = universe();
    let mut counts = [0; SETS + 3 * KINDS.len()];
    let value = |dice: &mut Dice, key: &Key| match key {
        Key::Person(_) => Value::Person(Person {
            purse: Purse { free: dice.roll(3), earned: 1 + dice.roll(1 << 20) },
            undecided: dice.roll(2),
            judges: dice.roll(4) == 0,
            key: (dice.roll(5) == 0).then_some([9; 32]),
        }),
        _ => Value::Check,
    };
    let share = 1 + dice.roll(8);
    // Now and then a few leaves alone, which can all go at once.
    let is_small = dice.roll(6) == 0;
    let mut there: BTreeMap<Key, Value> = BTreeMap::new();
    for (nth, (_, key)) in keys.iter().enumerate() {
        if dice.roll(8) < share && (!is_small || nth < 5) {
            let value = value(&mut dice, key);
            there.insert(key.clone(), value);
        }
    }
    // What others have put beside the ways, some of it as deep as it can be.
    let mut others: BTreeMap<Hash, Sums> = BTreeMap::new();
    for _ in 0..if is_small { dice.roll(2) } else { dice.roll(8) } {
        let mut path = keys[dice.roll(keys.len() as u64) as usize].0;
        let bit = if dice.roll(2) == 0 { dice.roll(24) } else { dice.roll(256) } as usize;
        path[bit / 8] ^= 128 >> (bit % 8);
        let held = Purse { free: dice.roll(2), earned: dice.roll(9) };
        let sums = Sums { held, judges: dice.roll(2), ends: Some(1 + dice.roll(9)), ..Sums::default() };
        others.insert(path, sums);
    }
    let build = |dice: &mut Dice, there: &BTreeMap<Key, Value>| {
        let mut tree = Tree::default();
        let mut order: Vec<(u64, Result<&Key, &Hash>)> = there.keys().map(|key| (dice.roll(1 << 30), Ok(key))).collect();
        order.extend(others.keys().map(|path| (dice.roll(1 << 30), Err(path))));
        order.sort_unstable();
        for (_, one) in order {
            match one {
                Ok(key) => tree.set(salt, key.clone(), Some(there[key].clone())).unwrap(),
                Err(path) => tree.put_beside(*path, others[path]),
            }
        }
        tree
    };
    let mut tree = build(&mut dice, &there);
    let mut last: Option<Shape> = None;
    for _ in 0..6 {
        let mut picked: BTreeMap<Key, Hash> = BTreeMap::new();
        let near = dice.roll(3);
        for _ in 0..1 + dice.roll(8) {
            let nth = match near {
                _ if is_small => dice.roll(5),
                0 => dice.roll(9),
                1 => 9 + dice.roll(7),
                _ => dice.roll(keys.len() as u64),
            };
            let (path, key) = &keys[nth as usize];
            if picked.len() < WAYS {
                picked.insert(key.clone(), *path);
            }
        }
        let leaving = dice.roll(4);
        let edits: Vec<Edit> = picked
            .keys()
            .map(|key| {
                let after = match (there.get(key), dice.roll(4)) {
                    (Some(_), roll) if roll < leaving => None,
                    (Some(value), 3) => Some(value.clone()),
                    (None, roll) if roll < 2 => None,
                    _ => Some(value(&mut dice, key)),
                };
                (key.clone(), after)
            })
            .collect();
        let mut after = there.clone();
        for (key, value) in &edits {
            match value {
                Some(value) => _ = after.insert(key.clone(), value.clone()),
                None => _ = after.remove(key),
            }
        }
        let mut touched: Vec<Touched> = edits.iter().map(|(key, value)| (picked[key], value.is_some())).collect();
        touched.sort_unstable();
        let mut witness = Vec::new();
        tree.show(&touched, 0, &mut witness);
        let mut from = Reader(&witness);
        let mut lean = Tree::read(&mut from, salt, 0).unwrap();
        assert!(from.0.is_empty() && lean.root() == tree.root());
        let story = || format!("{there:?}\n{others:?}\n{edits:?}");
        apply(&mut lean, salt, &edits).unwrap_or_else(|why| panic!("{why:?} {}", story()));
        let right = build(&mut dice, &after).root();
        assert!(lean.root() == right, "the witness leads elsewhere: {}", story());
        let out: Vec<Hash> =
            edits.iter().filter(|(key, value)| value.is_none() && there.contains_key(key)).map(|(key, _)| picked[key]).collect();
        let came = edits.iter().any(|(key, value)| value.is_some() && !there.contains_key(key));
        let absent = edits.iter().any(|(key, value)| value.is_none() && !there.contains_key(key));
        let nearest = |path: &Hash| {
            let rest = there.keys().filter_map(|key| keys.iter().find(|(_, one)| one == key)).map(|(path, _)| path);
            rest.filter(|other| *other != path).map(|other| common(path, other)).max().unwrap_or(0)
        };
        let beside = |path: &Hash| others.keys().map(|other| common(path, other)).max().unwrap_or(0);
        let shape = Shape::parse(&mut Reader(&witness), salt);
        let has_closed = |shape: &Shape| {
            fn any(shape: &Shape) -> bool {
                match shape {
                    Shape::Raw(bytes) => bytes[0] == 4,
                    Shape::Branch(both) => both.iter().any(any),
                }
            }
            any(shape)
        };
        let seen = [
            true,
            out.len() > 1,
            out.len() > 3,
            !out.is_empty() && came,
            after.is_empty() && others.is_empty() && !there.is_empty(),
            absent,
            out.iter().any(|path| beside(path) > nearest(path)),
            out.iter().any(|path| beside(path) >= 100),
            has_closed(&shape),
            there.len() + others.len() == 1,
        ];
        for (count, is_seen) in counts.iter_mut().zip(seen) {
            *count += u64::from(is_seen);
        }
        let paths: Vec<Hash> = touched.iter().map(|(path, _)| *path).collect();
        let other = last.replace(shape.clone()).unwrap_or(Shape::Raw(vec![0]));
        for kind in 0..KINDS.len() {
            let mut changed = shape.clone();
            let nth = dice.roll(changed.size());
            if changed.part(nth).change(kind, &mut dice, salt, &paths, &other).is_none() {
                continue;
            }
            let mut bytes = Vec::new();
            changed.write(&mut bytes);
            if bytes == witness {
                continue;
            }
            let mut from = Reader(&bytes);
            let said = match Tree::read(&mut from, salt, 0) {
                Ok(mut lying) if lying.root() == tree.root() => match apply(&mut lying, salt, &edits) {
                    Ok(()) => {
                        assert!(lying.root() == right, "{}: {}", KINDS[kind], story());
                        0
                    }
                    Err(_) => 2,
                },
                _ => 1,
            };
            counts[if said == 0 { 11 } else { 10 }] += 1;
            counts[SETS + 3 * kind + said] += 1;
        }
        apply(&mut tree, salt, &edits).unwrap();
        assert!(tree.root() == right);
        there = after;
    }
    counts
}

/// Below the rules: many leaves go, stay and come at once, among leaves of others at any level. What `show` leaves is
/// enough, and leads to the tree that is built anew, and nothing that was changed leads elsewhere.
#[test]
fn random_sets_of_leaves_that_go_stay_and_come_lead_to_the_tree_built_anew() {
    let counts = rounds(env("BREAK_ROUNDS", 60) * 20, set_round);
    for (name, count) in SET_NAMES.iter().zip(counts) {
        println!("{name}: {count}");
    }
    say_kinds(&counts[SETS..]);
    assert!(counts[..SETS].iter().all(|count| *count > 0), "{counts:?}");
}

thread_local!(static QUIET: std::cell::Cell<bool> = const { std::cell::Cell::new(false) });

const LIMITS: usize = 12;
const LIMIT_NAMES: [&str; LIMITS] = [
    "lines that both take",
    "lines that both refuse",
    "payments that the ledger takes and the check refuses as too large",
    "other lines that the ledger takes and the check refuses as too large",
    "lines that the ledger refuses and the check finds too large",
    "lines at which both stop",
    "lines at which the ledger stops and the check goes on",
    "lines that only the check takes",
    "checkpoints with a total over 2^63",
    "lines that the ledger takes and stops at when it is asked for its places, and the check refuses",
    "the same, and the check takes them",
    "seasons that the ledger ends and the holder does not, as too large",
];

/// One person has nearly all that can be counted, and small ledgers go on from there.
fn limit_round(round: u64, _: &mut Dice) -> [u64; LIMITS] {
    let mut dice = Dice::for_round(env("BREAK_OFFSET", 0) + round);
    let mut counts = [0; LIMITS];
    let rooms = [3, 100, 3000][dice.roll(3) as usize];
    let room = dice.roll(rooms);
    let most = u64::MAX - room;
    let half = u64::MAX / 2 - dice.roll(rooms);
    let (free, earned) = [(0, most), (most, 0), (half, half - 9), (1000, most - 1000), (most - 1000, 1000), (0, MOST)]
        [dice.roll(6) as usize];
    let gone = if dice.roll(3) == 0 { dice.roll(5000) } else { 0 };
    let purse = Purse { free: free.saturating_sub(gone), earned: earned.saturating_sub(gone) };
    let withdrawn = Purse { free: 0, earned: gone.min(earned) };
    let mut whole = ledger();
    whole.hold("m", purse, withdrawn);
    let mut text = "# near the end\n".to_string();
    let mut holder = Holder::of(&whole, &text).unwrap();
    let people = ["a", "m", "m", "z", "k"];
    for _ in 0..24 {
        let mut who = || people[dice.roll(5) as usize];
        let (a, b, c) = (who(), who(), who());
        let id = format!("c{}", dice.roll(5));
        let n = [1 + dice.roll(30), 21 + dice.roll(3000), 1_000_000_000][dice.roll(3) as usize];
        let line = match dice.roll(24) {
            0..=5 => format!("pay {a} {b} {n}"),
            6 => format!("deposit {a} {n}"),
            7 => format!("grant {a} {n}"),
            8..=9 => format!("withdraw {a} {n}"),
            10..=12 => format!("offer {id} {a} {n}"),
            13..=14 => format!("claim {id} {b}"),
            15 => format!("dispute {id} {c}"),
            16 => format!("accept {id} {a}"),
            17 => format!("cancel {id} {a}"),
            18 => format!("judge {c}"),
            19 => format!("clear {id} {c}"),
            20 => format!("refute {id} {c}"),
            21 => "season".into(),
            _ => "day".into(),
        };
        QUIET.set(true);
        let real = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            whole.add(text.len() as u64, &line).map(|()| whole.settle())
        }));
        QUIET.set(false);
        let mut mine = holder.step(&Step::Line(line.clone())).map(|_| ());
        while let (Ok(()), Some(step)) = (&mine, holder.pending()) {
            mine = holder.step(&step).map(|_| ());
        }
        let mine = mine.map_err(|refusal| refusal.code);
        let is_large = mine == Err(Code::TooLarge);
        match real {
            Ok(Ok(())) => {
                text += &format!("{line}\n");
                QUIET.set(true);
                let after = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| Holder::of(&whole, &text).unwrap()));
                QUIET.set(false);
                let Ok(after) = after else {
                    // The ledger took it, and nobody can say any more where its tokens are.
                    counts[if mine.is_err() { 9 } else { 10 }] += 1;
                    return counts;
                };
                if mine.is_ok() {
                    assert!(after.checkpoint() == holder.checkpoint(), "{purse:?} {withdrawn:?} {text}");
                    assert!(Checkpoint::read(&holder.checkpoint().bytes()).unwrap() == *holder.checkpoint());
                    counts[0] += 1;
                } else {
                    assert!(is_large, "{mine:?} {purse:?} {withdrawn:?} {text}");
                    let kind = match line.split(' ').next() {
                        Some("pay") => 2,
                        Some("season") => 11,
                        _ => 3,
                    };
                    counts[kind] += 1;
                    if kind == 3 {
                        eprintln!("only the ledger takes the last line: {purse:?} {withdrawn:?} {text}");
                    }
                }
                holder = after;
                counts[8] += u64::from(holder.checkpoint().issued.earned.max(holder.checkpoint().issued.free) > 1 << 63);
            }
            Ok(Err(why)) => {
                assert!(mine.is_err(), "{line}: {why} {purse:?} {text}");
                counts[if is_large { 4 } else { 1 }] += 1;
                counts[7] += u64::from(mine.is_ok());
                if is_large {
                    holder = Holder::of(&whole, &text).unwrap();
                }
            }
            Err(_) => {
                counts[if mine.is_err() { 5 } else { 6 }] += 1;
                if mine.is_ok() {
                    eprintln!("the ledger stops at {line}, and the check goes on: {purse:?} {withdrawn:?} {text}");
                }
                return counts;
            }
        }
    }
    counts
}

/// Claim 5: near 2^64 the check and the ledger take the same lines, but for the payments and seasons of the findings
/// above.
#[test]
fn near_the_most_that_can_be_counted_the_check_stops_where_the_ledger_does() {
    let before = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |about| {
        if !QUIET.get() {
            before(about);
        }
    }));
    let counts = rounds(env("BREAK_ROUNDS", 60) * 20, limit_round);
    for (name, count) in LIMIT_NAMES.iter().zip(counts) {
        println!("{name}: {count}");
    }
    assert_eq!([2, 3, 6, 7, 10, 11].map(|nth| counts[nth]), [0; 6], "{counts:?}");
}

/// Claim 8: a ledger with keys, whatever it starts with. After each line the holder has what a reader of the whole has;
/// no line is taken without its signature, or in a ledger that starts with something else.
#[test]
fn signed_ledgers_are_checked_as_they_are_replayed_whatever_they_start_with() {
    let folder = std::env::temp_dir().join(format!("deals-break-{}", std::process::id()));
    let (mut most, mut taken, mut refused) = (0, 0, 0);
    for (nth, start) in ["", "\n", "# a remark\n", "   \n\n#\n", "\r\n", "\u{3000}\n"].into_iter().enumerate() {
        let place = folder.join(nth.to_string());
        std::fs::create_dir_all(&place).unwrap();
        let file = place.join("a.deals");
        if !start.is_empty() {
            std::fs::write(&file, start).unwrap();
        }
        let mut store = lines::Store::<Ledger>::with_keys(file.to_str().unwrap(), place.join("keys"));
        for who in ["bank", "p", "m", "o", "j", "k"] {
            let (statement, is_there) = store.key(who).unwrap();
            if !is_there {
                store.add(&statement).unwrap();
            }
        }
        let h = format!("sha256-{}", sha(b"1"));
        let days = |n: u64| vec!["day"; n as usize].join("\n");
        let lines = [
            "deposit p 4000\ndeposit m 4000\ndeposit o 4000\ngrant p 77\njudge j\njudge k\njudge bank".to_string(),
            "# said by nobody\noffer c p 100 m\nclaim c m 31\ndispute c o\nrefute c j\nrefute c k".into(),
            "offer d p 100 m\nclaim d m\ndispute d p\nclear d j\ndispute d p\nrefute d k\nclear d j".into(),
            "deposit m 5 x\npay o p 50 y\nwithdraw o 40 z".into(),
            format!("offer e p 100 {h}\njoin e p f 20 3 5 100\nreserve f m r\nseason\nprove e m 31"),
            format!("offer g p 100 {h}\njoin g p h 20 1 5 100\n{}", days(1)),
            format!("check 6861732031\noffer i bank 30\noffer i p 30 {h}\nreuse i m e").replace("offer i bank 30\n", ""),
            days(JUDGE_WINDOW),
            "pay p m 21 # to m\nwithdraw m 21\n  day  \nseason".into(),
        ];
        for part in &lines {
            store.add(part).unwrap_or_else(|why| panic!("{part}: {why}"));
        }
        // Another key for the one who signs for all, and lines after it.
        std::fs::remove_file(place.join("keys/bank")).unwrap();
        drop(store);
        let text = std::fs::read_to_string(&file).unwrap();
        let mut holder = Holder::default();
        let (mut whole, mut above) = (ledger(), String::new());
        for line in text.split_terminator('\n') {
            let step = Step::Line(line.into());
            let (statement, signature) = lines::split_signature(line);
            let bare = holder.checkpoint().clone();
            if signature.is_some() {
                // The same without its signature, and in a ledger that started with something else.
                assert_eq!(holder.step(&Step::Line(statement.into())).unwrap_err().code, Code::Signature);
                let mut other = holder.checkpoint().clone();
                other.first[0] ^= 1;
                let witness = holder.show(&step).unwrap().0;
                let said = other.check(&step, &witness);
                assert!(said.is_err() || witness == [0, 0], "{line}");
                refused += 2;
            }
            most = most.max(holder.show(&step).unwrap_or_else(|why| panic!("{line}: {why:?}")).1.touched().len());
            let witness = holder.step(&step).unwrap();
            assert!(bare.check(&step, &witness).unwrap() == *holder.checkpoint());
            while let Some(step) = holder.pending() {
                most = most.max(holder.show(&step).unwrap().1.touched().len());
                holder.step(&step).unwrap();
            }
            if statement.split_whitespace().next() != Some("key") {
                whole.add(above.len() as u64, statement).unwrap();
                whole.settle();
            }
            above += &format!("{line}\n");
            let read = Holder::of(&whole, &above).unwrap();
            assert!(read.checkpoint() == holder.checkpoint(), "{line}");
            taken += 1;
        }
        assert_eq!(above, text);
    }
    println!("{taken} lines taken, {refused} refused, {most} keys at most");
    assert!(most <= WAYS);
    std::fs::remove_dir_all(folder).unwrap();
}

/// Steps from a state that somebody made up, with numbers as large as any that reads: whoever takes a checkpoint from a
/// stranger is told something false, but the check never panics, and what it gives out reads.
fn made_up_round(round: u64, _: &mut Dice) -> [u64; 4] {
    use crate::fund::{Fund, Right};
    use crate::tree::{Order, Pot};
    let mut dice = Dice::for_round(env("BREAK_OFFSET", 0) + round);
    let phases = [
        Phase::Offered, Phase::Open, Phase::Disputed, Phase::Funding, Phase::Paid, Phase::Lapsed, Phase::Given, Phase::Refuted,
    ];
    let proof = format!("sha256-{}", sha(b"1"));
    let mut dice_number = |most: u64| {
        let some = [0, 1, 20, 21, 1000, 1 << 32, most / 3, most - 14, most - 1, most];
        some[dice.roll(some.len() as u64) as usize]
    };
    let mut numbers = Vec::new();
    for _ in 0..80 {
        numbers.push((dice_number(MOST), dice_number(u64::MAX / 8), dice_number(u64::MAX)));
    }
    let mut next = numbers.iter().cycle().copied();
    let mut small = |dice: &mut Dice| if dice.roll(3) > 0 { dice.roll(99) } else { next.next().unwrap().0 };
    let mut large = numbers.iter().rev().cycle().copied();
    let mut total = |dice: &mut Dice| match dice.roll(4) {
        0 => large.next().unwrap().2,
        1 => large.next().unwrap().1,
        _ => dice.roll(99),
    };
    let people = ["a", "b", "j", "k", "m"];
    let who = |dice: &mut Dice| Name::from(people[dice.roll(5) as usize]);
    let mut at = Checkpoint::default();
    (at.first, at.length) = ([3; 32], [1, MOST - 9, MOST - 2][dice.roll(3) as usize]);
    at.day = [0, 9, MOST - 1, MOST][dice.roll(4) as usize];
    let mut tree = Tree::default();
    let mut values = Vec::new();
    for name in people {
        let purse = Purse { free: total(&mut dice), earned: total(&mut dice) };
        let person = Person { purse, undecided: small(&mut dice), judges: dice.roll(2) == 0, key: None };
        values.push((Key::Person(name.into()), Value::Person(person)));
    }
    for id in ["c", "d"] {
        let mut purse = |dice: &mut Dice| Purse { free: small(dice), earned: small(dice) };
        let [reward, bond, stake] = [purse(&mut dice), purse(&mut dice), purse(&mut dice)];
        let claim = Claim {
            phase: phases[dice.roll(phases.len() as u64) as usize],
            is_doubted: dice.roll(2) == 0,
            by: if dice.roll(3) == 0 { Name::default() } else { who(&mut dice) },
            payer: who(&mut dice),
            amount: small(&mut dice),
            disputed_by: if dice.roll(3) == 0 { Name::default() } else { who(&mut dice) },
            judged_by: if dice.roll(3) == 0 { Name::default() } else { who(&mut dice) },
            reward,
            bond,
            stake,
            proof: if dice.roll(2) == 0 { proof.as_str().into() } else { Name::default() },
            content: (dice.roll(2) == 0).then_some(1),
            since: [at.day, at.day.saturating_sub(WINDOW), at.day.saturating_sub(JUDGE_WINDOW)][dice.roll(3) as usize],
            ..Claim::default()
        };
        let fund = if claim.phase == Phase::Funding || dice.roll(4) == 0 { "f".into() } else { Name::default() };
        values.push((Key::Order(id.into()), Value::Order(Box::new(Order { claim, fund, fund_ends: at.day }))));
    }
    let right = Right { maker: who(&mut dice), request: "r".into(), day: 1, orders: 1, counted: total(&mut dice) };
    let right = Some(right).filter(|_| dice.roll(2) == 0);
    let fund = Fund {
        proof: proof.as_str().into(), by: who(&mut dice), target: small(&mut dice), closes: MOST, due: small(&mut dice), right,
    };
    let pot = Pot { fund, waiting: small(&mut dice), counted: total(&mut dice) };
    values.push((Key::Fund("f".into()), Value::Fund(Box::new(pot))));
    for (key, value) in values {
        if tree.set(&at.first, key, Some(value)).is_err() {
            return [1, 0, 0, 0];
        }
    }
    at.root = tree.root();
    at.fees = Purse { free: total(&mut dice), earned: total(&mut dice) };
    at.expired.free = total(&mut dice);
    // It is in balance if that can be, and the first line that is said may be a day or a season.
    let places = [at.root.sums.escrow, at.fees, at.expired];
    let Some(issued) = places.into_iter().try_fold(at.root.sums.held, Purse::plus) else { return [1, 0, 0, 0] };
    at.issued = issued;
    let at = Checkpoint::read(&at.bytes()).unwrap();
    let mut witness = vec![0];
    let mut all = Vec::new();
    tree.each(&mut |key, _| all.push((key.path(&at.first), true)));
    all.sort_unstable();
    tree.show(&all, 0, &mut witness);
    let mut counts = [0, 0, 0, 0];
    let mut steps = Vec::new();
    for id in ["c", "d"] {
        let n = 21 + dice.roll(1000);
        steps.extend([Step::Settle(id.into()), Step::Assign(id.into()), Step::Expire(Key::Order(id.into()))]);
        for who in people {
            let events = ["cancel", "claim", "dispute", "clear", "refute", "accept"];
            steps.extend(events.map(|event| Step::Line(format!("{event} {id} {who}"))));
            steps.push(Step::Line(format!("prove {id} {who} 31")));
            steps.push(Step::Line(format!("join {id} {who} f 1 {} {} 0", 1 + n, 2 + n)));
            steps.push(Step::Line(format!("pay {who} m 1000000000 {id}{n}")));
        }
    }
    for who in people {
        steps.push(Step::Expire(Key::Person(who.into())));
        for line in ["grant W 1000000000", "deposit W 1000000000", "withdraw W 1000000000", "reserve f W q", "offer z W 1000000000"] {
            steps.push(Step::Line(line.replace('W', who)));
        }
    }
    steps.extend(["day", "season"].map(|line| Step::Line(line.into())));
    for step in &steps {
        match at.check(step, &witness) {
            Ok(after) => {
                assert!(Checkpoint::read(&after.bytes()).unwrap() == after, "{step:?}");
                counts[1] += 1;
            }
            Err(refusal) => counts[if refusal.code == Code::TooLarge { 2 } else { 3 }] += 1,
        }
    }
    counts
}

/// Claim 6: nothing that reads makes the check panic.
#[test]
fn made_up_states_with_the_largest_numbers_never_make_it_panic() {
    let counts = rounds(env("BREAK_ROUNDS", 60) * 10, made_up_round);
    println!("made up: too large to be, taken, too large, refused: {counts:?}");
    assert!(counts.iter().all(|count| *count > 0), "{counts:?}");
}

/// `count` branches as flat as they can be, and at each end this.
fn full(count: usize, end: &[u8], out: &mut Vec<u8>) {
    if count == 0 {
        out.extend(end);
        return;
    }
    out.push(2);
    let left = (count - 1) / 2;
    full(left, end, out);
    full(count - 1 - left, end, out);
}

/// Claim 6: what it costs to refuse the worst bytes of every form, beside the largest right step.
#[test]
fn no_witness_costs_much_more_to_refuse_than_a_right_one_to_take() {
    let digits = |n: usize| {
        let mut number = Vec::new();
        write_number(&mut number, n as u64);
        number
    };
    // As large as they can be if all of them together fit.
    let sums = [&[63][..], &[255, 255, 255, 255, 255, 255, 255, 7].repeat(6)].concat();
    let number = |n: usize| [&[1, 3][..], &digits(n), "x".repeat(n).as_bytes()].concat();
    let ends = [
        ("nothing", vec![0]),
        ("a cut branch without sums", [&[3][..], &[7; 32], &[0]].concat()),
        ("a cut branch with sums", [&[3][..], &[7; 32], &sums].concat()),
        ("a closed leaf without sums", [&[4][..], &[7; 64], &[0]].concat()),
        ("a program with no name", number(0)),
        ("a program with a name of 21", number(21)),
        ("a program with a name of 85", number(85)),
        ("a program with a name of 500", number(500)),
        ("somebody with nothing", vec![1, 1, 0, 0, 0, 0, 0]),
        ("a closed leaf with sums", [&[4][..], &[7; 64], &sums].concat()),
    ];
    let mut slowest = 0.0_f64;
    for (what, end) in &ends {
        let branches = (WITNESS_BYTES - 2 - end.len()) / (1 + end.len());
        for count in [branches.min(WAYS * 257), branches] {
            let mut bytes = vec![0];
            full(count, end, &mut bytes);
            assert!(bytes.len() <= WITNESS_BYTES);
            let mut best = f64::MAX;
            for _ in 0..7 {
                let start = std::time::Instant::now();
                assert!(Checkpoint::default().check(&Step::Line("day".into()), &bytes).is_err());
                best = best.min(start.elapsed().as_secs_f64() * 1e6);
            }
            println!("{count} branches with {what}: {} bytes refused in {best:.0} us", bytes.len());
            slowest = slowest.max(best);
        }
    }
    println!("at most {slowest:.0} us");
    assert!(slowest < 20_000.0, "{slowest}");
}
