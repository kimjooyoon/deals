use std::collections::BTreeMap;

use lines::dice::{Dice, rounds};
use lines::events::{LONG_NAME, NAME};
use lines::{Document, Name, Store};

use crate::Claim;
use crate::ledger::{EVENTS, Ledger, Phase, Purse};
use crate::local::{Checkpoint, Code, FORM, Holder, LINE_BYTES, Refusal, Step, WITNESS_BYTES};
use crate::rules::{JUDGE_WINDOW, PROOF_BYTES, WINDOW};
use crate::tests::{hex, ledger, sha};
use crate::tree::{Fault, Hash, Key, MOST, Person, Reader, Touched, Tree, Value, write_number};

/// Where a checkpoint has how many blocks its hash has counted: after the form, the hash of the first line and eight words.
const COUNT: usize = FORM.len() + 32 + 32;

/// A ledger that is read as a whole, and beside it one of which each step is checked by itself.
pub struct Pair {
    pub whole: Ledger,
    pub text: String,
    pub holder: Holder,
    /// Every step with its witness, for a reader who has nothing but the first checkpoint, and that before each.
    shown: Vec<Shown>,
}

impl Pair {
    pub fn new() -> Self {
        Self { whole: ledger(), text: String::new(), holder: Holder::default(), shown: Vec::new() }
    }

    fn of(lines: &[&str]) -> Self {
        let mut pair = Self::new();
        lines.iter().for_each(|line| assert!(pair.add(line), "{line}"));
        pair
    }

    fn step(&mut self, step: Step) -> Result<(), Refusal> {
        let before = self.holder.checkpoint().clone();
        let witness = self.holder.step(&step)?;
        assert!(witness.len() <= WITNESS_BYTES / 4, "{step:?}: {}", witness.len());
        self.shown.push((before, step, witness));
        Ok(())
    }

    /// Both take it or both refuse it, and then they have the same state. False if they refuse.
    pub fn add(&mut self, line: &str) -> bool {
        let mine = self.step(Step::Line(line.into()));
        let real = self.whole.add(self.text.len() as u64, line);
        assert_eq!(mine.is_ok(), real.is_ok(), "{}{line}\n{mine:?} {real:?}", self.text);
        if let Err(refusal) = mine {
            assert_eq!(refusal.code, Code::Rule, "{line}: {refusal:?}");
            return false;
        }
        self.whole.settle();
        self.text += &format!("{line}\n");
        while let Some(step) = self.holder.pending() {
            assert!(!self.holder.checkpoint().is_finished(), "{line}: {step:?}");
            self.step(step).unwrap_or_else(|why| panic!("{}: {why:?}", self.text));
        }
        assert!(self.holder.checkpoint().is_finished(), "{line}");
        self.agree();
        true
    }

    fn agree(&self) {
        let whole = Holder::of(&self.whole, &self.text).unwrap();
        assert_eq!(self.holder.checkpoint(), whole.checkpoint(), "{}", self.text);
    }
}

pub const TEXT_RULES: &str = "has 1";
pub const LINES: u64 = 90;

/// Who and what a random ledger is about. The last three people judge most.
pub struct Names {
    people: Vec<String>,
    orders: Vec<String>,
    funds: Vec<String>,
}

fn pick(dice: &mut Dice, from: &[String]) -> String {
    from[dice.roll(from.len() as u64) as usize].clone()
}

impl Names {
    pub fn few() -> Self {
        let named = |letter: &str, count: u64| (0..count).map(|n| format!("{letter}{n}")).collect();
        Self { people: named("u", 5), orders: named("c", 60), funds: named("f", 4) }
    }

    /// Names whose paths in this ledger share their first 12 bits in two groups, beside names that share nothing: leaves
    /// are taken out deep in the tree, beside leaves that move up far and beside branches that stay.
    pub fn deep(ledger: &Hash) -> Self {
        let top = |key: Key| {
            let path = key.path(ledger);
            u16::from(path[0]) << 4 | u16::from(path[1] >> 4)
        };
        let mut groups = BTreeMap::<u16, Vec<String>>::new();
        for name in (0..1 << 16).map(|n| format!("p{n}")) {
            groups.entry(top(Key::Person(name.as_str().into()))).or_default().push(name);
        }
        let mut largest: Vec<_> = groups.into_iter().collect();
        largest.sort_by_key(|(_, names)| std::cmp::Reverse(names.len()));
        let tops = [largest[0].0, largest[1].0];
        let near = |kind: fn(Name) -> Key, letter: &str, count: usize| {
            let names = (0..).map(|n| format!("{letter}{n}"));
            names.filter(|name| tops.contains(&top(kind(name.as_str().into())))).take(count).collect::<Vec<_>>()
        };
        let far = |letter: &str, count: usize| (0..count).map(|n| format!("{letter}{n}")).collect::<Vec<_>>();
        let people = [&far("q", 2)[..], &largest[1].1[..3], &largest[0].1[..5]].concat();
        let orders = [near(Key::Order, "c", 24), far("d", 24)].concat();
        Self { people, orders, funds: [near(Key::Fund, "f", 2), far("g", 2)].concat() }
    }

    pub fn judges(&self) -> &[String] {
        &self.people[self.people.len() - 3..]
    }

    fn keys(&self) -> Vec<Key> {
        let of = |names: &[String], kind: fn(Name) -> Key| -> Vec<Key> {
            names.iter().map(|name| kind(name.as_str().into())).collect()
        };
        [of(&self.people, Key::Person), of(&self.orders, Key::Order), of(&self.funds, Key::Fund)].concat()
    }
}

/// A line that is often right: names from few, amounts from the edges and between, all statements.
pub fn line(dice: &mut Dice, ledger: &Ledger, names: &Names) -> String {
    let known = ledger.claims();
    let ids: Vec<&String> = known.keys().collect();
    let who = |dice: &mut Dice| pick(dice, &names.people);
    let (a, b) = (who(dice), who(dice));
    let (id, about) = match dice.roll(8) {
        0 => (pick(dice, &names.orders), None),
        _ if ids.is_empty() => (names.orders[0].clone(), None),
        _ => {
            let id = ids[dice.roll(ids.len() as u64) as usize];
            (id.clone(), known.get(id))
        }
    };
    let new = pick(dice, &names.orders);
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
    let judge = pick(dice, names.judges());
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
            // Mostly one that can be reserved, if there is one.
            let is_ready = |name: &&String| {
                ledger
                    .fund(name)
                    .is_some_and(|fund| fund.state(ledger.day) == "open" && ledger.raised(name).1 >= fund.target)
            };
            let ready = names.funds.iter().find(is_ready).filter(|_| dice.roll(4) > 0);
            let fund = ready.cloned().unwrap_or_else(|| pick(dice, &names.funds));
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
        35 if dice.roll(3) == 0 => "season".into(),
        36 => {
            let words = [a.clone(), b.clone()];
            let mut people = words.iter().cycle();
            dice.event(&EVENTS, &mut |word| match word {
                "NAME" => id.clone(),
                "WHO" => people.next().unwrap().clone(),
                "N" => n.to_string(),
                "HEX" => hex(b"1"),
                _ => format!("sha256-{}", sha(b"1")),
            })
        }
        37 => ["", "# a remark", "  day # with a remark", "nothing", "day day", "grant u1 +5"][dice.roll(6) as usize]
            .into(),
        38 => "day".into(),
        _ => format!("judge {judge}"),
    }
}

/// An offer with a proof joins a fund, mostly on the terms that the fund has.
fn join(dice: &mut Dice, ledger: &Ledger, known: &BTreeMap<String, Claim>, names: &Names) -> String {
    let fits = |claim: &Claim| claim.phase == Phase::Offered && !claim.proof.is_empty() && claim.reward.earned > 0;
    let offers: Vec<_> = known.iter().filter(|(_, claim)| fits(claim)).collect();
    if offers.is_empty() {
        return format!("offer {} {} 30 sha256-{}", pick(dice, &names.orders), pick(dice, &names.people), sha(b"1"));
    }
    let (id, claim) = offers[dice.roll(offers.len() as u64) as usize];
    let funds = names.funds.iter().filter_map(|name| Some((ledger.fund(name)?, name)));
    let same = funds
        .filter(|(fund, _)| fund.state(ledger.day) == "open" && (&fund.proof, &fund.by) == (&claim.proof, &claim.by));
    let (mut terms, fund) = match same.last().filter(|_| dice.roll(6) > 0) {
        Some((fund, name)) => ([fund.target, fund.closes, fund.due], name.clone()),
        None => {
            let closes = ledger.day + 1 + dice.roll(4);
            ([dice.roll(60), closes, closes + 1 + dice.roll(4)], pick(dice, &names.funds))
        }
    };
    if dice.roll(12) == 0 {
        terms[dice.roll(3) as usize] = [0, 1, ledger.day, 1_000_000_000, 1_000_000_001][dice.roll(5) as usize];
    }
    let earned = claim.reward.earned + u64::from(dice.roll(12) == 0);
    format!("join {id} {} {fund} {} {} {} {earned}", claim.payer, terms[0], terms[1], terms[2])
}

fn round(round: u64, dice: &mut Dice) -> [u64; COUNTS] {
    let mut pair = Pair::new();
    for judge in ["u3", "u4", "u2"].iter().take(dice.roll(4) as usize) {
        assert!(pair.add(&format!("judge {judge}")));
    }
    let (names, mut counts) = (Names::few(), [0; COUNTS]);
    for _ in 0..LINES {
        for line in line(dice, &pair.whole, &names).split('\n') {
            let steps = pair.shown.len();
            let taken = pair.add(line);
            let first = line.split_whitespace().next();
            if let Some(event) = EVENTS.iter().position(|event| first.is_some_and(|first| event.is_called(first))) {
                counts[2 * event + usize::from(!taken)] += 1;
            }
            for (_, step, _) in pair.shown.iter().skip(steps) {
                counts[SETTLED] += u64::from(matches!(step, Step::Settle(_)));
                counts[SETTLED + 1] += u64::from(matches!(step, Step::Expire(_)));
                counts[SETTLED + 2] += u64::from(matches!(step, Step::Assign(_)));
            }
        }
    }
    if round.is_multiple_of(8) {
        // Who has nothing but the first checkpoint comes to the same end, also if each part is read by somebody else:
        // two parts belong together if the first ends as the second starts.
        let parts = pair.shown.chunks(1 + dice.roll(40) as usize);
        let ends: Vec<_> = parts.clone().map(|part| read(part, &part[0].0).unwrap()).collect();
        let starts = parts.skip(1).map(|part| &part[0].0).chain([pair.holder.checkpoint()]);
        assert!(ends.iter().eq(starts), "{}", pair.text);
    }
    counts
}

type Shown = (Checkpoint, Step, Vec<u8>);

fn read(part: &[Shown], start: &Checkpoint) -> Result<Checkpoint, Refusal> {
    let start = Checkpoint::read(&start.bytes())?;
    part.iter().try_fold(start, |at, (_, step, witness)| at.check(step, witness))
}

const SETTLED: usize = 2 * EVENTS.len();
const COUNTS: usize = SETTLED + 3;
const ROUNDS: u64 = 3000;

#[test]
fn checking_each_step_by_itself_is_as_good_as_reading_the_whole_ledger() {
    let counts = rounds(ROUNDS, round);
    for (event, count) in EVENTS.iter().zip(counts.chunks(2)) {
        let name = event.0.split(' ').next().unwrap();
        println!("{name}: {} taken, {} refused", count[0], count[1]);
        assert!(count[0] > 100, "{name} {count:?}");
        assert!(count[1] > 100 || ["day", "season", "judge"].contains(&name), "{name} {count:?}");
    }
    println!("{} settled, {} expired, {} assigned", counts[SETTLED], counts[SETTLED + 1], counts[SETTLED + 2]);
    assert!(counts[SETTLED..].iter().all(|count| *count > 500));
}

#[test]
#[ignore]
fn replay_local_round() {
    lines::dice::replay("DEALS_LOCAL_ROUND", ROUNDS, round);
}

/// Whether all of them are there after a step, or none.
fn touching(mut paths: Vec<Hash>, stay: bool) -> Vec<Touched> {
    paths.sort_unstable();
    paths.into_iter().map(|path| (path, stay)).collect()
}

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

fn refusal(holder: &mut Holder, step: Step) -> Code {
    let before = holder.checkpoint().clone();
    let code = holder.step(&step).unwrap_err().code;
    assert!(before == *holder.checkpoint());
    code
}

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

/// A tree of these people as a witness, with nothing cut off.
fn whole(people: &[(&str, u64)]) -> (Tree, Vec<u8>) {
    let mut tree = Tree::default();
    let person = |(who, earned): &(&str, u64)| {
        let purse = Purse { free: 0, earned: *earned };
        (Key::Person((*who).into()), Some(Value::Person(Person { purse, ..Person::default() })))
    };
    tree.apply(&SOME, people.iter().map(person)).unwrap();
    let paths = people.iter().map(|(who, _)| Key::Person((*who).into()).path(&SOME)).collect();
    let mut witness = vec![0];
    tree.show(&touching(paths, true), 0, &mut witness);
    (tree, witness)
}

/// The first line of some ledger.
const SOME: Hash = [7; 32];

fn branches(witness: &[u8]) -> [&[u8]; 2] {
    let mut from = Reader(witness.strip_prefix(&[0, 2]).unwrap());
    let both = from.0;
    Tree::read(&mut from, &SOME, 1).unwrap();
    both.split_at(both.len() - from.0.len()).into()
}

fn holding(people: &[(&str, u64)]) -> Checkpoint {
    let mut at = Checkpoint::default();
    (at.first, at.length) = (SOME, 1);
    (at.root, at.issued.earned) = (whole(people).0.root(), people.iter().map(|person| person.1).sum());
    at
}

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

#[test]
fn a_signed_line_is_checked_as_in_the_whole_ledger() {
    let folder = std::env::temp_dir().join(format!("deals-local-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let file = folder.join("a.deals");
    let mut store = Store::<Ledger>::with_keys(file.to_str().unwrap(), folder.join("keys"));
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
    let mut store = Store::<Ledger>::with_keys(file.to_str().unwrap(), folder.join("keys"));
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

fn text_at(text: &str, lines: usize) -> String {
    text.split_inclusive('\n').take(lines).collect()
}

fn store_at(text: &str, lines: usize) -> &'static Ledger {
    let mut ledger = ledger();
    let mut at = 0;
    for line in text.split_inclusive('\n').take(lines) {
        let statement = line.trim_end().split(" ~").next().unwrap();
        if !statement.starts_with("key ") {
            ledger.add(at, statement).unwrap();
            ledger.settle();
        }
        at += line.len() as u64;
    }
    Box::leak(Box::new(ledger))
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
    let mut store = lines::Store::<Ledger>::with_keys(&file, folder.join("keys"));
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
