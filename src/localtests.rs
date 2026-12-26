use std::collections::BTreeMap;

#[path = "localtests_witness.rs"]
mod witness;
pub use witness::lie;
#[path = "localtests_limits.rs"]
mod limits;
#[path = "localtests_steps.rs"]
mod steps;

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

fn refusal(holder: &mut Holder, step: Step) -> Code {
    let before = holder.checkpoint().clone();
    let code = holder.step(&step).unwrap_err().code;
    assert!(before == *holder.checkpoint());
    code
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
