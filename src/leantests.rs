//! The same cases for the ledger, for the checker, and for the model in Lean about which the proofs in `spec/lean` are.
//! What Lean said is kept, so that these tests need no Lean, and with it which sources and which cases that was about.

use std::io::Write;
use std::ops::Range;
use std::process::{Command, Stdio};
use std::sync::Mutex;

use lines::dice::Dice;

use crate::check;
use crate::localtests::{LINES, Names, Pair, TEXT_RULES, line};
use crate::tests::{hex, sha};
use crate::tree::{Key, Value};

const FOLDER: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/spec/lean");

macro_rules! lean_sources {
    ($($name:literal),+ $(,)?) => {
        &[$(($name, include_str!(concat!("../spec/lean/", $name, ".lean")))),+]
    };
}

type Source = (&'static str, &'static str);
const MODEL: &[Source] = lean_sources!["Tree", "Program", "Ledger", "Claims"];
const PROOFS: &[Source] = lean_sources![
    "ViewProofs",
    "Soundness",
    "Coverage",
    "Placement",
    "WitnessProofs",
    "Conservation",
    "Proofs",
    "Sharp",
];
const CHECKS: &[Source] = lean_sources!["Axioms", "Run"];
const KEPT: &str = include_str!("../spec/lean/kept.txt");
const ROUNDS: Range<u64> = 0..200;

fn row(words: &[&dyn ToString]) -> String {
    let words = words.iter().map(|word| word.to_string());
    words.map(|word| if word.is_empty() { "-".into() } else { word }).collect::<Vec<_>>().join(" ")
}

/// The state as the model writes it.
fn text(pair: &Pair) -> String {
    let at = pair.holder.checkpoint();
    let [issued, fees, expired, withdrawn] = [at.issued, at.fees, at.expired, at.withdrawn];
    let length = pair.text.len();
    let mut rows = Vec::new();
    pair.holder.tree.each(&mut |key, value| {
        rows.push(match (key, value) {
            (Key::Person(who), Value::Person(p)) => {
                row(&[&"person", who, &p.purse.free, &p.purse.earned, &p.undecided, &u8::from(p.judges)])
            }
            (Key::Order(id), Value::Order(order)) => {
                let c = &order.claim;
                let content = c.content.map_or(String::new(), |at| at.to_string());
                let names = row(&[&c.by, &c.payer, &c.disputed_by, &c.judged_by, &c.proof, &order.fund]);
                let numbers = row(&[&c.amount, &c.paid_free, &c.offered, &c.since, &order.fund_ends]);
                let [reward, bond, stake] = [c.reward, c.bond, c.stake].map(|p| row(&[&p.free, &p.earned]));
                let start = row(&[&"order", id, &(c.phase as u8), &u8::from(c.is_doubted)]);
                row(&[&start, &names, &numbers, &reward, &bond, &stake, &content])
            }
            (Key::Check(hash), Value::Check) => row(&[&"check", hash]),
            (Key::Fund(name), Value::Fund(pot)) => {
                let f = &pot.fund;
                let start = row(&[&"fund", name, &f.proof, &f.by, &f.target, &f.closes, &f.due]);
                let start = row(&[&start, &pot.waiting, &pot.counted]);
                match &f.right {
                    Some(r) => row(&[&start, &r.maker, &r.request, &r.day, &r.orders, &r.counted]),
                    None => start,
                }
            }
            (Key::Backer(fund, payer), Value::Backer(orders)) => row(&[&"backer", fund, payer, orders]),
            (Key::Request(maker, request), Value::Request(fund)) => row(&[&"request", maker, request, fund]),
            _ => panic!("{key:?} {value:?}"),
        });
    });
    rows.sort_unstable();
    let purses = [issued, fees, expired, withdrawn].map(|purse| row(&[&purse.free, &purse.earned])).join(" ");
    rows.insert(0, row(&[&"ledger", &length, &at.day, &at.seasons, &purses]));
    rows.join("\n")
}

fn digest(text: &str) -> u64 {
    text.bytes().fold(0xcbf2_9ce4_8422_2325, |hash, byte| (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3))
}

/// The cases as Lean reads them, and what the ledger and the checker say of each round: which lines they take, and the
/// state after them. `Pair` has compared the two after every line.
fn cases(rounds: Range<u64>) -> (String, String) {
    let contents = ["done", "0", "1", "2", TEXT_RULES].map(str::as_bytes);
    let (programs, others): (Vec<&[u8]>, Vec<&[u8]>) =
        contents.iter().partition(|content| check::valid(content).is_ok());
    let mut cases = String::new();
    for (kind, contents) in [("program", &programs), ("content", &others)] {
        for content in contents {
            cases += &format!("{kind} {} {}\n", hex(content), sha(content));
        }
    }
    for program in &programs {
        for content in contents.iter().filter(|content| check::accepts(program, content) == Ok(true)) {
            cases += &format!("accepts {} {}\n", sha(program), hex(content));
        }
    }
    let (names, mut said) = (Names::few(), String::new());
    for round in rounds {
        let (mut dice, mut pair, mut verdicts) = (Dice::for_round(1_000_000 + round), Pair::new(), String::new());
        cases += &format!("round {round}\n");
        for judge in ["u3", "u4", "u2"].iter().take(dice.roll(4) as usize) {
            let line = format!("judge {judge}");
            verdicts.push(if pair.add(&line) { '1' } else { '0' });
            cases += &format!("do {line}\n");
        }
        for _ in 0..LINES {
            for line in line(&mut dice, &pair.whole, &names).split('\n') {
                verdicts.push(if pair.add(line) { '1' } else { '0' });
                cases += &format!("do {line}\n");
            }
        }
        cases += "end\n";
        said += &format!("{round} {verdicts} {}\n", digest(&text(&pair)));
    }
    (cases, said)
}

fn about(cases: &str) -> String {
    let toolchain = ("lean-toolchain", include_str!("../spec/lean/lean-toolchain"));
    let sources: String = std::iter::once(&toolchain)
        .chain(MODEL)
        .chain(PROOFS)
        .chain(CHECKS)
        .map(|(name, text)| format!("{name} {}\n", sha(text.as_bytes())))
        .collect();
    format!("sources {}\ncases {}\n", sha(sources.as_bytes()), sha(cases.as_bytes()))
}

#[test]
fn the_model_in_lean_takes_the_same_lines_to_the_same_states() {
    let (cases, said) = cases(ROUNDS);
    let kept = KEPT.split_at(KEPT.match_indices('\n').nth(1).expect("two lines about what it is").0 + 1);
    assert!(kept.0 == about(&cases), "the sources or the cases changed: run lean_says_the_same with DEALS_LEAN_KEEP=1");
    assert!(
        kept.1.lines().eq(said.lines()),
        "{:?}",
        kept.1.lines().zip(said.lines()).find(|(kept, said)| kept != said)
    );
    // Many lines are taken and many refused, or this says little.
    let count =
        |verdict: char| said.lines().map(|round| round.split(' ').nth(1).unwrap().matches(verdict).count()).sum();
    let (taken, refused): (usize, usize) = (count('1'), count('0'));
    println!("{ROUNDS:?},{taken} lines taken, {refused} refused");
    assert!(taken > 5000 && refused > 5000, "{taken} {refused}");
}

fn lean(folder: &str, args: &[&str], input: &str) -> String {
    let mut lean = Command::new("lean");
    // In MB, and threads: a proof that needs more has to be split, not to take the memory of the whole computer.
    lean.current_dir(FOLDER).env("LEAN_PATH", folder).args(["-M", "4096", "-j", "2"]).args(args);
    let mut lean = lean.stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("Lean is installed");
    let mut stdin = lean.stdin.take().unwrap();
    std::thread::scope(|scope| {
        scope.spawn(move || stdin.write_all(input.as_bytes()));
        let output = lean.wait_with_output().unwrap();
        let said = String::from_utf8(output.stdout).unwrap();
        assert!(output.status.success() && !said.contains("warning:"), "{args:?}: {said}");
        said
    })
}

/// One at a time: two of them side by side could take the memory of the whole computer.
static LEAN: Mutex<()> = Mutex::new(());

/// Compiles these from the sources, one after the other, with nothing that was there before.
fn compile(parts: impl Iterator<Item = &'static Source>) -> &'static str {
    let folder = concat!(env!("CARGO_MANIFEST_DIR"), "/target/lean");
    _ = std::fs::remove_dir_all(folder);
    std::fs::create_dir_all(folder).unwrap();
    for (part, _) in parts {
        lean(folder, &["-o", &format!("{folder}/{part}.olean"), &format!("{part}.lean")], "");
    }
    folder
}

#[test]
#[ignore = "needs Lean"]
fn lean_proves_the_claims() {
    let _alone = LEAN.lock();
    print!("{}", lean(compile(MODEL.iter().chain(PROOFS)), &["Axioms.lean"], ""));
}

/// DEALS_LEAN_ROUNDS=FIRST..END takes other cases than are kept, and DEALS_LEAN_KEEP=1 keeps what it said.
#[test]
#[ignore = "needs Lean"]
fn lean_says_the_same() {
    let _alone = LEAN.lock();
    let given = std::env::var("DEALS_LEAN_ROUNDS").ok();
    let rounds = given.map_or(ROUNDS, |rounds| {
        let (first, end) = rounds.split_once("..").expect("FIRST..END");
        first.parse().unwrap()..end.parse().unwrap()
    });
    let (cases, said) = cases(rounds.clone());
    let model = lean(compile(MODEL.iter()), &["--run", "Run.lean"], &cases);
    let wrong = model.lines().zip(said.lines()).find(|(model, said)| model != said);
    assert!(wrong.is_none() && model.lines().count() == rounds.clone().count(), "{wrong:?}");
    println!("{rounds:?}: all rounds are the same");
    if rounds == ROUNDS {
        let kept = about(&cases) + &model;
        if std::env::var_os("DEALS_LEAN_KEEP").is_some() {
            std::fs::write(format!("{FOLDER}/kept.txt"), &kept).unwrap();
        } else {
            assert!(KEPT == kept, "what is kept isn't what Lean says now");
        }
    }
}
