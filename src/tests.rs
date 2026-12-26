use lines::dice::{Dice, rounds};
use lines::{Document, Store, Text, Value, json};

#[path = "tests_answers.rs"]
mod answers;
#[path = "tests_claims.rs"]
mod claims;
#[path = "tests_history.rs"]
mod history;
#[path = "tests_offers.rs"]
mod offers;
#[path = "tests_proofs.rs"]
mod proofs;
#[path = "tests_rollback.rs"]
mod rollback;
#[path = "tests_rules.rs"]
mod rules;
#[path = "tests_settlement.rs"]
mod settlement;
#[path = "tests_simulation.rs"]
mod simulation;
#[path = "tests_watching.rs"]
mod watching;

use crate::ask::TOOL;
use crate::ledger::{Ledger, Phase, Place, Purse, fee};
use crate::rules::{BOND_MULTIPLE, JUDGE_WINDOW, PROOF_BYTES, WINDOW};

fn all(places: impl Iterator<Item = (Place, Purse)>) -> Vec<(Place, Purse)> {
    places.collect()
}

pub(crate) fn ledger() -> Ledger {
    Ledger::new(Text::Memory(String::new()))
}

pub(crate) fn add(ledger: &mut Ledger, line: &str) -> Result<(), String> {
    ledger.add(0, line)?;
    ledger.settle();
    Ok(())
}

pub(crate) fn run(text: &str) -> Ledger {
    let mut ledger = ledger();
    _ = ["judge carl", "deposit dan 1000"].map(|line| add(&mut ledger, line).unwrap());
    text.lines().for_each(|line| add(&mut ledger, line.trim()).unwrap_or_else(|e| panic!("{line}: {e}")));
    ledger
}

fn refused(ledger: &Ledger, line: &str) {
    assert!(ledger.check(line).is_err(), "{line}");
}

pub(crate) fn has(ledger: &Ledger, who: &str) -> (u64, u64) {
    let purse = ledger.purse(&Place::Person(who.into()));
    (purse.free, purse.earned)
}

pub(crate) fn ask(ledger: &Ledger, name: &str, argument: &str) -> Value {
    (TOOL.questions.iter().find(|question| question.name == name).unwrap().answer)(ledger, argument).unwrap()
}

pub(crate) fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

pub(crate) fn sha(content: &[u8]) -> String {
    use sha2::Digest;
    hex(&sha2::Sha256::digest(content))
}

fn ended(ledger: &Ledger, maker: &str, product: &str) -> Vec<(String, String, u64)> {
    ledger.ordered(maker, product).map(|(id, claim)| (id, format!("{:?}", claim.phase), claim.amount)).collect()
}

fn program(body: &str) -> (String, String) {
    let module = wat::parse_str(format!("(module {body})")).unwrap();
    (format!("check {}", hex(&module)), format!("check-{}", sha(&module)))
}

const FACTORS: &str = r#"(memory (export "memory") 1)
    (func (export "check") (param $at i32) (param $length i32) (result i32)
        (if (i32.ne (local.get $length) (i32.const 16)) (then (return (i32.const 0))))
        (i32.and
            (i32.and
                (i64.gt_u (i64.load (local.get $at)) (i64.const 1))
                (i64.gt_u (i64.load offset=8 (local.get $at)) (i64.const 1)))
            (i32.and
                (i64.lt_u (i64.load (local.get $at)) (i64.const 1000036000099))
                (i64.eq (i64.mul (i64.load (local.get $at)) (i64.load offset=8 (local.get $at)))
                    (i64.const 1000036000099)))))"#;

pub(crate) const ROOT: &str = r#"(import "content" "run" (func $run (param i64) (result i64)))
    (memory (export "memory") 1)
    (func (export "check") (param $at i32) (param $length i32) (result i32)
        (local $i i32) (local $x i64) (local $root i64)
        (local.set $x (i64.const 0xcbf29ce484222325))
        (loop $next
            (local.set $x (i64.mul (i64.const 0x100000001b3)
                (i64.xor (local.get $x) (i64.load8_u (i32.add (local.get $at) (local.get $i))))))
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br_if $next (i32.lt_u (local.get $i) (local.get $length))))
        (local.set $i (i32.const 50))
        (loop $try
            (local.set $x (i64.add (i64.mul (local.get $x) (i64.const 6364136223846793005)) (i64.const 1442695040888963407)))
            (local.set $root (call $run (i64.shr_u (local.get $x) (i64.const 24))))
            (if (i64.gt_u (local.get $root) (i64.const 1048575)) (then (return (i32.const 0))))
            (if (i64.gt_u (i64.mul (local.get $root) (local.get $root)) (i64.shr_u (local.get $x) (i64.const 24)))
                (then (return (i32.const 0))))
            (local.set $root (i64.add (local.get $root) (i64.const 1)))
            (if (i64.le_u (i64.mul (local.get $root) (local.get $root)) (i64.shr_u (local.get $x) (i64.const 24)))
                (then (return (i32.const 0))))
            (local.set $i (i32.sub (local.get $i) (i32.const 1)))
            (br_if $try (local.get $i)))
        (i32.const 1))"#;

pub(crate) const RIGHT: &str = r#"(func (export "run") (param $x i64) (result i64) (local $bit i64) (local $root i64)
    (local.set $bit (i64.const 524288))
    (loop $next
        (local.set $root (i64.add (local.get $root) (local.get $bit)))
        (if (i64.gt_u (i64.mul (local.get $root) (local.get $root)) (local.get $x))
            (then (local.set $root (i64.sub (local.get $root) (local.get $bit)))))
        (local.set $bit (i64.shr_u (local.get $bit) (i64.const 1)))
        (br_if $next (i64.ne (local.get $bit) (i64.const 0))))
    (local.get $root))"#;

pub(crate) fn lists_are_right(ledger: &Ledger, line: &str) {
    let claims = ledger.claims();
    let same = |list: &str, wanted: &dyn Fn(&crate::Claim) -> bool| {
        let mut there: Vec<_> = ledger.list(list, "").map(|(_, id, _)| id).collect();
        there.sort();
        let all = claims.iter().filter(|(_, claim)| !claim.phase.is_over() && wanted(claim));
        assert!(there.iter().eq(all.map(|(id, _)| id)), "{list} after {line}");
    };
    let is = |claim: &crate::Claim, phases: &[Phase]| phases.contains(&claim.phase);
    same("offers", &|claim| is(claim, &[Phase::Offered]));
    same("disputes", &|claim| is(claim, &[Phase::Disputed]));
    same("due", &|claim| is(claim, &[Phase::Open, Phase::Disputed]));
    for who in ["u0", "u1", "u2", "u3", "u4"] {
        same(&format!("of {who}"), &|claim| {
            [&claim.by, &claim.payer, &claim.disputed_by].iter().any(|name| **name == who)
        });
        same(&format!("in {who}"), &|claim| {
            is(claim, &[Phase::Disputed])
                && [&claim.by, &claim.payer, &claim.disputed_by].iter().any(|name| **name == who)
        });
        let own = |(id, claim): (&String, &crate::Claim)| Some(crate::ask::own_todo(ledger, who, id, claim)?.0);
        let told: std::collections::HashSet<String> = crate::todo(ledger, who).map(|(event, _)| event).collect();
        let mut own = claims.iter().filter_map(own).filter(|event| ledger.check(event).is_ok());
        assert!(own.all(|event| told.contains(&event)), "{who} after {line}");
        let undecided = |claim: &&crate::Claim| {
            claim.payer == who && claim.disputed_by == who && is(claim, &[Phase::Disputed, Phase::Lapsed])
        };
        assert_eq!(ledger.undecided(who), claims.values().filter(undecided).count() as u64, "{who} after {line}");
        let lost = |claim: &&crate::Claim| claim.by == who && claim.phase == Phase::Refuted;
        assert_eq!(ledger.lost(who), claims.values().filter(lost).count() as u64, "{who} after {line}");
    }
    assert!(
        claims.values().all(|claim| claim.phase.is_over()
            || ledger.day < Ledger::due(claim)
            || is(claim, &[Phase::Offered, Phase::Funding])),
        "{line}"
    );
}

fn settlement_input(n: usize, event: &str, short: usize) -> String {
    let mut text = format!("deposit ann {}\ndeposit bob {}\n", 10 * n, 40 * n);
    if short != 0 {
        text += &format!("grant ann {}\n", short * 10);
    }
    for i in 0..n {
        text += &format!("offer c{i} ann 10 bob\n");
        if event == "day" {
            text += &format!("claim c{i} bob\n");
        }
    }
    if event == "day" {
        text += &"day\n".repeat(WINDOW as usize - 1);
    }
    text
}

pub(crate) fn saved(ledger: &mut Ledger) -> (Vec<u64>, Vec<u8>) {
    ledger.settle();
    written(ledger.parts())
}

pub(crate) fn written(parts: Vec<&mut dyn lines::Part>) -> (Vec<u64>, Vec<u8>) {
    let name = format!("deals-saved-{}-{:?}", std::process::id(), std::thread::current().id());
    let path = std::env::temp_dir().join(name);
    let mut file = std::fs::File::options().read(true).write(true).create_new(true).open(&path).unwrap();
    std::fs::remove_file(path).unwrap();
    let mut at = 0;
    let ends = parts.into_iter().map(|part| {
        at = part.save(&file, at, false).unwrap();
        at
    });
    let (ends, mut bytes) = (ends.collect(), Vec::new());
    std::io::Read::read_to_end(&mut file, &mut bytes).unwrap();
    (ends, bytes)
}

pub(crate) fn fail_everywhere(ledger: &mut Ledger, line: &str, step: usize, look: bool) -> u64 {
    use crate::ledger::FAIL_ARCHIVE;
    let before = look.then(|| saved(ledger));
    for failures in 0.. {
        FAIL_ARCHIVE.set(1 + failures * step);
        let result = ledger.add(0, line);
        if FAIL_ARCHIVE.replace(0) != 0 {
            result.unwrap();
            return failures as u64;
        }
        assert_eq!(result.unwrap_err(), "injected archive error");
        assert!(before.as_ref().is_none_or(|before| *before == saved(ledger)), "{line} {failures}");
    }
    unreachable!()
}

#[test]
#[ignore = "a measurement"]
fn settling() {
    let cases = ["day.1", "day.1000", "day.10000", "season.0", "season.50", "season.100"].map(String::from);
    crate::weigh::alone("tests::settling", &cases, |case| {
        use crate::ledger::FAIL_ARCHIVE;
        use crate::weigh::{cost, peak};
        let (event, size) = case.split_once('.').unwrap();
        let size: usize = size.parse().unwrap();
        let (n, short, ends) = if event == "day" { (size, 0, size) } else { (10_000, size * 100, size * 100) };
        let text = settlement_input(n, event, short);
        let mut ledger = run(&text);
        let before = peak();
        let mut row = Vec::new();
        cost(&mut row, ["settle", "settle.work"], || add(&mut ledger, event).unwrap());
        row.extend([("rss", peak(), "MB"), ("rss.added", peak() - before, "MB")]);
        if ends > 0 {
            let mut failed = run(&text);
            let mut fail = |ledger: &mut Ledger, names| {
                FAIL_ARCHIVE.set(ends);
                cost(&mut row, names, || assert!(ledger.add(0, event).is_err()));
            };
            fail(&mut failed, ["fail", "fail.work"]);
            // The first one also fetches code that nothing ran before.
            (0..20_000).step_by(ends).for_each(|_| {
                FAIL_ARCHIVE.set(ends);
                failed.add(0, event).unwrap_err();
            });
            fail(&mut failed, ["fail.again", "fail.again.work"]);
            cost(&mut row, ["retry", "retry.work"], || add(&mut failed, event).unwrap());
            assert_eq!(saved(&mut failed), saved(&mut ledger));
            let folder = std::env::temp_dir().join(format!("deals-settling-{}", std::process::id()));
            std::fs::create_dir(&folder).unwrap();
            let file = folder.join("market.deals").display().to_string();
            std::fs::write(&file, &text).unwrap();
            let mut store = Store::<Ledger>::with_keys(&file, folder.join("keys"));
            store.read().unwrap();
            FAIL_ARCHIVE.set(ends);
            store.add(event).unwrap_err();
            let mut fresh = Store::<Ledger>::with_keys(&file, folder.join("keys"));
            cost(&mut row, ["reopen", "reopen.work"], || _ = fresh.add(event).unwrap());
            std::fs::remove_dir_all(folder).unwrap();
        }
        row
    });
}

fn batch_input(n: usize, event: &str, share: usize) -> String {
    let long = "a".repeat(40);
    let mut text = format!("deposit ann {0}\ndeposit {long} {0}\ndeposit bob {0}\n", 40 * n + 1);
    if event == "season" {
        text += &format!("grant ann {}\n", 10 * n + 1);
    }
    let proof = sha(b"content");
    for i in 0..n {
        let marked = i % 100 < share;
        if event == "day" {
            let payer = if marked { &long } else { "ann" };
            text += &format!("offer c{i} {payer} 10 bob\nclaim c{i} bob\n");
        } else if marked {
            text += &format!("offer c{i} ann 10 bob sha256-{proof}\n");
        } else {
            text += &format!("offer c{i} ann 10 bob\n");
        }
    }
    if event == "day" {
        text += &"day\n".repeat(WINDOW as usize - 1);
    }
    text
}

#[test]
#[ignore = "a measurement"]
fn batch_settlement_cost() {
    let cases: Vec<String> = ["day", "season"]
        .into_iter()
        .flat_map(|event| [0, 1, 10_000, 100_000].map(move |n| (event, n)))
        .flat_map(|(event, n)| [0, 10, 100].map(move |share| format!("{event}.{n}.{share}")))
        .collect();
    crate::weigh::alone("tests::batch_settlement_cost", &cases, |case| {
        use crate::ledger::FAIL_ARCHIVE;
        use crate::weigh::{cost, heap, peak};
        let words: Vec<&str> = case.split('.').collect();
        let (event, n, share): (_, usize, usize) = (words[0], words[1].parse().unwrap(), words[2].parse().unwrap());
        let text = batch_input(n, event, share);
        let built = || {
            let mut market = ledger();
            text.lines().for_each(|line| market.add(0, line).unwrap_or_else(|e| panic!("{line}: {e}")));
            market.settle();
            market
        };
        let mut market = built();
        let before = peak();
        let mut row = Vec::with_capacity(8);
        let ((), [_, _, allocations]) =
            heap(|| cost(&mut row, ["settle", "settle.work"], || market.add(0, event).unwrap()));
        let after = peak();
        market.settle();
        let done = saved(&mut market);
        if n > 0 {
            let mut failed = built();
            let untouched = saved(&mut failed);
            FAIL_ARCHIVE.set(n);
            assert!(failed.add(0, event).is_err());
            assert_eq!(saved(&mut failed), untouched);
            add(&mut failed, event).unwrap();
            assert_eq!(saved(&mut failed), done);
        }
        let folder = std::env::temp_dir().join(format!("deals-batch-{}", std::process::id()));
        std::fs::create_dir(&folder).unwrap();
        let file = folder.join("market.deals").display().to_string();
        std::fs::write(&file, &text).unwrap();
        let open = || Store::<Ledger>::with_keys(&file, folder.join("keys")).with_cache(folder.join("cache"));
        let mut writer = open();
        writer.add(event).unwrap();
        let same = |left: &Ledger| {
            assert_eq!(all(left.places()), all(market.places()));
            assert_eq!(ask(left, "audit", ""), ask(&market, "audit", ""));
            assert!(left.finished().eq(market.finished()));
        };
        same(writer.read().unwrap());
        same(open().read().unwrap());
        std::fs::remove_dir_all(folder).unwrap();
        let digest = u64::from_str_radix(&sha(&done.1)[..12], 16).unwrap();
        row.extend([
            ("allocations", allocations as f64, "allocations"),
            ("rss", after, "MB"),
            ("rss.added", after - before, "MB"),
            ("saved", digest as f64, "digest"),
        ]);
        row
    });
}
