//! Attacks on the ledger.

use lines::{Document, Text, Value};

use crate::ask::TOOL;
use crate::ledger::{Ledger, Phase, Place, Purse, fee};
use crate::rules::{BOND_MULTIPLE, WINDOW};

fn ledger() -> Ledger {
    Ledger::new(Text::Memory(String::new()))
}

fn run(text: &str) -> Ledger {
    let mut ledger = ledger();
    text.lines().for_each(|line| ledger.add(0, line.trim()).unwrap_or_else(|e| panic!("{line}: {e}")));
    ledger
}

fn refused(ledger: &Ledger, line: &str) {
    assert!(ledger.check(line).is_err(), "{line}");
}

fn has(ledger: &Ledger, who: &str) -> (u64, u64) {
    let purse = ledger.purse(&Place::Person(who.into()));
    (purse.free, purse.earned)
}

fn ask(ledger: &Ledger, name: &str, argument: &str) -> Value {
    (TOOL.questions.iter().find(|question| question.name == name).unwrap().answer)(ledger, argument).unwrap()
}

/// A small random number generator, so that a failure can be repeated.
struct Dice(u64);

impl Dice {
    fn roll(&mut self, sides: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) % sides
    }
}

#[test]
fn no_order_of_events_makes_tokens_or_pays_early() {
    let mut dice = Dice(11);
    let (mut paid, mut refuted, mut ended) = (0, 0, 0);
    for _ in 0..6_000 {
        let mut ledger = ledger();
        // The day on which each claim was last made or cleared, kept apart from the ledger's own.
        let (mut started, mut today) = ([0; 200], 0);
        for _ in 0..120 {
            let (a, b, n) = (dice.roll(5), dice.roll(5), 1 + dice.roll(60));
            // (names are used once, so later claims need new ones)
            let c = ledger.claims.len() as u64 + 1 - dice.roll(4).min(ledger.claims.len() as u64);
            let line = match dice.roll(17) {
                0 => format!("grant u{a} {}", n * 5),
                1 => format!("deposit u{a} {}", n * 5),
                2 | 3 => format!("pay u{a} u{b} {n}"),
                4 => format!("withdraw u{a} {n}"),
                5 => format!("offer c{c} u{b} {}", 1 + n / 4),
                6 => format!("claim c{c} u{a}"),
                7 => format!("dispute c{c} u{a}"),
                8 => format!("clear c{c} u{a}"),
                9 => format!("refute c{c} u{a}"),
                10 | 11 => format!("settle c{c}"),
                12 if dice.roll(4) == 0 => "season".into(),
                13 if dice.roll(4) == 0 => format!("cancel c{c} u{b}"),
                _ => "day".into(),
            };
            let (places, claims) = (ledger.places.clone(), ledger.claims.clone());
            if ledger.add(0, &line).is_err() {
                // What is refused changes nothing.
                assert!(ledger.places == places && ledger.claims == claims, "{line}");
                continue;
            }
            match line.split(' ').next().unwrap() {
                "claim" | "clear" => started[c as usize] = today,
                "day" => today += 1,
                "settle" => {
                    assert!(today >= started[c as usize] + WINDOW, "{line}");
                    paid += 1;
                }
                "refute" => refuted += 1,
                "season" => {
                    assert!(ledger.places.iter().all(|(place, p)| *place == Place::Expired || p.free == 0));
                    ended += 1;
                }
                _ => {}
            }
            // Free tokens and the others add up apart, so none of one kind turned into the other.
            let sum = |part: fn(&Purse) -> u64| ledger.places.values().map(part).sum::<u64>();
            assert_eq!(sum(|p| p.free), ledger.issued.free, "{line}");
            assert_eq!(sum(|p| p.earned), ledger.issued.earned, "{line}");
            assert_eq!(ledger.purse(&Place::Withdrawn).free, 0);
            for (id, claim) in &ledger.claims {
                let held =
                    ledger.purse(&Place::Reward(id.clone())).sum() + ledger.purse(&Place::Bond(id.clone())).sum();
                assert!(held == 0 || [Phase::Offered, Phase::Open, Phase::Disputed].contains(&claim.phase), "{line}");
            }
        }
        assert_eq!(ask(&ledger, "audit", "")["adds_up"], true);
    }
    assert!(paid > 500 && refuted > 500 && ended > 500, "{paid} {refuted} {ended}");
}

#[test]
fn free_tokens_cant_be_cashed_out() {
    let mut ledger = run("grant ann 1000\npay ann bob 1000\npay bob ann 900\npay ann bob 855");
    refused(&ledger, "withdraw ann 1");
    refused(&ledger, "withdraw bob 1");
    // Neither through a claim, whoever wins it.
    let days = "day\n".repeat(WINDOW as usize);
    for end in [format!("{days}settle c"), "dispute c bob\nrefute c carl".into()] {
        ledger = run(&format!("grant ann 1000\ngrant bob 1000\noffer c bob 100\nclaim c ann\n{end}"));
        refused(&ledger, "withdraw ann 1");
        refused(&ledger, "withdraw bob 1");
    }
}

#[test]
fn free_tokens_cant_be_saved_from_the_end_of_the_season() {
    let ledger =
        run("grant ann 1000\ngrant bob 100\noffer c bob 100\nclaim c ann\nseason\ndispute c bob\nrefute c carl");
    assert_eq!((has(&ledger, "ann"), has(&ledger, "bob")), ((0, 0), (0, 0)));
}

#[test]
fn no_way_around_the_fee() {
    // In small parts.
    let parts = run(&format!("deposit ann 1900\n{}", "pay ann bob 19\n".repeat(100)));
    assert!(has(&parts, "bob").1 <= 1900 - fee(1900));
    refused(&parts, "pay ann bob 1");
    // As a claim, paid or refuted.
    let days = "day\n".repeat(WINDOW as usize);
    let paid = run(&format!("deposit ann 400\ndeposit bob 100\noffer c bob 100\nclaim c ann\n{days}settle c"));
    assert_eq!((has(&paid, "ann"), has(&paid, "bob")), ((0, 495), (0, 0)));
    let refuted = run("deposit ann 400\ndeposit bob 100\noffer c bob 100\nclaim c ann\ndispute c bob\nrefute c carl");
    assert_eq!((has(&refuted, "ann"), has(&refuted, "bob")), ((0, 0), (0, 480)));
}

#[test]
fn a_claim_takes_its_course() {
    let ledger = run("deposit ann 500\ndeposit bob 500\noffer c bob 100\nclaim c ann");
    assert_eq!((has(&ledger, "ann").1, has(&ledger, "bob").1), (500 - 100 * BOND_MULTIPLE, 400));
    for line in [
        "settle c",
        "clear c carl",
        "refute c carl",
        "dispute c ann",
        "claim c dan",
        "cancel c bob",
        "offer c bob 5",
        "offer d bob 1",
        "offer d bob 401",
    ] {
        refused(&ledger, line);
    }
    let ledger = run("deposit ann 500\ndeposit bob 500\noffer c bob 100\nclaim c ann\ndispute c dan");
    for judge in ["ann", "bob", "dan"] {
        refused(&ledger, &format!("clear c {judge}"));
        refused(&ledger, &format!("refute c {judge}"));
    }
    refused(&ledger, "settle c");
    let late = "day\n".repeat(WINDOW as usize);
    let ledger = run(&format!(
        "deposit ann 500\ndeposit bob 500\noffer c bob 100\nclaim c ann\n{late}dispute c dan\nclear c carl"
    ));
    refused(&ledger, "settle c");
    assert_eq!(ask(&ledger, "due", ""), Value::Array(vec![]));
}

#[test]
fn nobody_is_made_to_pay() {
    let mut ledger = run("deposit ann 500\ndeposit bob 500\noffer c bob 100");
    for line in ["claim c bob", "claim d ann", "cancel c ann", "settle c", "dispute c dan", "refute c dan"] {
        refused(&ledger, line);
    }
    ledger.add(0, "cancel c bob").unwrap();
    assert_eq!((has(&ledger, "ann"), has(&ledger, "bob")), ((0, 500), (0, 500)));
    refused(&ledger, "claim c ann");
}

#[test]
fn wrong_lines_are_refused() {
    let ledger = run("# a comment\n\ndeposit ann 100 # another");
    for line in [
        "steal ann 5",
        "grant ann",
        "grant ann 0",
        "grant ann -1",
        "grant ann 1.5",
        "grant ann 99999999999999999999999",
        "grant a/b 5",
        "pay ann ann 5",
        "pay ann bob 101",
        "pay bob ann 5",
        "withdraw ann 101",
        "settle x",
        "day 5",
    ] {
        refused(&ledger, line);
    }
}
