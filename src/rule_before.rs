//! Rules judged as they were when ledgers began, each read again for every text and line. Its verdicts and errors stay.
use lines::dice::{Dice, rounds};

use super::{READ, RULES, Rules, Work, is_unseen};

fn check(rules: &str) -> Result<(), String> {
    if rules.chars().any(|c| c.is_control() || matches!(c, '\u{2028}' | '\u{2029}')) {
        return Err("rules are one line".into());
    }
    rules.split(';').try_for_each(|rule| holds(rule, "").map(|_| ()))
}

fn accept(rules: &str, content: &str) -> Result<bool, String> {
    rules.split(';').try_fold(!content.chars().all(is_unseen), |all, rule| Ok(all && holds(rule, content)?))
}

fn holds(rule: &str, content: &str) -> Result<bool, String> {
    let wrong = || format!("`{}` isn't a rule: {RULES}", rule.trim());
    let rule = rule.trim();
    let (what, rest) = rule.split_at(rule.find([' ', '<', '>', '=']).ok_or_else(wrong)?);
    let is_count = ["bytes", "words", "lines"].contains(&what);
    if !is_count && !rest.starts_with(' ') {
        return Err(wrong());
    }
    let rest = rest.trim();
    let count = |count: usize| {
        let (how, number) = rest.split_at(rest.find(|c| !"<>=".contains(c)).ok_or_else(wrong)?);
        let number: u64 = number.trim().parse().map_err(|_| wrong())?;
        let count = count as u64;
        match how {
            ">=" => Ok(count >= number),
            "<=" => Ok(count <= number),
            "=" => Ok(count == number),
            _ => Err(wrong()),
        }
    };
    match what {
        _ if rest.is_empty() => Err(wrong()),
        "has" => Ok(content.contains(rest)),
        "lacks" => Ok(!content.contains(rest)),
        "starts" => Ok(content.starts_with(rest)),
        "ends" => Ok(content.trim_end().ends_with(rest)),
        "bytes" => count(content.len()),
        "words" => count(content.split_whitespace().count()),
        "lines" => count(content.lines().count()),
        "each" if rest.starts_with("each ") => Err(wrong()),
        "each" => {
            holds(rest, "")?;
            content.lines().try_fold(true, |all, line| Ok(all && holds(rest, line)?))
        }
        _ => Err(wrong()),
    }
}

const KINDS: [&str; 7] = ["has", "lacks", "starts", "ends", "bytes", "words", "lines"];
const SIGNS: [&str; 3] = [">=", "<=", "="];
const NUMBERS: [&str; 10] = ["0", "1", "2", "3", "5", "9", "+4", "007", "18446744073709551615", "18446744073709551616"];
const TEXTS: [&str; 8] = ["a", "b", "ab", "aab", "a b", "비", "\u{200b}", "="];
const SPACES: [&str; 5] = ["", "", " ", "  ", "\u{3000}"];
const WRONG: [&str; 13] = [
    "each",
    "each each",
    "each  each has a",
    "has",
    "==",
    "<",
    ">=-1",
    "Has a",
    "eachhas a",
    "",
    "=>",
    "\t",
    "\u{2028}",
];
const PARTS: [&str; 14] =
    ["a", "b", "ab", "aab", " ", "비", "\u{200b}", "=", "\n", "\n", "\r\n", "\r", "\u{3000}", "\u{85}"];

fn one<'a>(dice: &mut Dice, from: &[&'a str]) -> &'a str {
    from[dice.roll(from.len() as u64) as usize]
}

/// One rule: often a right one, else with a part that is missing, doubled or another.
fn rule(dice: &mut Dice) -> String {
    let kind = one(dice, &KINDS);
    let is_count = ["bytes", "words", "lines"].contains(&kind) != (dice.roll(20) == 0);
    let end = if is_count {
        [one(dice, &SPACES), one(dice, &SIGNS), one(dice, &SPACES), one(dice, &NUMBERS)].concat()
    } else {
        [if dice.roll(20) == 0 { "" } else { " " }, one(dice, &SPACES), one(dice, &TEXTS)].concat()
    };
    let each = if dice.roll(3) == 0 { ["each ", "each  ", "each\u{3000}"][dice.roll(5).min(2) as usize] } else { "" };
    let mut rule = [one(dice, &SPACES), each, kind, &end, one(dice, &SPACES)].concat();
    if dice.roll(12) == 0 {
        let at = rule.char_indices().map(|(at, _)| at).nth(dice.roll(rule.chars().count() as u64) as usize).unwrap();
        rule.insert_str(at, one(dice, &WRONG));
    }
    rule
}

#[test]
fn rules_read_once_judge_as_rules_read_for_each_line() {
    let [right, wrong, broken, late] = rounds(4000, |_, dice| {
        let mut seen = [0; 4];
        let rules = (0..=dice.roll(4)).map(|_| rule(dice)).collect::<Vec<_>>().join(";");
        assert_eq!(super::check(&rules), check(&rules), "{rules:?}");
        let read = Rules::read(&rules);
        for _ in 0..40 {
            let text: String = (0..dice.roll(9)).map(|_| one(dice, &PARTS)).collect();
            let said = accept(&rules, &text);
            assert_eq!(super::accept(&rules, &text), said, "{rules:?} on {text:?}");
            let is_right = read.as_ref().is_ok_and(|rules| rules.accept(&text));
            assert_eq!(is_right, said == Ok(true), "{rules:?} on {text:?}");
            seen[match said {
                Ok(true) => 0,
                // A broken rule after one that does not hold is not told.
                Ok(false) if read.is_err() => 3,
                Ok(false) => 1,
                Err(_) => 2,
            }] += 1;
        }
        seen
    });
    assert!([right, wrong, broken, late].iter().all(|n| *n > 5000), "{right} {wrong} {broken} {late}");
}

#[test]
fn a_rule_is_read_once_however_many_lines_and_texts_it_judges() {
    let rules = "each bytes>=0;has a";
    let reads = |work: &dyn Fn() -> bool| {
        let before = READ.get();
        assert!(work());
        READ.get() - before
    };
    for lines in [1, 4000] {
        let text = "\n".repeat(lines) + "a";
        // `each` and what it says of a line are one each.
        assert_eq!(reads(&|| super::accept(rules, &text) == Ok(true)), 3, "{lines} lines");
        let mut ledger = crate::Ledger::default();
        lines::Document::add(&mut ledger, 0, &format!("check {}", lines::to_hex(rules.as_bytes()))).unwrap();
        let proof = format!("check-{}", crate::hash(rules.as_bytes()));
        let mut texts = vec!["b"; 100];
        texts.push(&text);
        let find = ledger.draft_parts("", &texts, "").unwrap();
        assert_eq!(reads(&|| find(&proof) == Some(100)), 3, "{lines} lines, 101 texts");
        let find = ledger.draft_parts("b", &texts, "\n").unwrap();
        assert_eq!(reads(&|| find(&proof) == Some(100)), 3, "{lines} lines, 101 texts between others");
    }
}

#[test]
fn what_is_judged_for_one_request_is_bounded_and_told() {
    let mut ledger = crate::Ledger::default();
    let mut proof = |rules: &str| {
        lines::Document::add(&mut ledger, 0, &format!("check {}", lines::to_hex(rules.as_bytes()))).unwrap();
        format!("check-{}", crate::hash(rules.as_bytes()))
    };
    // Three tests of a text of 10 bytes are 30.
    let [three, one] = ["has b;lacks c;each has d", "has a"].map(&mut proof);
    let text = "aaaaaaaaaa";
    let work = Work::new(70);
    let mut judge = ledger.draft_within(text, Some(&work)).unwrap();
    // The same proof again takes nothing.
    assert_eq!([&three, &three, &one].map(|proof| judge(proof)), [Some(false), Some(false), Some(true)]);
    let again = ledger.draft_parts_within("", &["aaaaaaaaaa"], "", Some(&work)).unwrap();
    assert!(again(&three).is_none() && !work.is_spent());
    // Nothing is left, so what fits no more is not judged, and neither is anything after it.
    assert!(again(&one).is_none() && work.is_spent());
    let mut judge = ledger.draft_within("a", Some(&work)).unwrap();
    assert!(judge(&one).is_none() && !ledger.may_attempt(&one, 0, &work));
    assert_eq!(ledger.draft(text).unwrap()(&one), Some(true));
    // A hash is no rule.
    assert!(ledger.may_attempt(&format!("sha256-{}", crate::hash(b"a")), 4096, &work));
    assert_eq!([9, 10].map(|most| ledger.may_attempt(&one, 10, &Work::new(most))), [false, true]);
}

#[test]
#[ignore = "a measurement"]
fn costly_rules() {
    let most = crate::rules::PROOF_BYTES as usize;
    for (name, one, text) in [
        ("each_words", "each words>=0;", "\n"),
        ("each_bytes", "each bytes>=0;", "\n"),
        ("each_has", "each has a;", "a\n"),
        ("each_has_two", "each has ab;", "ab\n"),
        ("each_lacks", "each lacks b;", "\n"),
        ("each_starts", "each starts a;", "a\n"),
        ("words", "words>=1;", "a "),
        ("lines", "lines>=1;", "a\n"),
        ("has", "has aaab;", "a"),
        ("has_end", "has ab;", "a"),
    ] {
        let rules = one.repeat(most / one.len());
        let mut text = text.repeat((most - 4) / text.len());
        text += if name.starts_with("each_l") || name.starts_with("each_w") || name.starts_with("each_b") {
            "a"
        } else {
            "ab"
        };
        let rules = rules.trim_end_matches(';');
        let time = |judge: &dyn Fn() -> bool| {
            let us = (0..5).map(|_| crate::weigh::us(|| _ = std::hint::black_box(judge())));
            us.fold(f64::MAX, f64::min)
        };
        println!("measured {name}.before {:.0} us", time(&|| accept(rules, &text).unwrap()));
        println!("measured {name}.now {:.0} us", time(&|| super::accept(rules, &text).unwrap()));
    }
}
