//! Rules in words that decide instead of a judge, such as `starts # Report; has Revenue; each words <= 12`.
//!
//! All rules have to hold, with `;` between them. They say what can be counted or found, and nothing about whether the
//! content is any good: whoever pays for `has Revenue` gets a text with that word in it.

use std::ops::RangeInclusive;

/// What can be written.
pub const RULES: &str =
    "has TEXT, lacks TEXT, starts TEXT, ends TEXT, bytes|words|lines >=|<=|= N, or each RULE for every line";

/// Are these rules? Strangers read them in the answers to their questions, so they are one line of plain text.
pub fn check(rules: &str) -> Result<(), String> {
    if rules.chars().any(|c| c.is_control() || matches!(c, '\u{2028}' | '\u{2029}')) {
        return Err("rules are one line".into());
    }
    rules.split(';').try_for_each(|rule| holds(rule, "").map(|_| ()))
}

/// Does this content keep all of them? Nothing to see keeps none, or `words <= 20` would pay for a space.
pub fn accept(rules: &str, content: &str) -> Result<bool, String> {
    rules.split(';').try_fold(!content.chars().all(is_unseen), |all, rule| Ok(all && holds(rule, content)?))
}

/// What Unicode says may be ignored, and an empty braille cell.
const UNSEEN: [RangeInclusive<u32>; 15] = [
    0xad..=0xad,
    0x34f..=0x34f,
    0x61c..=0x61c,
    0x115f..=0x1160,
    0x17b4..=0x17b5,
    0x180b..=0x180f,
    0x200b..=0x200f,
    0x202a..=0x202e,
    0x2060..=0x206f,
    0x2800..=0x2800,
    0x3164..=0x3164,
    0xfe00..=0xfe0f,
    0xfeff..=0xfeff,
    0xffa0..=0xffa0,
    0xe0000..=0xe0fff,
];

fn is_unseen(c: char) -> bool {
    UNSEEN.iter().any(|unseen| unseen.contains(&(c as u32))) || c.is_whitespace() || c.is_control()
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
        let number: usize = number.trim().parse().map_err(|_| wrong())?;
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
        // (once for a rule, or a short one could take long)
        "each" if rest.starts_with("each ") => Err(wrong()),
        "each" => {
            holds(rest, "")?;
            content.lines().try_fold(true, |all, line| Ok(all && holds(rest, line)?))
        }
        _ => Err(wrong()),
    }
}
