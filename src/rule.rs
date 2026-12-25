#[cfg(test)]
#[path = "rule_before.rs"]
mod before;

use std::cell::{Cell, OnceCell};
use std::ops::RangeInclusive;

pub const RULES: &str =
    "has TEXT, lacks TEXT, starts TEXT, ends TEXT, bytes|words|lines >=|<=|= N, or each RULE for every line";

pub fn check(rules: &str) -> Result<(), String> {
    if rules.chars().any(|c| c.is_control() || matches!(c, '\u{2028}' | '\u{2029}')) {
        return Err("rules are one line".into());
    }
    rules.split(';').try_for_each(|rule| Rule::read(rule).map(|_| ()))
}

pub fn accept(rules: &str, content: &str) -> Result<bool, String> {
    // A rule after one that does not hold is not even read.
    let text = Judged::new(content);
    rules.split(';').try_fold(text.is_seen(), |all, rule| Ok(all && Rule::read(rule)?.holds(&text)))
}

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

/// A text whose lines are found once, for all rules that ask for each.
struct Judged<'a> {
    content: &'a str,
    lines: OnceCell<Vec<&'a str>>,
}

impl<'a> Judged<'a> {
    fn new(content: &'a str) -> Self {
        Self { content, lines: OnceCell::new() }
    }

    fn is_seen(&self) -> bool {
        !self.content.chars().all(is_unseen)
    }

    fn lines(&self) -> &[&'a str] {
        self.lines.get_or_init(|| self.content.lines().collect())
    }
}

/// How much more may be judged for one who asks: a rule on a text takes as much as the text has bytes, and a
/// program all steps that it may make.
pub struct Work(Cell<Option<u64>>);

impl Work {
    pub fn new(most: u64) -> Self {
        Self(Cell::new(Some(most)))
    }

    /// Whether something was not judged for want of it. Nothing is judged after that either.
    pub fn is_spent(&self) -> bool {
        self.0.get().is_none()
    }

    pub(crate) fn take(&self, rules: usize, bytes: usize) -> bool {
        self.0.set(self.0.get().and_then(|left| left.checked_sub(rules as u64 * bytes as u64)));
        !self.is_spent()
    }
}

/// Rules read once, for any number of texts.
pub struct Rules<'a>(Vec<Rule<'a>>);

impl<'a> Rules<'a> {
    pub fn read(rules: &'a str) -> Result<Self, String> {
        rules.split(';').map(Rule::read).collect::<Result<_, _>>().map(Self)
    }

    pub fn count(&self) -> usize {
        self.0.len()
    }

    pub fn accept(&self, content: &str) -> bool {
        let text = Judged::new(content);
        text.is_seen() && self.0.iter().all(|rule| rule.holds(&text))
    }
}

/// One rule that was read, so that a test of a line reads none of it again.
struct Rule<'a> {
    is_each: bool,
    test: Test<'a>,
}

enum Test<'a> {
    Has(&'a str),
    Lacks(&'a str),
    Starts(&'a str),
    Ends(&'a str),
    Count(fn(&str) -> usize, RangeInclusive<u64>),
}

impl<'a> Rule<'a> {
    fn read(rule: &'a str) -> Result<Self, String> {
        #[cfg(test)]
        READ.set(READ.get() + 1);
        let rule = rule.trim();
        let wrong = || format!("`{rule}` isn't a rule: {RULES}");
        let (what, rest) = rule.split_at(rule.find([' ', '<', '>', '=']).ok_or_else(wrong)?);
        let count: Option<fn(&str) -> usize> = match what {
            "bytes" => Some(str::len),
            "words" => Some(|content| content.split_whitespace().count()),
            "lines" => Some(|content| content.lines().count()),
            _ => None,
        };
        if count.is_none() && !rest.starts_with(' ') {
            return Err(wrong());
        }
        let rest = rest.trim();
        let test = match (what, count) {
            _ if rest.is_empty() => return Err(wrong()),
            (_, Some(count)) => {
                let (how, number) = rest.split_at(rest.find(|c| !"<>=".contains(c)).ok_or_else(wrong)?);
                let number: u64 = number.trim().parse().map_err(|_| wrong())?;
                let range = match how {
                    ">=" => number..=u64::MAX,
                    "<=" => 0..=number,
                    "=" => number..=number,
                    _ => return Err(wrong()),
                };
                Test::Count(count, range)
            }
            ("has", _) => Test::Has(rest),
            ("lacks", _) => Test::Lacks(rest),
            ("starts", _) => Test::Starts(rest),
            ("ends", _) => Test::Ends(rest),
            ("each", _) if !rest.starts_with("each ") => {
                return Ok(Self { is_each: true, test: Self::read(rest)?.test });
            }
            _ => return Err(wrong()),
        };
        Ok(Self { is_each: false, test })
    }

    fn holds(&self, text: &Judged) -> bool {
        if self.is_each { text.lines().iter().all(|line| self.test.holds(line)) } else { self.test.holds(text.content) }
    }
}

impl Test<'_> {
    fn holds(&self, content: &str) -> bool {
        match self {
            Self::Has(text) => content.contains(text),
            Self::Lacks(text) => !content.contains(text),
            Self::Starts(text) => content.starts_with(text),
            Self::Ends(text) => content.trim_end().ends_with(text),
            Self::Count(count, range) => range.contains(&(count(content) as u64)),
        }
    }
}

#[cfg(test)]
thread_local!(pub static READ: std::cell::Cell<usize> = const { std::cell::Cell::new(0) });
