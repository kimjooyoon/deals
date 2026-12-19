//! Rules in words that decide instead of a judge, such as `starts # Report; has Revenue; each words <= 12`.
//!
//! All rules have to hold, with `;` between them. They say what can be counted or found, and nothing about whether the
//! content is any good: whoever pays for `has Revenue` gets a text with that word in it.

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

/// Does this content keep all of them?
pub fn accept(rules: &str, content: &str) -> Result<bool, String> {
    rules.split(';').try_fold(true, |all, rule| Ok(all && holds(rule, content)?))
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
