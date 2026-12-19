//! The questions that people and agents can ask.

use std::cmp::Reverse;
use std::ops::{Bound, Range};

use lines::{Question, Tool, Value, json};

use crate::ledger::{Claim, EVENTS, Ledger, Phase, Place, Purse, bond, fee};
use lines::Document;

/// How many claims or events an answer shows.
const SHOWN: usize = 50;

pub const TOOL: Tool<Ledger> = Tool {
    name: "deals",
    statement: EVENTS,
    questions: &[
        Question {
            name: "try",
            argument: Some("name hex"),
            help: "whether `prove` would take this content for an offer of a hash; nobody else gets to see it",
            answer: |ledger, argument| {
                let (id, content) = argument.split_once(' ').ok_or("try needs a name and the content")?;
                Ok(if ledger.attempt(id, content.trim())? { "right" } else { "wrong" }.into())
            },
        },
        Question {
            name: "balance",
            argument: Some("who"),
            help: "what somebody has, what they can withdraw, and what their claims hold; `balance WHO NAME` goes on after that claim",
            answer: balance,
        },
        Question {
            name: "claim",
            argument: Some("name"),
            help: "a claim, its phase, and when it can be settled",
            answer: claim,
        },
        Question {
            name: "offers",
            argument: None,
            help: "the rewards that nobody has claimed yet; `offers NAME` goes on after that one",
            answer: |ledger, after| Ok(list(ledger, "offers", after, |claim| claim.phase == Phase::Offered)),
        },
        Question {
            name: "due",
            argument: None,
            help: "the claims that can be settled or lapse now; `due NAME` goes on after that one",
            answer: due,
        },
        Question {
            name: "disputes",
            argument: None,
            help: "the claims that wait for a judge; `disputes NAME` goes on after that one",
            answer: |ledger, after| Ok(list(ledger, "disputes", after, |claim| claim.phase == Phase::Disputed)),
        },
        Question {
            name: "todo",
            argument: Some("who"),
            help: "the events that somebody can add now to earn, to keep or to decide something; their own claims first, then what pays most",
            answer: |ledger, who| {
                let events = todo(ledger, who);
                let more = events.len().saturating_sub(SHOWN);
                let shown = events.into_iter().take(SHOWN).map(|(event, why)| json!({"do": event, "why": why}));
                Ok(shown.chain((more > 0).then(|| json!({"more": more}))).collect())
            },
        },
        Question {
            name: "records",
            argument: Some("who"),
            help: "what somebody bought, as evidence and complaints to `add` to a document of `needs`; WHO DAY for what ended since a day",
            answer: records,
        },
        Question { name: "audit", argument: None, help: "where all tokens are, and if they add up", answer: audit },
    ],
};

fn show(purse: Purse) -> Value {
    json!({"free": purse.free, "earned": purse.earned})
}

fn show_claim(ledger: &Ledger, id: &str, claim: &Claim) -> Value {
    json!({
        "claim": id, "by": claim.by, "payer": claim.payer, "phase": format!("{:?}", claim.phase).to_lowercase(),
        "due_on_day": matches!(claim.phase, Phase::Open | Phase::Disputed).then(|| Ledger::due(claim)), "today": ledger.day,
        "reward": show(ledger.purse(&Place::Reward(id.into()))), "bond": show(ledger.purse(&Place::Bond(id.into()))),
        "stake": show(ledger.purse(&Place::Stake(id.into()))),
    })
}

fn list(ledger: &Ledger, question: &str, after: &str, wanted: impl Fn(&Claim) -> bool) -> Value {
    let rest = ledger.open.range::<str, _>((Bound::Excluded(after), Bound::Unbounded));
    let rest: Vec<_> = rest.filter(|(_, claim)| wanted(claim)).collect();
    let shown = &rest[..rest.len().min(SHOWN)];
    let more = shown.last().filter(|_| rest.len() > SHOWN);
    let more = more.map(|(id, _)| json!({"more": rest.len() - SHOWN, "ask": format!("{question} {id}")}));
    shown.iter().map(|(id, claim)| show_claim(ledger, id, claim)).chain(more).collect()
}

fn balance(ledger: &Ledger, argument: &str) -> Result<Value, String> {
    let (who, after) = argument.split_once(' ').unwrap_or((argument, ""));
    let purse = ledger.purse(&Place::Person(who.into()));
    let held = list(ledger, &format!("balance {who}"), after.trim(), |claim| claim.by == who || claim.payer == who);
    Ok(json!({"who": who, "free": purse.free, "earned": purse.earned, "can_withdraw": purse.earned, "held": held}))
}

fn claim(ledger: &Ledger, id: &str) -> Result<Value, String> {
    let claim = ledger.find(id).ok_or(format!("there is no claim {id}"))?;
    Ok(show_claim(ledger, id, &claim))
}

/// Each of these events can be added as the document is now. What is about their own claims comes first, and then what
/// pays most: so whoever wants to hide offers behind others has to set aside more for each of those.
pub fn todo(ledger: &Ledger, who: &str) -> Vec<(String, String)> {
    let mut events = Vec::new();
    let judges = ledger.judges.contains(who);
    for (id, claim) in &ledger.open {
        let has_part = [&claim.by, &claim.payer, &claim.disputed_by].contains(&&who.to_string());
        let (reward, due) = (ledger.purse(&Place::Reward(id.clone())).sum(), Ledger::due(claim));
        let rank = (claim.phase == Phase::Offered || !has_part, Reverse(reward));
        let mut add = |event: &str, who: &str, why: String| {
            events.push((rank, format!("{event} {id} {who}").trim_end().to_string(), why));
        };
        match claim.phase {
            Phase::Offered if claim.payer != who => {
                add("claim", who, format!("pays {}, needs a bond of {}", reward - fee(reward), bond(claim.amount)));
            }
            Phase::Offered if !claim.by.is_empty() && ledger.day > claim.since => {
                add("cancel", who, format!("{} hasn't taken it since day {}", claim.by, claim.since));
            }
            Phase::Open if has_part && due <= ledger.day => add("settle", "", format!("pays {}", claim.by)),
            Phase::Open if claim.payer == who => {
                add(
                    "dispute",
                    who,
                    format!("only if it isn't done, before day {due}; needs a stake of {}", claim.amount),
                );
            }
            Phase::Disputed if has_part && due <= ledger.day => add("lapse", "", "nobody judged".into()),
            Phase::Disputed if judges && !has_part => {
                add("clear", who, format!("if {} is right", claim.by));
                add("refute", who, format!("if {} is right", claim.disputed_by));
            }
            _ => {}
        }
    }
    events.sort_by_key(|(rank, ..)| *rank);
    let events = events.into_iter().map(|(_, event, why)| (event, why));
    events.filter(|(event, _)| ledger.check(event).is_ok()).collect()
}

fn due(ledger: &Ledger, after: &str) -> Result<Value, String> {
    Ok(list(ledger, "due", after, |claim| {
        matches!(claim.phase, Phase::Open | Phase::Disputed) && Ledger::due(claim) <= ledger.day
    }))
}

/// Only days that are over count, so that asking from the day in the first line on gives each record once.
fn records(ledger: &Ledger, argument: &str) -> Result<Value, String> {
    let (who, since) = argument.split_once(' ').unwrap_or((argument, "0"));
    let since: u64 = since.trim().parse().map_err(|_| format!("{since} isn't a day"))?;
    let mut lines = vec![format!("# the next time, ask for `records {who} {}`", ledger.day)];
    lines.extend(ended(ledger, who, since..ledger.day).into_iter().map(|(_, line)| line));
    Ok(lines.join("\n").into())
}

/// What came of somebody's purchases in these days: the names of the claims, and statements for `needs`.
pub fn ended(ledger: &Ledger, who: &str, days: Range<u64>) -> Vec<(String, String)> {
    let mut lines = Vec::new();
    let bought = ledger.bought(who).filter(|(_, claim)| days.contains(&claim.since));
    for (id, claim) in bought {
        // (an order of `needs` calls its offers NEED.PRODUCT)
        let Some((_, product)) = id.rsplit_once('.') else { continue };
        match claim.phase {
            Phase::Paid if claim.amount > 0 => lines.push((
                id.clone(),
                format!(
                    "evidence {id}.paid by {who} about {product} level=purchased \"Paid {} on day {}\"",
                    claim.amount, claim.since
                ),
            )),
            Phase::Refuted => {
                lines.push((
                    id.clone(),
                    format!("complaint {id}.refuted by {who} about {product} \"A judge found that it wasn't done\""),
                ));
            }
            Phase::Ignored => lines.push((
                id.clone(),
                format!("complaint {id}.ignored by {who} about {product} \"Offered, and not taken for days\""),
            )),
            _ => {}
        }
    }
    lines.sort();
    lines
}

fn audit(ledger: &Ledger, _: &str) -> Result<Value, String> {
    let mut sums = [("people", 0), ("held", 0), ("fees", 0), ("expired", 0), ("withdrawn", 0)];
    for (place, purse) in &ledger.places {
        let kind = match place {
            Place::Person(_) => 0,
            Place::Reward(_) | Place::Bond(_) | Place::Stake(_) => 1,
            Place::Fees => 2,
            Place::Expired => 3,
            Place::Withdrawn => 4,
        };
        sums[kind].1 += purse.sum();
    }
    let adds_up = sums.iter().map(|(_, sum)| sum).sum::<u64>() == ledger.issued.sum();
    let places: Value = sums.into_iter().map(|(kind, sum)| (kind.to_string(), json!(sum))).collect();
    Ok(json!({"issued": show(ledger.issued), "places": places, "adds_up": adds_up}))
}
