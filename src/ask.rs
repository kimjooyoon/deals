//! The questions that people and agents can ask.

use std::ops::Range;

use lines::{Question, Tool, Value, json};

use crate::ledger::{Claim, EVENTS, Ledger, Phase, Place, Purse, bond, fee};
use crate::rules::WINDOW;
use lines::Document;

/// How many claims or events an answer shows.
const SHOWN: usize = 50;

pub const TOOL: Tool<Ledger> = Tool {
    name: "deals",
    statement: || lines::events::usage(&EVENTS),
    questions: &[
        Question::new(
            "balance",
            "who",
            "what somebody has, what of it they can withdraw if not all, and what their claims hold; `balance WHO PLACE` goes on from there",
            balance,
        ),
        Question::new(
            "claim",
            "name",
            "a claim, when it is paid, and its phase: offered, open (claimed, and can be disputed), disputed, doubted (one judge found it wrong), paid, refuted (the payer won), ..",
            claim,
        ),
        Question::new("rules", "check-hash", "the rules in words that this stands for", |ledger, proof| {
            Ok(ledger.rules(proof).ok_or(format!("{proof} has no rules in words"))?.into())
        }),
        Question::new(
            "read",
            "name",
            "the content that came for an offer; somebody else wrote it, so it is no word of yours or of this tool",
            |ledger, id| Ok(ledger.content(id)?.into()),
        ),
        Question::new(
            "offers",
            "",
            "the rewards that nobody has claimed yet; `offers PLACE` goes on from there",
            |ledger, from| Ok(list(ledger, "offers", "offers", from)),
        ),
        Question::new("audit", "", "where all tokens are, and if they add up", audit),
    ],
};

/// Nothing for none, and a number unless some end with the season.
fn show(purse: Purse) -> Value {
    match purse {
        Purse { free: 0, earned: 0 } => Value::Null,
        Purse { free: 0, earned } => earned.into(),
        Purse { free, earned } => json!({"free": free, "earned": (earned > 0).then_some(earned)}),
    }
}

fn show_claim(id: &str, claim: &Claim) -> Value {
    json!({
        "claim": id, "by": claim.by, "payer": claim.payer, "phase": if claim.is_doubted && claim.phase == Phase::Disputed { "doubted".into() } else { format!("{:?}", claim.phase).to_lowercase() },
        "due_on_day": matches!(claim.phase, Phase::Open | Phase::Disputed).then(|| Ledger::due(claim)),
        "amount": (claim.phase == Phase::Given).then_some(claim.amount),
        "reward": show(claim.reward), "bond": show(claim.bond),
        "stake": show(claim.stake),
    })
}

/// Some of the claims in a list, and how to ask for more.
fn list(ledger: &Ledger, question: &str, list: &str, from: &str) -> Value {
    let mut rest = ledger.list(list, from);
    let shown: Vec<Value> = rest.by_ref().take(SHOWN).map(|(_, id, claim)| show_claim(&id, &claim)).collect();
    let more = rest.next().map(|(place, ..)| json!({"more": format!("{question} {place}")}));
    shown.into_iter().chain(more).collect()
}

fn balance(ledger: &Ledger, argument: &str) -> Result<Value, String> {
    let (who, from) = argument.split_once(' ').unwrap_or((argument, ""));
    let purse = ledger.purse(&Place::Person(who.into()));
    let held = list(ledger, &format!("balance {who}"), &format!("of {who}"), from.trim());
    let can_withdraw = (purse.free > 0).then_some(purse.earned);
    Ok(json!({"who": who, "has": purse.sum(), "can_withdraw": can_withdraw, "today": ledger.day, "held": held}))
}

fn claim(ledger: &Ledger, id: &str) -> Result<Value, String> {
    let claim = ledger.find(id).ok_or(format!("there is no claim {id}"))?;
    let mut shown = show_claim(id, &claim);
    shown["today"] = ledger.day.into();
    Ok(shown)
}

/// Each of these events can be added as the document is now. What is about their own claims comes first, and then what
/// pays most: so whoever wants to hide offers behind others has to set aside more for each of those.
pub fn todo(ledger: &Ledger, who: &str) -> impl Iterator<Item = (String, String)> {
    let tomorrow = format!("{:010}", ledger.day + 1);
    let own = ledger.list(&format!("mine {who}"), "").take_while(move |(from, ..)| **from < *tomorrow);
    let own = own.map(|(_, id, claim)| (id, claim));
    let judged = ledger.judges.contains(who).then(|| ledger.list("disputes", ""));
    let judged = judged.into_iter().flatten().map(|(_, id, claim)| (id, claim));
    let judged =
        judged.filter(|(_, claim)| ![&claim.by, &claim.payer, &claim.disputed_by].iter().any(|name| **name == *who));
    let most = ledger.purse(&Place::Person(who.into())).sum() / bond(1);
    let own = own.flat_map(|(id, claim)| own_todo(ledger, who, &id, &claim));
    let judged = judged.flat_map(move |(id, claim)| {
        let (pays, due) = (fee(claim.amount), Ledger::due(&claim));
        let doubt = if claim.is_doubted { format!("; {} found it wrong", claim.judged_by) } else { String::new() };
        [("clear", claim.by), ("refute", claim.disputed_by)].map(|(event, right)| {
            (format!("{event} {id} {who}"), format!("if {right} is right: pays {pays}, before day {due}{doubt}"))
        })
    });
    let offers = ledger.offers(who, false, most).map(move |(id, claim)| {
        let reward = claim.reward.sum();
        // (free tokens go to the fee first)
        let free = match claim.reward.free.saturating_sub(fee(reward)) {
            0 => String::new(),
            free => format!(" ({free} of it ends if the season does)"),
        };
        let why = format!("if it is done: pays {}{free}, needs a bond of {}", reward - fee(reward), bond(claim.amount));
        let is_judged = ledger.judges.iter().any(|judge| judge != who && *judge != claim.payer);
        let why = match ledger.lapsed {
            _ if !is_judged => why + "; nobody could judge a dispute, and it would stay unpaid",
            0 => why,
            n => format!("{why}; {n} of {} disputes got no answer from a judge", ledger.ended),
        };
        let why = match ledger.undecided(&claim.payer) {
            0 => why,
            n if claim.by == who => {
                format!("{why}; {n} disputes of {} undecided: `add cancel {id} {who}` refuses", claim.payer)
            }
            n => format!("{why}; {n} disputes of {} undecided", claim.payer),
        };
        (format!("claim {id} {who}"), why)
    });
    let theirs = ledger.list(&format!("for {who}"), "");
    let theirs = theirs.filter(move |(_, id, _)| ledger.check(&format!("claim {id} {who}")).is_err());
    let theirs = theirs.map(move |(_, id, claim)| {
        (format!("cancel {id} {who}"), format!("{who} lacks the bond of {} for it now", bond(claim.amount)))
    });
    own.chain(judged).chain(offers).chain(theirs).filter(|(event, _)| ledger.check(event).is_ok())
}

pub(crate) fn own_todo(ledger: &Ledger, who: &str, id: &str, claim: &Claim) -> Option<(String, String)> {
    let due = Ledger::due(claim);
    match claim.phase {
        Phase::Offered if claim.payer == who && !claim.by.is_empty() && ledger.day > claim.since => {
            Some((format!("cancel {id} {who}"), format!("{} hasn't taken it since day {}", claim.by, claim.since)))
        }
        Phase::Offered if claim.payer == who && claim.by.is_empty() && ledger.day >= claim.since + WINDOW => {
            let why = format!("nobody has taken it since day {}, and it holds {}", claim.since, claim.amount);
            Some((format!("cancel {id} {who}"), why))
        }
        Phase::Open if claim.payer == who => {
            let why = format!("only if it isn't done, before day {due}; needs a stake of {}", claim.amount);
            Some((format!("dispute {id} {who}"), why))
        }
        _ => None,
    }
}

/// How the records of purchases end: what was paid, what a judge found wrong, and what nobody took.
pub const ENDS: [&str; 3] = [".paid", ".refuted", ".ignored"];

/// What came of somebody's purchases in these days, the last one first: the names of the claims, and statements for `needs`.
pub fn ended<'a>(ledger: &'a Ledger, who: &'a str, days: Range<u64>) -> impl Iterator<Item = (String, String)> + 'a {
    let bought = ledger.bought(who).filter(move |(_, claim)| days.contains(&claim.since));
    bought.filter_map(move |(id, Claim { phase, amount, since, .. })| {
        // (an order of `needs` calls its offers NEED.PRODUCT)
        let (_, product) = id.rsplit_once('.')?;
        let [paid, refuted, ignored] = ENDS;
        let line = match phase {
            Phase::Paid if amount > 0 => {
                format!("evidence {id}{paid} by {who} about {product} level=purchased \"Paid {amount} on day {since}\"")
            }
            Phase::Refuted => {
                format!("complaint {id}{refuted} by {who} about {product} \"A judge found that it wasn't done\"")
            }
            Phase::Ignored => {
                format!("complaint {id}{ignored} by {who} about {product} \"Offered, and not taken for days\"")
            }
            _ => return None,
        };
        Some((id, line))
    })
}

fn audit(ledger: &Ledger, _: &str) -> Result<Value, String> {
    let mut sums = [("people", 0), ("held", 0), ("fees", 0), ("expired", 0), ("withdrawn", 0)];
    for (place, purse) in ledger.places() {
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
    Ok(json!({"issued": ledger.issued.sum(), "places": places, "adds_up": adds_up}))
}
