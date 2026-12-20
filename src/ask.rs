//! The questions that people and agents can ask.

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
            |ledger, id| ledger.inspect(id).map(|(_, answer)| answer),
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
        Question::new(
            "usage",
            "payer",
            "settled jobs, gross rewards before fees and last payment day",
            |ledger, payer| Ok(ledger.usage(payer)),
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

impl Claim {
    /// The public phase, including a dispute awaiting a second judge.
    pub fn phase_name(&self) -> &'static str {
        self.phase.label(self.is_doubted)
    }
}

impl Phase {
    pub(crate) fn label(self, doubted: bool) -> &'static str {
        match self {
            Phase::Offered => "offered",
            Phase::Cancelled => "cancelled",
            Phase::Ignored => "ignored",
            Phase::Open => "open",
            Phase::Disputed if doubted => "doubted",
            Phase::Disputed => "disputed",
            Phase::Paid => "paid",
            Phase::Refuted => "refuted",
            Phase::Lapsed => "lapsed",
            Phase::Given => "given",
        }
    }
}

fn show_claim(id: &str, claim: &Claim) -> Value {
    json!({
        "claim": id, "by": claim.by, "payer": claim.payer, "phase": claim.phase_name(),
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

impl Ledger {
    /// Return the claim and its public summary together so callers can enrich it without a second lookup.
    pub fn inspect(&self, id: &str) -> Result<(Claim, Value), String> {
        let claim = self.find(id).ok_or_else(|| format!("there is no claim {id}"))?;
        let mut shown = show_claim(id, &claim);
        shown["today"] = self.day.into();
        Ok((claim, shown))
    }
}

/// Who pays or judges looks for a text, and is told if there is none.
fn silence(claim: &Claim) -> String {
    if claim.content.is_none() { format!("; {} gave no text", claim.by) } else { String::new() }
}

/// Each of these events can be added as the document is now. What is about their own claims comes first, and then what
/// pays most: so whoever wants to hide offers behind others has to set aside more for each of those.
pub fn todo(ledger: &Ledger, who: &str) -> impl Iterator<Item = (String, String)> {
    let tomorrow = format!("{:010}", ledger.day + 1);
    let own = ledger.list(&format!("mine {who}"), "").take_while(move |(from, ..)| **from < *tomorrow);
    let own = own.flat_map(|(_, id, claim)| own_todo(ledger, who, &id, &claim));
    let judged = ledger.judges.contains(who).then(|| ledger.list("disputes", ""));
    let judged = judged.into_iter().flatten();
    let judged = judged.filter(|(.., claim)| !claim.people().iter().any(|name| **name == *who));
    let most = ledger.purse(&Place::Person(who.into())).sum() / bond(1);
    let judged = judged.flat_map(move |(_, id, claim)| {
        let (pays, due) = (fee(claim.amount), Ledger::due(&claim));
        let doubt = if claim.is_doubted { format!("; {} found it wrong", claim.judged_by) } else { String::new() };
        let none = silence(&claim);
        let disputes = format!("{}, who disputes it,", claim.disputed_by).into();
        [("clear", claim.by, &*none), ("refute", disputes, "")].map(|(event, right, none)| {
            (
                format!("{event} {id} {who}"),
                format!(
                    "if {right} is right: pays {pays}, before day {due}, and it is day {}{none}{doubt}",
                    ledger.day
                ),
            )
        })
    });
    let offers = ledger.ranked(who, false, most, most).map(move |(id, claim)| {
        let reward = claim.reward.sum();
        // (free tokens go to the fee first)
        let free = match claim.reward.free.saturating_sub(fee(reward)) {
            0 => String::new(),
            free => format!(" ({free} of it ends if the season does)"),
        };
        let why =
            format!("if it is done: pays {}{free} net, needs a bond of {}", reward - fee(reward), bond(claim.amount));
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
    let theirs = ledger.index(&format!("for {who}"), "").take_while(move |(.., c)| c.amount > most);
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
            let none = silence(claim);
            // (it was disputed, and nobody else says that it isn't any more)
            let again = match &*claim.disputed_by {
                before if before.is_empty() || !claim.judged_by.is_empty() => String::new(),
                before => format!("; no judge answered {before}, and now only {who} can dispute it"),
            };
            let why =
                format!("only if it isn't done, before day {due}; needs a stake of {}{none}{again}", claim.amount);
            Some((format!("dispute {id} {who}"), why))
        }
        Phase::Disputed if claim.payer == who => {
            let why = format!("if it is right, whatever {} says: {} is paid now", claim.disputed_by, claim.by);
            Some((format!("accept {id} {who}"), why))
        }
        _ => None,
    }
}

fn audit(ledger: &Ledger, _: &str) -> Result<Value, String> {
    let (mut people, mut held) = (0, 0);
    for (place, purse) in ledger.places() {
        match place {
            Place::Person(_) => people += purse.sum(),
            Place::Reward(_) | Place::Bond(_) | Place::Stake(_) => held += purse.sum(),
            Place::Fees | Place::Expired | Place::Withdrawn => {}
        }
    }
    let [issued, fees, expired, withdrawn] =
        [ledger.issued, ledger.fees, ledger.expired, ledger.withdrawn].map(Purse::sum);
    let places = json!({"people": people, "held": held, "fees": fees, "expired": expired, "withdrawn": withdrawn});
    let adds_up = people + held + fees + expired + withdrawn == issued;
    Ok(json!({"issued": issued, "places": places, "adds_up": adds_up}))
}
