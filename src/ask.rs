//! The questions that people and agents can ask.

use lines::{Question, Tool, Value, json};

use crate::ledger::{Claim, EVENTS, Ledger, Phase, Place, Purse};

pub const TOOL: Tool<Ledger> = Tool {
    name: "deals",
    statement: EVENTS,
    questions: &[
        Question {
            name: "balance",
            argument: Some("who"),
            help: "what somebody has, what they can withdraw, and what their claims hold",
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
            help: "the rewards that nobody has claimed yet",
            answer: |ledger, _| Ok(list(ledger, |claim| claim.phase == Phase::Offered)),
        },
        Question { name: "due", argument: None, help: "the claims that can be settled or lapse now", answer: due },
        Question {
            name: "disputes",
            argument: None,
            help: "the claims that wait for a judge",
            answer: |ledger, _| Ok(list(ledger, |claim| claim.phase == Phase::Disputed)),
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

fn list(ledger: &Ledger, wanted: impl Fn(&Claim) -> bool) -> Value {
    let claims = ledger.claims.iter().filter(|(_, claim)| wanted(claim));
    claims.map(|(id, claim)| show_claim(ledger, id, claim)).collect::<Vec<_>>().into()
}

fn balance(ledger: &Ledger, who: &str) -> Result<Value, String> {
    let purse = ledger.purse(&Place::Person(who.into()));
    let held = list(ledger, |claim| {
        (claim.by == who || claim.payer == who) && matches!(claim.phase, Phase::Offered | Phase::Open | Phase::Disputed)
    });
    Ok(json!({"who": who, "free": purse.free, "earned": purse.earned, "can_withdraw": purse.earned, "held": held}))
}

fn claim(ledger: &Ledger, id: &str) -> Result<Value, String> {
    let claim = ledger.claims.get(id).ok_or(format!("there is no claim {id}"))?;
    Ok(show_claim(ledger, id, claim))
}

fn due(ledger: &Ledger, _: &str) -> Result<Value, String> {
    Ok(list(ledger, |claim| matches!(claim.phase, Phase::Open | Phase::Disputed) && Ledger::due(claim) <= ledger.day))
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
