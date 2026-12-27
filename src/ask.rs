use lines::{Question, Tool, Value, json};

use crate::fund::{Fund, Right, counted};
use crate::ledger::{Claim, EVENTS, Ledger, Phase, Place, Purse, bond, fee};
use crate::rules::WINDOW;
use lines::Document;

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
            "read_bytes",
            "name",
            "untrusted original bytes as UTF-8 string or {hex: lowercase digits} for non-UTF-8",
            Ledger::original_value,
        ),
        Question::new(
            "offers",
            "",
            "the rewards that nobody has claimed yet; `offers PLACE` goes on from there",
            |ledger, from| Ok(list(ledger, "offers", "offers", from)),
        ),
        Question::new(
            "funds",
            "",
            "the funds that are open or reserved, those that end first first; `funds PLACE` goes on from there",
            funds,
        ),
        Question::new(
            "fund",
            "name",
            "its terms, its state (open, reserved, or closed or ended, when nothing is held any more), what it counts and its offers; `fund NAME OFFER` goes on from there",
            fund,
        ),
        Question::new(
            "usage",
            "payer",
            "settled jobs, gross rewards before fees and last payment day",
            |ledger, payer| Ok(ledger.usage(payer)),
        ),
        Question::new("audit", "", "where all tokens are, and if they add up", audit),
        Question::new(
            "settled",
            "",
            "where this ledger stands, and a line for each finished job, or only for those named; keep them elsewhere",
            settled,
        ),
        Question::new(
            "handover",
            "reference",
            "fails with those of these kept `settled` lines that are omitted, twice, missing, unsettled or different here, or if they are of a short or other ledger",
            handover,
        ),
    ],
};

#[derive(serde::Serialize)]
#[serde(untagged)]
enum ShownPurse {
    Earned(u64),
    Split { earned: Option<u64>, free: u64 },
}

fn show(purse: Purse) -> Option<ShownPurse> {
    match purse {
        Purse { free: 0, earned: 0 } => None,
        Purse { free: 0, earned } => Some(ShownPurse::Earned(earned)),
        Purse { free, earned } => Some(ShownPurse::Split { earned: (earned > 0).then_some(earned), free }),
    }
}

impl<N> Claim<N> {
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
            Phase::Funding => "funding",
        }
    }
}

#[derive(serde::Serialize)]
struct ClaimAnswer<'a> {
    amount: Option<u64>,
    bond: Option<ShownPurse>,
    by: &'a str,
    claim: &'a str,
    due_on_day: Option<u64>,
    payer: &'a str,
    phase: &'static str,
    reward: Option<ShownPurse>,
    stake: Option<ShownPurse>,
    #[serde(skip_serializing_if = "Option::is_none")]
    today: Option<u64>,
}

impl<N: AsRef<str>> Claim<N> {
    pub fn answer<'a>(&'a self, id: &'a str, today: Option<u64>) -> impl serde::Serialize + 'a {
        ClaimAnswer {
            amount: (self.phase == Phase::Given).then_some(self.amount),
            bond: show(self.bond),
            by: self.by.as_ref(),
            claim: id,
            due_on_day: matches!(self.phase, Phase::Open | Phase::Disputed).then(|| Ledger::due(self)),
            payer: self.payer.as_ref(),
            phase: self.phase_name(),
            reward: show(self.reward),
            stake: show(self.stake),
            today,
        }
    }
}

fn list(ledger: &Ledger, question: &str, list: &str, from: &str) -> Value {
    let mut rest = ledger.list(list, from);
    let shown: Vec<Value> = rest.by_ref().take(SHOWN).map(|(_, id, claim)| json!(claim.answer(&id, None))).collect();
    let more = rest.next().map(|(place, ..)| json!({"more": format!("{question} {place}")}));
    shown.into_iter().chain(more).collect()
}

fn terms(ledger: &Ledger, name: &str, fund: &Fund) -> Value {
    let (orders, counted) = match &fund.right {
        Some(right) => (right.orders, right.counted),
        None => ledger.raised(name),
    };
    let mut shown = json!({
        "fund": name, "state": fund.state(ledger.day), "proof": fund.proof, "target": fund.target, "counted": counted,
        "orders": orders, "closes": fund.closes, "due": fund.due, "today": ledger.day,
        "for": (!fund.by.is_empty()).then_some(&fund.by),
    });
    if let Some(Right { maker, request, day, .. }) = &fund.right {
        shown["reserved"] = json!({"by": maker, "request": request, "day": day});
    }
    shown
}

fn funds(ledger: &Ledger, from: &str) -> Result<Value, String> {
    let mut rest = ledger.live_funds(from);
    let shown = rest.by_ref().take(SHOWN).filter_map(|(_, name)| Some(terms(ledger, &name, &ledger.fund(&name)?)));
    let shown: Vec<Value> = shown.collect();
    let more = rest.next().map(|(place, _)| json!({"more": format!("funds {place}")}));
    Ok(shown.into_iter().chain(more).collect())
}

fn fund(ledger: &Ledger, argument: &str) -> Result<Value, String> {
    let (name, from) = argument.split_once(' ').unwrap_or((argument, ""));
    let there = ledger.fund(name).ok_or_else(|| format!("fund_unknown: there is no fund {name}"))?;
    let mut rest = ledger.fund_orders(name, from.trim());
    let shown = rest.by_ref().take(SHOWN).map(|(id, claim)| {
        json!({"offer": id, "payer": claim.payer, "phase": claim.phase_name(), "amount": claim.amount,
            "free": claim.reward.free, "earned": claim.reward.earned, "counted": counted(claim.reward)})
    });
    let shown: Vec<Value> = shown.collect();
    let mut answer = terms(ledger, name, &there);
    answer["offers"] = shown.into();
    if let Some((id, _)) = rest.next() {
        answer["more"] = json!(format!("fund {name} {id}"));
    }
    Ok(answer)
}

fn balance(ledger: &Ledger, argument: &str) -> Result<Value, String> {
    let (who, from) = argument.split_once(' ').unwrap_or((argument, ""));
    let purse = ledger.purse(&Place::Person(who.into()));
    let held = list(ledger, &format!("balance {who}"), &format!("of {who}"), from.trim());
    let can_withdraw = (purse.free > 0).then_some(purse.earned);
    Ok(json!({"who": who, "has": purse.sum(), "can_withdraw": can_withdraw, "today": ledger.day, "held": held}))
}

impl Ledger {
    pub fn original_value(&self, id: &str) -> Result<Value, String> {
        let (mut line, range) = self.delivery(id)?;
        if let Ok(text) = String::from_utf8(crate::check::bytes(&line[range])?) {
            return Ok(Value::String(text));
        }
        line.truncate(range.end);
        line.drain(..range.start);
        line.shrink_to_fit();
        line.make_ascii_lowercase();
        let mut object = Value::Object(Default::default());
        object["hex"] = Value::String(line);
        Ok(object)
    }

    pub fn inspect(&self, id: &str) -> Result<(Claim, Value), String> {
        let claim = self.find(id).ok_or_else(|| format!("there is no claim {id}"))?;
        let shown = json!(claim.answer(id, Some(self.day)));
        Ok((claim, shown))
    }
}

fn receipt(id: &str, claim: &Claim) -> Option<String> {
    let is_paid = matches!(claim.phase, Phase::Paid | Phase::Given);
    let fee = if is_paid { fee(claim.amount) } else { 0 };
    let paid = if is_paid { claim.amount - fee } else { 0 };
    let Claim { payer, by, amount, offered, since, judged_by, proof, .. } = claim;
    let (phase, content) = (claim.phase_name(), claim.content.map_or(String::new(), |at| at.to_string()));
    claim.phase.is_over().then(|| {
        format!(
            "{id} payer={payer} maker={by} phase={phase} offered={offered} day={since} amount={amount} paid={paid} fee={fee} judge={judged_by} proof={proof} content={content}"
        )
    })
}

fn settled(ledger: &Ledger, ids: &str) -> Result<Value, String> {
    let (bytes, hash) = ledger.prefix(u64::MAX)?;
    let mut lines = vec![format!("ledger={hash} bytes={bytes}")];
    if ids.is_empty() {
        lines[0] += &format!(" finished={}", ledger.finished().count());
        lines.extend(ledger.finished().filter_map(|(id, claim)| receipt(&id, &claim)));
    }
    for id in ids.split_whitespace() {
        lines.push(receipt(id, &ledger.inspect(id)?.0).ok_or(format!("{id} is not settled"))?);
    }
    Ok(lines.join("\n").into())
}

fn handover(ledger: &Ledger, kept: &str) -> Result<Value, String> {
    // As `settled` has answered, or only its lines.
    let answer = kept.parse::<Value>().ok();
    let kept = answer.as_ref().and_then(Value::as_str).unwrap_or(kept);
    let mut lines = kept.lines().map(str::trim).filter(|line| !line.is_empty());
    let head: Vec<_> = lines.next().unwrap_or_default().split(['=', ' ']).collect();
    let (hash, bytes, finished) = match head[..] {
        ["ledger", hash, "bytes", bytes] => (hash, bytes, "0"),
        ["ledger", hash, "bytes", bytes, "finished", finished] => (hash, bytes, finished),
        _ => return Err(json!({"error":"unverifiable","missing":"ledger="}).to_string()),
    };
    let bad = |word: &str| json!({"error":"unverifiable","word":word}).to_string();
    let number = |word: &str| word.parse::<u64>().map_err(|_| bad(word));
    let (bytes, finished) = (number(bytes)?, number(finished)?);
    let mut wrong = Vec::new();
    match ledger.prefix(bytes)? {
        (at, _) if at < bytes => wrong.push(format!("short ledger bytes={at}")),
        (_, now) if now != hash => wrong.push(format!("other ledger={now}")),
        _ => {}
    }
    let mut seen = std::collections::HashSet::new();
    wrong.extend(lines.filter_map(|line| {
        let id = line.split(' ').next()?;
        if !seen.insert(id) {
            return Some(format!("twice {id}"));
        }
        let Some(claim) = ledger.find(id) else { return Some(format!("missing {id}")) };
        let Some(now) = receipt(id, &claim) else { return Some(format!("unsettled {id}")) };
        let differs = || now.split(' ').filter(|word| !line.split(' ').any(|kept| kept == *word));
        (now != line).then(|| differs().fold(format!("different {id}"), |all, word| all + " " + word))
    }));
    let left = ledger.finished().take(finished as usize).filter(|(id, _)| !seen.contains(id.as_str()));
    wrong.extend(left.map(|(id, _)| format!("omitted {id}")));
    if wrong.is_empty() { Ok(json!({"ok":true})) } else { Err(json!({"error":"differs","found":wrong}).to_string()) }
}

fn silence(claim: &Claim) -> String {
    if claim.content.is_none() { format!("; {} gave no text", claim.by) } else { String::new() }
}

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
    let (people, held) = ledger.audited_balances();
    let [issued, fees, expired, withdrawn] =
        [ledger.issued, ledger.fees, ledger.expired, ledger.withdrawn].map(Purse::sum);
    let places = json!({"people": people, "held": held, "fees": fees, "expired": expired, "withdrawn": withdrawn});
    let adds_up = people + held + fees + expired + withdrawn == issued;
    Ok(json!({"issued": issued, "places": places, "adds_up": adds_up}))
}
