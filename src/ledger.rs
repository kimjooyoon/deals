//! The Deals Language: one event on a line, in the order in which they happened.
//!
//! ```text
//! grant WHO N              free tokens, which end with the season
//! deposit WHO N            tokens from outside
//! pay WHO WHO N            the payer's free tokens go first, and stay free
//! withdraw WHO N           only tokens that aren't free can leave
//! offer NAME WHO N         sets a reward aside for some work
//! offer NAME WHO N WHO     the same, but only the second one can claim it
//! offer .. sha256-HASH     the content with this hash is wanted: no bond, no days to wait, and nobody judges
//! check HEX                a program that can tell whether content is right, see `check.rs`
//! offer .. check-HASH      content is wanted that the program with this hash accepts
//! prove NAME WHO HEX       gives that content, for all to read, and is paid at once
//! cancel NAME WHO          takes back an offer that nobody has claimed
//! claim NAME WHO           says that the work is done, and sets a bond aside
//! judge WHO                they may decide disputes from now on
//! dispute NAME WHO         stops the payment of a claim, and sets as much as the reward aside
//! clear NAME WHO           a judge finds the claim right: it gets what the dispute set aside, and its window starts again
//! refute NAME WHO          a judge finds the claim wrong: the bond goes to the payer
//! lapse NAME               no judge has decided in time: everybody gets back what they set aside
//! settle NAME              pays a claim whose window has passed
//! day                      a day has passed
//! season                   all free tokens end, wherever they are
//! # a comment              until the end of the line
//! ```
//!
//! In a document with keys, people sign what they do themselves, judges sign what they decide, and
//! the admin signs the rest. Anybody can settle or lapse a claim that is due.
//!
//! Every event only moves tokens from one place to another, so that none appear or vanish.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};

use lines::{Log, Map, Part, Signer, Text, Whole};
use serde::{Deserialize, Serialize};

use crate::check;
use crate::rules::{BOND_MULTIPLE, FEE_PERCENT, JUDGE_WINDOW, WINDOW};

/// Free tokens, and the others.
#[derive(Debug, Default, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct Purse {
    pub free: u64,
    pub earned: u64,
}

impl Purse {
    pub fn sum(self) -> u64 {
        self.free + self.earned
    }

    /// Takes tokens out, free ones first.
    fn take(&mut self, amount: u64) -> Option<Purse> {
        let free = amount.min(self.free);
        let part = Purse { free, earned: amount - free };
        *self = Purse { free: self.free - free, earned: self.earned.checked_sub(part.earned)? };
        Some(part)
    }
}

/// Where tokens can be.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum Place {
    Person(String),
    /// What the payer of this claim has set aside for it.
    Reward(String),
    /// What the claimant loses if the claim is refuted.
    Bond(String),
    /// What the one who disputes this claim loses if a judge clears it.
    Stake(String),
    Fees,
    Expired,
    Withdrawn,
}

#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub enum Phase {
    Offered,
    Cancelled,
    /// Cancelled, because the only one who could claim it let days pass.
    Ignored,
    Open,
    Disputed,
    Paid,
    Refuted,
    Lapsed,
}

impl Phase {
    pub fn is_over(self) -> bool {
        !matches!(self, Phase::Offered | Phase::Open | Phase::Disputed)
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Claim {
    /// As long as it is only offered: the only one who can claim it, if that isn't anybody.
    pub by: String,
    pub payer: String,
    /// The reward that was offered, or once it is paid, what was left of it.
    pub amount: u64,
    pub disputed_by: String,
    /// What tells whether the right content came, if the ledger can see that by itself: `sha256-HASH`, the hash of the
    /// content, or `check-HASH`, that of a program.
    pub proof: String,
    pub phase: Phase,
    /// The day on which it was offered.
    pub offered: u64,
    /// The day on which its window started, or that of the judges, or on which it ended.
    pub since: u64,
}

#[derive(Default)]
pub struct Ledger {
    text: Option<Text>,
    state: Whole<State>,
    places: Map<Purse>,
    /// The claims that aren't over.
    open: Map<Claim>,
    /// In which lists those are, see [`Claim::lists`].
    lists: Map<()>,
    /// The claims that are over, by their payers, and by what their names start with.
    over: Log<Claim>,
}

/// What follows from the events.
#[derive(Default, Serialize, Deserialize)]
pub struct State {
    pub day: u64,
    /// All tokens that ever came in.
    pub issued: Purse,
    pub judges: BTreeSet<String>,
    /// The programs that can check content, in hexadecimal digits, by their hashes.
    pub checks: BTreeMap<String, String>,
}

impl std::ops::Deref for Ledger {
    type Target = State;

    fn deref(&self) -> &State {
        &self.state
    }
}

/// What an event does.
#[derive(Default)]
struct Change {
    issued: Option<(Place, Purse)>,
    moves: Vec<(Place, Place, Purse)>,
    claim: Option<(String, Claim)>,
    judge: Option<String>,
    /// The hash of a program, and the program.
    check: Option<(String, String)>,
    day: bool,
}

impl Ledger {
    pub fn purse(&self, place: &Place) -> Purse {
        self.places.get(&place.key()).unwrap_or_default()
    }

    pub fn find(&self, id: &str) -> Option<Claim> {
        self.open.get(id).or_else(|| self.over.get(id))
    }

    pub fn has(&self, id: &str) -> bool {
        self.open.get(id).is_some() || self.over.has(id)
    }

    /// Where tokens are.
    pub fn places(&self) -> impl Iterator<Item = (Place, Purse)> {
        self.places.from("").map(|(key, purse)| (Place::from_key(key), purse))
    }

    /// The claims in a list, from a place in it on, each with its place.
    pub fn list<'a>(&'a self, list: &str, from: &str) -> impl Iterator<Item = (String, String, Claim)> + use<'a> {
        let list = format!("{list} ");
        let start = list.len();
        let there = self.lists.from(&format!("{list}{from}")).take_while(move |(key, ())| key.starts_with(&list));
        there.filter_map(move |(key, ())| {
            let id = key.rsplit(' ').next()?;
            Some((key[start..].to_string(), id.to_string(), self.open.get(id)?))
        })
    }

    /// The offers that somebody can take, the best paid ones first: those for them alone, and those for all that pay no
    /// more than this.
    pub fn offers(&self, who: &str, proof: bool, most: u64) -> impl Iterator<Item = (String, Claim)> {
        let is_theirs = move |claim: &Claim| claim.payer != who && claim.proof.is_empty() != proof;
        let mut own = self.list(&format!("for {who}"), "").filter(move |(.., claim)| is_theirs(claim)).peekable();
        let all = self.list(if proof { "proof" } else { "work" }, &dear(most));
        let mut all = all.filter(move |(.., claim)| is_theirs(claim)).peekable();
        std::iter::from_fn(move || {
            let amount = |offer: Option<&(String, String, Claim)>| Reverse(offer.map(|(.., claim)| claim.amount));
            let next = if amount(own.peek()) <= amount(all.peek()) { own.next() } else { all.next() };
            next.map(|(_, id, claim)| (id, claim))
        })
    }

    /// All claims that there ever were. For one of them, or those of somebody, there are faster ways.
    pub fn claims(&self) -> BTreeMap<String, Claim> {
        self.over.all().chain(self.open.from("").map(|(id, claim)| (id.to_string(), claim))).collect()
    }

    /// What somebody paid for, or wanted to, and that is over: the last one first.
    pub fn bought(&self, payer: &str) -> impl Iterator<Item = (String, Claim)> {
        self.over.of(0, payer)
    }

    /// The claims that are called `START` or `START.ANYTHING`, also those that are over.
    pub fn called(&self, start: &str) -> impl Iterator<Item = (String, Claim)> {
        let is_called =
            move |id: &str| id.strip_prefix(start).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'));
        let open = self.open.from(start).take_while(move |(id, _)| id.starts_with(start));
        let open = open.map(|(id, claim)| (id.to_string(), claim));
        open.chain(self.over.of(1, first(start))).filter(move |(id, _)| is_called(id))
    }

    /// The first day on which an open claim can be settled, or a disputed one lapses.
    pub fn due(claim: &Claim) -> u64 {
        claim.since + if claim.phase == Phase::Disputed { JUDGE_WINDOW } else { WINDOW }
    }

    /// Adds tokens to what is there.
    fn put(&mut self, place: &Place, part: Purse) {
        let mut purse = self.purse(place);
        add(&mut purse, part);
        self.places.insert(place.key(), purse);
    }

    /// What the event on this line does, if it can happen now.
    fn change(&self, line: &str) -> Result<Change, String> {
        let words = words(line);
        let person = |who: &str| Place::Person(who.to_string());
        let spend = |who: &str, amount: u64| {
            let mut purse = self.purse(&person(who));
            purse.take(amount).ok_or(format!("{who} has only {}", self.purse(&person(who)).sum()))
        };
        let mut change = Change::default();
        match words[..] {
            [] => {}
            ["grant", who, n] => {
                change.issued = Some((person(name(who)?), Purse { free: amount(n)?, earned: 0 }));
            }
            ["deposit", who, n] => {
                change.issued = Some((person(name(who)?), Purse { free: 0, earned: amount(n)? }));
            }
            ["pay", from, to, n] => {
                if name(from)? == name(to)? {
                    return Err(format!("{from} can't pay themself"));
                }
                let paid = spend(from, more_than_fee(n)?)?;
                change.moves = hand_over(person(from), to, paid).into();
            }
            ["withdraw", who, n] => {
                let (has, part) = (self.purse(&person(who)), Purse { free: 0, earned: amount(n)? });
                if part.earned > has.earned {
                    return Err(format!("{who} can withdraw only {}; {} are free tokens", has.earned, has.free));
                }
                change.moves = vec![(person(who), Place::Withdrawn, part)];
            }
            ["offer", id, payer, n, ref rest @ ..] if rest.len() < 3 => {
                let (proof, by) = match rest.split_last() {
                    Some((last, by)) if is_proof(last) => (self.proof(last)?, by),
                    _ => ("", rest),
                };
                if by.len() > 1 {
                    return Err(format!("{} isn't a hash: sha256- and 64 of 0-9 and a-f", by[1]));
                }
                let by = by.first().map_or(Ok(""), |by| name(by))?;
                if by == payer {
                    return Err(format!("{payer} can't work for themself"));
                }
                if self.has(name(id)?) {
                    return Err(format!("there is a claim {id} already"));
                }
                let reward = spend(name(payer)?, more_than_fee(n)?)?;
                change.moves = vec![(person(payer), Place::Reward(id.into()), reward)];
                let (by, payer, disputed_by) = (by.to_string(), payer.to_string(), String::new());
                let amount = reward.sum();
                let claim = Claim {
                    by,
                    payer,
                    amount,
                    disputed_by,
                    proof: proof.into(),
                    phase: Phase::Offered,
                    offered: self.day,
                    since: self.day,
                };
                change.claim = Some((id.into(), claim));
            }
            ["cancel", id, who] => {
                let mut claim = self.claim(id, Phase::Offered)?;
                if who != claim.payer {
                    return Err(format!("only {} can cancel {id}", claim.payer));
                }
                let is_late = !claim.by.is_empty() && self.day > claim.since;
                (claim.phase, claim.since) = (if is_late { Phase::Ignored } else { Phase::Cancelled }, self.day);
                let place = Place::Reward(id.into());
                change.moves = vec![(place.clone(), person(who), self.purse(&place))];
                change.claim = Some((id.into(), claim));
            }
            ["claim", id, who] => {
                let mut claim = self.claim(id, Phase::Offered)?;
                if name(who)? == claim.payer {
                    return Err(format!("{who} can't claim their own offer"));
                }
                if !claim.by.is_empty() && claim.by != who {
                    return Err(format!("{id} is offered to {} only", claim.by));
                }
                if !claim.proof.is_empty() {
                    return Err(format!("{id} needs no claim: prove it"));
                }
                let bond = bond(claim.amount);
                let bond = spend(who, bond).map_err(|e| format!("{e}, and the bond is {bond}"))?;
                change.moves = vec![(person(who), Place::Bond(id.into()), bond)];
                (claim.by, claim.phase, claim.since) = (who.into(), Phase::Open, self.day);
                change.claim = Some((id.into(), claim));
            }
            ["prove", id, who, content] => {
                let mut claim = self.claim(id, Phase::Offered)?;
                if name(who)? == claim.payer || !claim.by.is_empty() && claim.by != who {
                    return Err(format!("{id} isn't for {who} to prove"));
                }
                if claim.proof.is_empty() {
                    return Err(format!("{id} has no hash, so people have to judge it: claim it"));
                }
                if !self.is_right(&claim.proof, &check::bytes(content)?)? {
                    return Err(format!("this isn't what {id} wants, which is {}", claim.proof));
                }
                let reward = self.purse(&Place::Reward(id.into()));
                if reward.sum() < claim.amount {
                    return Err(format!("the season ended, and {id} pays only {}", reward.sum()));
                }
                (claim.by, claim.phase, claim.since) = (who.into(), Phase::Paid, self.day);
                change.moves = hand_over(Place::Reward(id.into()), who, reward).into();
                change.claim = Some((id.into(), claim));
            }
            ["check", program] => {
                let bytes = check::bytes(program)?;
                check::start(&bytes, None)?;
                change.check = Some((check::hash(&bytes), program.into()));
            }
            ["judge", who] => change.judge = Some(name(who)?.into()),
            [event @ ("dispute" | "clear" | "refute"), id, who] => {
                let wanted = if event == "dispute" { Phase::Open } else { Phase::Disputed };
                let mut claim = self.claim(id, wanted)?;
                if name(who)? == claim.by
                    || event != "dispute" && [&claim.payer, &claim.disputed_by].contains(&&who.to_string())
                {
                    return Err(format!("{who} has a part in {id}, and can't {event} it"));
                }
                if event != "dispute" && !self.judges.contains(who) {
                    return Err(format!("{who} isn't a judge"));
                }
                match event {
                    "dispute" if self.day >= Self::due(&claim) => {
                        return Err(format!("{id} could be disputed before day {}", Self::due(&claim)));
                    }
                    "dispute" => {
                        (claim.phase, claim.since, claim.disputed_by) = (Phase::Disputed, self.day, who.into());
                        change.moves = vec![(person(who), Place::Stake(id.into()), spend(who, claim.amount)?)];
                    }
                    "clear" => {
                        (claim.phase, claim.since) = (Phase::Open, self.day);
                        let stake = Place::Stake(id.into());
                        change.moves = hand_over(stake.clone(), &claim.by, self.purse(&stake)).into();
                    }
                    _ => {
                        (claim.phase, claim.since) = (Phase::Refuted, self.day);
                        change.moves = self.release(id, &claim.payer, &claim.by);
                        let stake = Place::Stake(id.into());
                        change.moves.push((
                            stake.clone(),
                            Place::Person(claim.disputed_by.clone()),
                            self.purse(&stake),
                        ));
                    }
                }
                change.claim = Some((id.into(), claim));
            }
            ["lapse", id] => {
                let mut claim = self.claim(id, Phase::Disputed)?;
                if self.day < Self::due(&claim) {
                    return Err(format!(
                        "the judges have until day {}, and this is day {}",
                        Self::due(&claim),
                        self.day
                    ));
                }
                claim.phase = Phase::Lapsed;
                let set_aside = [
                    (Place::Reward(id.into()), &claim.payer),
                    (Place::Bond(id.into()), &claim.by),
                    (Place::Stake(id.into()), &claim.disputed_by),
                ];
                change.moves = set_aside.map(|(place, who)| (place.clone(), person(who), self.purse(&place))).into();
                change.claim = Some((id.into(), claim));
            }
            ["settle", id] => {
                let mut claim = self.claim(id, Phase::Open)?;
                if self.day < Self::due(&claim) {
                    return Err(format!(
                        "{id} can be settled on day {}, and this is day {}",
                        Self::due(&claim),
                        self.day
                    ));
                }
                // (free tokens may have ended while they were set aside, and a record of them would be a lie)
                claim.amount = self.purse(&Place::Reward(id.into())).sum();
                (claim.phase, claim.since) = (Phase::Paid, self.day);
                change.moves = self.release(id, &claim.by, &claim.payer);
                change.claim = Some((id.into(), claim));
            }
            ["day"] => change.day = true,
            ["season"] => {
                let free = self.places().filter(|(place, purse)| *place != Place::Expired && purse.free > 0);
                let ended = free.map(|(place, p)| (place, Place::Expired, Purse { free: p.free, earned: 0 }));
                change.moves = ended.collect();
            }
            [first, ..] => return Err(format!("no event {first} with {} words after it: {EVENTS}", words.len() - 1)),
        }
        Ok(change)
    }

    /// The same word, if it can tell what is right.
    pub fn proof<'a>(&self, word: &'a str) -> Result<&'a str, String> {
        let is_hex = |c: u8| c.is_ascii_digit() || (b'a'..=b'f').contains(&c);
        match word.split_once('-') {
            Some((_, hash)) if hash.len() != 64 || !hash.bytes().all(is_hex) => {
                Err(format!("{word} has no hash: 64 of 0-9 and a-f"))
            }
            Some(("sha256", _)) => Ok(word),
            Some(("check", hash)) if self.checks.contains_key(hash) => Ok(word),
            _ => Err(format!("the program of {word} isn't here: add `check HEX`")),
        }
    }

    /// Whether this content, in hexadecimal digits, is what an offer wants.
    pub fn attempt(&self, id: &str, content: &str) -> Result<bool, String> {
        let claim = self.find(id).ok_or(format!("there is no claim {id}"))?;
        if claim.proof.is_empty() {
            return Err(format!("{id} has no hash, so people have to judge it"));
        }
        self.is_right(&claim.proof, &check::bytes(content)?)
    }

    fn is_right(&self, proof: &str, content: &[u8]) -> Result<bool, String> {
        match proof.split_once('-') {
            Some(("check", hash)) => {
                let program = self.checks.get(hash).ok_or("the program is gone")?;
                check::start(&check::bytes(program)?, Some(content))?.accepts(content)
            }
            _ => Ok(proof == format!("sha256-{}", check::hash(content))),
        }
    }

    /// The claim, if it is in this phase.
    fn claim(&self, id: &str, wanted: Phase) -> Result<Claim, String> {
        let claim = self.find(id).ok_or(format!("there is no claim {id}"))?;
        if claim.phase == wanted { Ok(claim) } else { Err(format!("{id} is {:?}, not {wanted:?}", claim.phase)) }
    }

    /// Ends a claim: all that was set aside for it goes to the winner. There is a fee on what was the loser's.
    fn release(&self, id: &str, winner: &str, loser: &str) -> Vec<(Place, Place, Purse)> {
        let (reward, bond) = (Place::Reward(id.into()), Place::Bond(id.into()));
        let loser_is_payer = self.open.get(id).is_some_and(|claim| claim.payer == loser);
        let (back, won) = if loser_is_payer { (bond, reward) } else { (reward, bond) };
        let mut moves = vec![(back.clone(), Place::Person(winner.into()), self.purse(&back))];
        moves.extend(hand_over(won.clone(), winner, self.purse(&won)));
        moves
    }
}

impl lines::Document for Ledger {
    fn new(text: Text) -> Self {
        Ledger { text: Some(text), ..Ledger::default() }
    }

    fn text(&mut self) -> &mut Text {
        self.text.get_or_insert(Text::Memory(String::new()))
    }

    fn check(&self, line: &str) -> Result<(), String> {
        self.change(line).map(|_| ())
    }

    fn parts(&mut self) -> Vec<&mut dyn Part> {
        let mut parts = self.over.parts();
        parts.extend(self.places.parts());
        parts.extend(self.open.parts());
        parts.extend(self.lists.parts());
        parts.push(&mut self.state);
        parts
    }

    fn signer<'a>(&self, line: &'a str) -> Signer<'a> {
        match words(line)[..] {
            ["settle" | "lapse" | "check", ..] | [] => Signer::Nobody,
            ["pay" | "withdraw", who, ..] => Signer::Name(who),
            ["offer" | "cancel" | "claim" | "dispute" | "clear" | "refute" | "prove", _, who, ..] => Signer::Name(who),
            _ => Signer::Admin,
        }
    }

    fn add(&mut self, _: u64, line: &str) -> Result<(), String> {
        let change = self.change(line)?;
        if let Some((place, purse)) = change.issued {
            add(&mut self.state.issued, purse);
            self.put(&place, purse);
        }
        for (from, to, part) in change.moves {
            let purse = self.purse(&from);
            let rest = Purse { free: purse.free - part.free, earned: purse.earned - part.earned };
            if rest.sum() == 0 {
                self.places.remove(&from.key());
            } else {
                self.places.insert(from.key(), rest);
            }
            self.put(&to, part);
        }
        if let Some((id, claim)) = change.claim {
            let before = self.open.get(&id).map_or(Vec::new(), |claim| claim.lists(&id));
            let after = if claim.phase.is_over() { Vec::new() } else { claim.lists(&id) };
            before.iter().filter(|place| !after.contains(place)).for_each(|place| self.lists.remove(place));
            after.into_iter().filter(|place| !before.contains(place)).for_each(|place| self.lists.insert(place, ()));
            if claim.phase.is_over() {
                self.open.remove(&id);
                self.over.push(&id, [&claim.payer, first(&id)], &claim)?;
            } else {
                self.open.insert(id, claim);
            }
        }
        let state = &mut *self.state;
        state.judges.extend(change.judge);
        state.checks.extend(change.check);
        state.day += u64::from(change.day);
        Ok(())
    }
}

impl Place {
    /// The kind and the name. No name has a space in it.
    fn key(&self) -> String {
        let (kind, name) = match self {
            Place::Person(name) => ("person", name.as_str()),
            Place::Reward(id) => ("reward", id.as_str()),
            Place::Bond(id) => ("bond", id.as_str()),
            Place::Stake(id) => ("stake", id.as_str()),
            Place::Fees => ("fees", ""),
            Place::Expired => ("expired", ""),
            Place::Withdrawn => ("withdrawn", ""),
        };
        [kind, name].join(" ")
    }

    fn from_key(key: &str) -> Place {
        let (kind, name) = key.split_once(' ').unwrap_or((key, ""));
        match kind {
            "person" => Place::Person(name.into()),
            "reward" => Place::Reward(name.into()),
            "bond" => Place::Bond(name.into()),
            "stake" => Place::Stake(name.into()),
            "fees" => Place::Fees,
            "expired" => Place::Expired,
            _ => Place::Withdrawn,
        }
    }
}

impl Claim {
    /// The lists that an open claim is in, with its place in each: first what it is sorted by, and then its name. So a
    /// question reads only the claims that it is about.
    fn lists(&self, id: &str) -> Vec<String> {
        let mut people = vec![&self.by, &self.payer, &self.disputed_by];
        people.sort();
        people.dedup();
        let people = people.into_iter().filter(|who| !who.is_empty());
        let mut lists: Vec<String> = people.map(|who| format!("of {who} {id}")).collect();
        let (dear, due) = (dear(self.amount), Ledger::due(self));
        match self.phase {
            Phase::Offered => {
                lists.push(format!("offers {dear} {id}"));
                lists.push(match (self.by.as_str(), self.proof.as_str()) {
                    ("", "") => format!("work {dear} {id}"),
                    ("", _) => format!("proof {dear} {id}"),
                    (by, _) => format!("for {by} {dear} {id}"),
                });
            }
            Phase::Disputed => lists.extend([format!("disputes {due:010} {id}"), format!("due {due:010} {id}")]),
            _ => lists.push(format!("due {due:010} {id}")),
        }
        lists
    }
}

/// Sorts large amounts before small ones. (No amount is larger than 1000000000.)
fn dear(amount: u64) -> String {
    format!("{:010}", 9_999_999_999 - amount.min(9_999_999_999))
}

/// The name up to its first dot.
fn first(id: &str) -> &str {
    id.split('.').next().unwrap_or_default()
}

fn words(line: &str) -> Vec<&str> {
    line.split('#').next().unwrap_or("").split_whitespace().collect()
}

pub const EVENTS: &str = "grant WHO N, deposit WHO N, pay FROM TO N, withdraw WHO N, offer NAME PAYER N [WHO] [sha256-HASH or check-HASH], cancel NAME PAYER, claim NAME WHO, check HEX, prove NAME WHO HEX, judge WHO, dispute NAME WHO, clear NAME JUDGE, refute NAME JUDGE, settle NAME, lapse NAME, day, or season";

/// The fee on this many tokens. It is rounded up, or else many small payments would cost nothing.
pub fn fee(amount: u64) -> u64 {
    (amount * FEE_PERCENT).div_ceil(100)
}

/// Is this word meant to say what is wanted? It may be a wrong one.
pub fn is_proof(word: &str) -> bool {
    word.starts_with("sha256-") || word.starts_with("check-")
}

/// The smallest reward of which something is left after the fee.
pub fn least() -> u64 {
    (1..).find(|amount| *amount > fee(*amount)).expect("the fee is less than all")
}

/// What somebody needs to claim a reward.
pub fn bond(reward: u64) -> u64 {
    reward * BOND_MULTIPLE
}

/// The only way for tokens to get from one person to another.
fn hand_over(from: Place, to: &str, mut part: Purse) -> [(Place, Place, Purse); 2] {
    let fee = part.take(fee(part.sum())).unwrap_or_default();
    [(from.clone(), Place::Fees, fee), (from, Place::Person(to.into()), part)]
}

fn more_than_fee(digits: &str) -> Result<u64, String> {
    amount(digits).and_then(|n| if n > fee(n) { Ok(n) } else { Err(format!("all of {n} would go to the fee")) })
}

fn add(purse: &mut Purse, part: Purse) {
    *purse = Purse { free: purse.free + part.free, earned: purse.earned + part.earned };
}

/// Letters, digits, dashes and dots.
fn name(word: &str) -> Result<&str, String> {
    if word.chars().all(|c| c.is_alphanumeric() || c == '-' || c == '.') {
        return Ok(word);
    }
    Err(format!("{word} isn't a name: use letters, digits, `-` and `.`"))
}

fn amount(digits: &str) -> Result<u64, String> {
    // (small enough that sums can't overflow)
    let wrong = || format!("{digits} isn't a whole number from 1 to 1000000000");
    digits.parse().ok().filter(|n| (1..=1_000_000_000).contains(n)).ok_or_else(wrong)
}
