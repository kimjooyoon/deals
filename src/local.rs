//! Checks one step of a ledger against a checkpoint, without the ledger: with a witness of what the step touches.
//! What a step may cost has a bound, but for the length of a path in the tree. So `day` and `season` only open the day
//! or the season; each claim that ends and everybody whose tokens end is a step of its own, and the totals at the root
//! say when none is left.

use std::collections::{BTreeMap, BTreeSet};

use lines::{Name, Signer, events, to_hex};
use sha2::digest::common::hazmat::SerializableState;
use sha2::{Digest, Sha256};

use crate::check;
use crate::fund::{Fund, Right, counted};
use crate::ledger::{Claim, EVENTS, Ledger, Phase, Place, Purse, amount, bond, fee, is_proof};
use crate::tree::{Fault, Hash, Key, Order, Person, Pot, Reader, Root, Sums, Tree, Value};
use crate::tree::{write_number, write_text};

/// No step that is right needs as much: ten paths of 60 nodes, with the longest names.
pub const WITNESS_BYTES: usize = 1 << 17;
/// The longest statement is a `check` of 4096 bytes in hexadecimal digits.
pub const LINE_BYTES: usize = 1 << 14;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Code {
    /// The ledger would refuse it too.
    Rule,
    Signature,
    /// The ledger may accept it, but this can't tell: read the whole ledger instead.
    NotCovered,
    /// A day or a season is still being closed.
    Unfinished,
    /// The witness is of another state, or was changed.
    OtherState,
    /// The witness leaves out something that is needed.
    Missing,
    Malformed,
    TooLarge,
    Collision,
    /// What was issued isn't where it can be.
    Unbalanced,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Refusal {
    pub code: Code,
    pub why: String,
}

fn no<T>(code: Code, why: impl Into<String>) -> Result<T, Refusal> {
    Err(Refusal { code, why: why.into() })
}

impl From<Fault> for Refusal {
    fn from(fault: Fault) -> Self {
        let (code, why) = match fault {
            Fault::Missing => (Code::Missing, "the witness leaves out something that is needed"),
            Fault::Malformed => (Code::Malformed, "this isn't written as a witness is"),
            Fault::TooLarge => (Code::TooLarge, "a total is too large"),
            Fault::Collision => (Code::Collision, "two names have the same SHA-256"),
        };
        Refusal { code, why: why.into() }
    }
}

/// How the keys of `lines` are used. They are not reached through that crate yet, so whoever checks brings them.
pub trait Signatures {
    /// Whether this can be somebody's key.
    fn is_key(&self, key: &Hash) -> bool;
    fn is_signed(&self, key: &Hash, message: &[u8], signature: &[u8; 64]) -> bool;
}

/// Who has to sign.
#[derive(Debug, Default, Clone, PartialEq)]
enum Keys {
    /// Nothing was said yet.
    #[default]
    Open,
    Nobody,
    Admin(Name),
}

#[derive(Debug, Clone, PartialEq)]
pub enum Step {
    /// The next line of the ledger, without its end.
    Line(String),
    /// A claim that ends on the day that has begun.
    Settle(Name),
    /// Somebody, or an order, whose free tokens end with the season.
    Expire(Key),
    /// An order that waited in the fund that was just reserved.
    Assign(Name),
}

/// All that has to be kept of a ledger to check what comes next.
#[derive(Debug, Clone)]
pub struct Checkpoint {
    /// The hash of the first line: whose ledger it is.
    first: Hash,
    text: Sha256,
    length: u64,
    keys: Keys,
    pub day: u64,
    /// How many seasons have ended.
    pub seasons: u64,
    /// Free tokens are still being ended.
    is_season: bool,
    /// The fund whose orders are still being given to its maker, and how many are left.
    reserved: (Name, u64),
    pub issued: Purse,
    pub fees: Purse,
    pub expired: Purse,
    pub withdrawn: Purse,
    pub root: Root,
}

impl PartialEq for Checkpoint {
    fn eq(&self, other: &Self) -> bool {
        self.bytes() == other.bytes()
    }
}

impl Default for Checkpoint {
    fn default() -> Self {
        Self {
            first: Hash::default(),
            text: Sha256::new(),
            length: 0,
            keys: Keys::Open,
            day: 0,
            seasons: 0,
            is_season: false,
            reserved: Default::default(),
            issued: Purse::default(),
            fees: Purse::default(),
            expired: Purse::default(),
            withdrawn: Purse::default(),
            root: Tree::Empty.root(),
        }
    }
}

const FORM: &[u8] = b"Cdeals 1\n";

impl Checkpoint {
    /// The revision of the ledger that `lines` gives as well.
    pub fn revision(&self) -> String {
        to_hex(&self.text.clone().finalize())
    }

    /// One hash for all of it, to compare or to sign.
    pub fn hash(&self) -> String {
        to_hex(&Sha256::digest(self.bytes()))
    }

    pub fn bytes(&self) -> Vec<u8> {
        let mut out = FORM.to_vec();
        out.extend(self.first);
        out.extend(self.text.serialize());
        let (kind, admin) = match &self.keys {
            Keys::Open => (0, ""),
            Keys::Nobody => (1, ""),
            Keys::Admin(admin) => (2, admin.as_str()),
        };
        out.push(kind);
        write_text(&mut out, admin);
        write_text(&mut out, &self.reserved.0);
        let purses = [self.issued, self.fees, self.expired, self.withdrawn].map(|purse| [purse.free, purse.earned]);
        let numbers = [self.reserved.1, self.length, self.day, self.seasons, self.is_season.into()];
        numbers.iter().chain(purses.as_flattened()).for_each(|n| write_number(&mut out, *n));
        self.root.write(&mut out);
        out
    }

    pub fn read(bytes: &[u8]) -> Result<Self, Refusal> {
        let mut from = Reader(bytes);
        if from.bytes(FORM.len())? != FORM {
            return no(Code::Malformed, "this isn't a checkpoint of this form");
        }
        let first = from.hash()?;
        let text = from.bytes(104)?.try_into().map_err(|_| Fault::Malformed)?;
        let text = Sha256::deserialize(text).map_err(|_| Fault::Malformed)?;
        let keys = match (from.byte()?, from.text()?) {
            (0, _) => Keys::Open,
            (1, _) => Keys::Nobody,
            (2, admin) => Keys::Admin(admin),
            _ => return Err(Fault::Malformed.into()),
        };
        let reserved = (from.text()?, from.number()?);
        let [length, day, seasons] = [from.number()?, from.number()?, from.number()?];
        let is_season = from.number()? == 1;
        let [issued, fees, expired, withdrawn] = [from.purse()?, from.purse()?, from.purse()?, from.purse()?];
        let root = Root::read(&mut from)?;
        let purses = Self { issued, fees, expired, withdrawn, root, ..Self::default() };
        let read = Self { first, text, length, keys, day, seasons, is_season, reserved, ..purses };
        // One checkpoint is written in one way only.
        if read.bytes() == bytes { Ok(read) } else { Err(Fault::Malformed.into()) }
    }

    /// Whether the next line can come. Else orders have to be settled or assigned first, or free tokens ended.
    /// The totals tell that nothing was left out: no order ends today, nothing is free, no order waits.
    pub fn is_finished(&self) -> bool {
        !self.is_season && self.reserved.1 == 0 && self.root.sums.ends.is_none_or(|day| day > self.day)
    }

    /// The checkpoint after one step, if the ledger would accept it. The witness may come from anybody.
    pub fn check(&self, step: &Step, witness: &[u8], signatures: &impl Signatures) -> Result<Self, Refusal> {
        if witness.len() > WITNESS_BYTES {
            return no(Code::TooLarge, format!("a witness has at most {WITNESS_BYTES} bytes"));
        }
        let mut from = Reader(witness);
        let length = from.number()?.min(u64::from(u32::MAX)) as usize;
        let program = from.bytes(length)?;
        let mut tree = Tree::read(&mut from, 0)?;
        if !from.0.is_empty() {
            return Err(Fault::Malformed.into());
        }
        if tree.root() != self.root {
            return no(Code::OtherState, "the witness is of another state");
        }
        let after = Book::after(self, &tree, step, program, signatures)?;
        after.commit(&mut tree)
    }

    fn free(&self) -> u64 {
        self.root.sums.held.free + self.root.sums.escrow.free
    }

    /// Everything that was issued is with somebody, set aside, or gone: counted from both sides.
    fn is_balanced(&self) -> bool {
        let Sums { held, escrow, .. } = self.root.sums;
        let places = [held, escrow, self.fees, self.expired, self.withdrawn];
        let sum = |part: fn(&Purse) -> u64| places.iter().map(part).sum::<u64>();
        (sum(|p| p.free), sum(|p| p.earned)) == (self.issued.free, self.issued.earned)
    }
}

/// What a step has read, and as it leaves it.
struct Book<'a> {
    tree: &'a Tree,
    seen: BTreeMap<Key, Option<Value>>,
    next: Checkpoint,
}

struct Edits {
    seen: BTreeMap<Key, Option<Value>>,
    next: Checkpoint,
}

impl Edits {
    fn commit(self, tree: &mut Tree) -> Result<Checkpoint, Refusal> {
        let Self { seen, mut next } = self;
        for (key, value) in seen {
            if tree.get(&key)? != value.as_ref() {
                tree.set(key, value)?;
            }
        }
        next.root = tree.root();
        next.is_season &= next.free() > 0;
        if next.is_balanced() { Ok(next) } else { no(Code::Unbalanced, "what was issued isn't all there") }
    }
}

impl<'a> Book<'a> {
    fn after(
        before: &Checkpoint,
        tree: &'a Tree,
        step: &Step,
        program: &[u8],
        signatures: &impl Signatures,
    ) -> Result<Edits, Refusal> {
        let mut book = Self { tree, seen: BTreeMap::new(), next: before.clone() };
        match step {
            Step::Line(line) => book.line(line, program, signatures)?,
            Step::Settle(id) => book.settle(id)?,
            Step::Expire(key) => book.expire(key)?,
            Step::Assign(id) => book.assign(id)?,
        }
        let Self { seen, next, .. } = book;
        Ok(Edits { seen, next })
    }

    fn see(&mut self, key: Key) -> Result<&mut Option<Value>, Refusal> {
        use std::collections::btree_map::Entry;
        Ok(match self.seen.entry(key) {
            Entry::Occupied(there) => there.into_mut(),
            Entry::Vacant(place) => {
                let value = self.tree.get(place.key())?.cloned();
                place.insert(value)
            }
        })
    }

    fn person(&mut self, who: &str) -> Result<Person, Refusal> {
        match self.see(Key::Person(who.into()))? {
            Some(Value::Person(person)) => Ok(person.clone()),
            _ => Ok(Person::default()),
        }
    }

    fn put_person(&mut self, who: &str, person: Person) -> Result<(), Refusal> {
        let value = (person != Person::default()).then_some(Value::Person(person));
        *self.see(Key::Person(who.into()))? = value;
        Ok(())
    }

    fn find(&mut self, id: &str) -> Result<Option<Order>, Refusal> {
        match self.see(Key::Order(id.into()))? {
            Some(Value::Order(order)) => Ok(Some((**order).clone())),
            _ => Ok(None),
        }
    }

    fn order(&mut self, id: &str) -> Result<Order, Refusal> {
        self.find(id)?.map_or_else(|| no(Code::Rule, format!("there is no claim {id}")), Ok)
    }

    fn order_in(&mut self, id: &str, wanted: Phase) -> Result<Order, Refusal> {
        let order = self.order(id)?;
        let phase = order.claim.phase;
        if phase == wanted { Ok(order) } else { no(Code::Rule, format!("{id} is {phase:?}, not {wanted:?}")) }
    }

    /// Keeps the totals that are about some orders: what disputes of a payer are undecided, and what waits in a fund.
    fn put_order(&mut self, id: &str, mut order: Order) -> Result<(), Refusal> {
        let before = self.find(id)?;
        let was = before.as_ref().is_some_and(|before| is_undecided(&before.claim));
        let is = is_undecided(&order.claim);
        if was != is {
            let mut payer = self.person(&order.claim.payer)?;
            payer.undecided = if is { payer.undecided + 1 } else { payer.undecided.saturating_sub(1) };
            self.put_person(&order.claim.payer, payer)?;
        }
        for (order, is_in) in before.iter().map(|before| (before, false)).chain([(&order, true)]) {
            if order.claim.phase == Phase::Funding {
                self.wait(&order.fund, &order.claim.payer, counted(order.claim.reward), is_in)?;
            }
        }
        if order.claim.phase.is_over() {
            order.fund_ends = 0;
        }
        *self.see(Key::Order(id.into()))? = Some(Value::Order(Box::new(order)));
        Ok(())
    }

    fn wait(&mut self, fund: &Name, payer: &Name, counts: u64, is_in: bool) -> Result<(), Refusal> {
        let change = |n: u64, by: u64| if is_in { n + by } else { n.saturating_sub(by) };
        let mut pot = self.pot(fund)?.unwrap_or_default();
        (pot.waiting, pot.counted) = (change(pot.waiting, 1), change(pot.counted, counts));
        *self.see(Key::Fund(fund.clone()))? = Some(Value::Fund(Box::new(pot)));
        let orders = change(self.waiting(fund, payer)?, 1);
        *self.see(Key::Backer(fund.clone(), payer.clone()))? = (orders > 0).then_some(Value::Backer(orders));
        Ok(())
    }

    fn pot(&mut self, fund: &str) -> Result<Option<Pot>, Refusal> {
        match self.see(Key::Fund(fund.into()))? {
            Some(Value::Fund(pot)) => Ok(Some((**pot).clone())),
            _ => Ok(None),
        }
    }

    fn waiting(&mut self, fund: &str, payer: &str) -> Result<u64, Refusal> {
        match self.see(Key::Backer(fund.into(), payer.into()))? {
            Some(Value::Backer(orders)) => Ok(*orders),
            _ => Ok(0),
        }
    }

    fn give(&mut self, who: &str, part: Purse) -> Result<(), Refusal> {
        if part.sum() == 0 {
            return Ok(());
        }
        let mut person = self.person(who)?;
        add(&mut person.purse, part);
        self.put_person(who, person)
    }

    /// The free tokens go first.
    fn take(&mut self, who: &str, amount: u64) -> Result<Purse, Refusal> {
        let mut person = self.person(who)?;
        let has = person.purse.sum();
        let Some(part) = person.purse.take(amount) else {
            return no(Code::Rule, format!("{who} has only {has} of {amount}"));
        };
        self.put_person(who, person)?;
        Ok(part)
    }

    fn line(&mut self, line: &str, program: &[u8], signatures: &impl Signatures) -> Result<(), Refusal> {
        if !self.next.is_finished() {
            return no(Code::Unfinished, "claims have to be settled first, or free tokens ended");
        }
        if line.contains('\n') {
            return no(Code::Rule, "one statement is one line");
        }
        if line.len() > LINE_BYTES {
            return no(Code::NotCovered, format!("a line of more than {LINE_BYTES} bytes"));
        }
        let (statement, signature) = split(line);
        self.signed(statement, signature, signatures)?;
        let at = self.next.length;
        if at == 0 {
            self.next.first = Sha256::digest(line).into();
        }
        self.next.text.update(line);
        self.next.text.update("\n");
        self.next.length += line.len() as u64 + 1;
        if is_key(statement) { Ok(()) } else { self.statement(at, statement, program) }
    }

    /// As `lines` does it: the first statement decides whether there are keys, and each signature is about all above it.
    fn signed(&mut self, statement: &str, signature: Option<&str>, by: &impl Signatures) -> Result<(), Refusal> {
        let unsigned = |signature: Option<&str>| match signature {
            None => Ok(()),
            Some(_) => no(Code::Signature, "this line has a signature, but needs none"),
        };
        if statement.trim_start().is_empty() || statement.trim_start().starts_with('#') {
            return unsigned(signature);
        }
        let new = is_key(statement).then(|| parse_key(statement, by)).transpose()?;
        let (name, key) = match (&self.next.keys, &new) {
            (Keys::Open, Some((name, key))) => {
                let first = (name.clone(), *key);
                self.next.keys = Keys::Admin(name.clone());
                first
            }
            (Keys::Open, None) => {
                self.next.keys = Keys::Nobody;
                return unsigned(signature);
            }
            (Keys::Nobody, None) => return unsigned(signature),
            (Keys::Nobody, Some(_)) => return no(Code::Signature, "a key has to be the first statement"),
            (Keys::Admin(admin), _) => {
                let name = match if new.is_some() { Signer::Admin } else { events::signer(&EVENTS, statement) } {
                    Signer::Nobody => return unsigned(signature),
                    Signer::Admin => admin.clone(),
                    Signer::Name(name) => name.into(),
                };
                match self.person(&name)?.key {
                    Some(key) => (name, key),
                    None => return no(Code::Signature, format!("{name} has no key here")),
                }
            }
        };
        let Some(signature) = signature else { return no(Code::Signature, format!("{name} has to sign this")) };
        let above = self.next.text.clone().finalize();
        let message = [b"kimjooyoon/lines 1\n", above.as_slice(), statement.as_bytes()].concat();
        if !from_hex::<64>(signature).is_some_and(|signature| by.is_signed(&key, &message, &signature)) {
            return no(Code::Signature, format!("{name} didn't sign this here"));
        }
        if let Some((name, key)) = new {
            let person = self.person(&name)?;
            self.put_person(&name, Person { key: Some(key), ..person })?;
        }
        Ok(())
    }

    fn statement(&mut self, at: u64, line: &str, program: &[u8]) -> Result<(), Refusal> {
        let rule = |why: String| Refusal { code: Code::Rule, why };
        let day = self.next.day;
        let mut fields = [""; 8];
        let words = events::words_in(&EVENTS, line, &mut fields).map_err(rule)?;
        let number = |digits: &str| amount(digits).map_err(rule);
        let more_than_fee = |digits: &str| {
            let n = number(digits)?;
            if n > fee(n) { Ok(n) } else { no(Code::Rule, format!("all of {n} would go to the fee")) }
        };
        let new = |payer: &str, by: &str, amount: u64| {
            let (payer, by) = (payer.into(), by.into());
            Claim { payer, by, amount, offered: day, since: day, ..Claim::default() }
        };
        match words[..] {
            [] => {}
            ["grant", who, n] => {
                let part = Purse { free: number(n)?, earned: 0 };
                add(&mut self.next.issued, part);
                self.give(who, part)?;
            }
            ["deposit", who, n, ref name @ ..] => {
                let part = Purse { free: 0, earned: number(n)? };
                self.once(name, new("", who, part.earned))?;
                add(&mut self.next.issued, part);
                self.give(who, part)?;
            }
            ["pay", from, to, n, ref name @ ..] => {
                let n = more_than_fee(n)?;
                if from == to {
                    return no(Code::Rule, format!("{from} can't pay themself"));
                }
                self.once(name, new(from, to, n))?;
                let paid = self.take(from, n)?;
                self.hand_over(to, paid)?;
            }
            ["withdraw", who, n, ref name @ ..] => {
                let part = Purse { free: 0, earned: number(n)? };
                self.once(name, new(who, "", part.earned))?;
                let mut person = self.person(who)?;
                if part.earned > person.purse.earned {
                    return no(Code::Rule, format!("{who} can withdraw only {}", person.purse.earned));
                }
                person.purse.earned -= part.earned;
                self.put_person(who, person)?;
                add(&mut self.next.withdrawn, part);
            }
            ["offer", id, payer, n, ref rest @ ..] => {
                let (proof, by) = match rest.split_last() {
                    Some((last, by)) if is_proof(last) => (*last, by),
                    _ => ("", rest),
                };
                if by.len() > 1 {
                    return no(Code::Rule, format!("{} isn't a hash", by[1]));
                }
                let by = by.first().copied().unwrap_or_default();
                if by == payer {
                    return no(Code::Rule, format!("{payer} can't work for themself"));
                }
                let n = more_than_fee(n)?;
                self.can_prove(proof)?;
                if self.find(id)?.is_some() {
                    return no(Code::Rule, format!("there is a claim {id} already"));
                }
                let reward = self.take(payer, n)?;
                let claim = Claim { reward, proof: proof.into(), ..new(payer, by, n) };
                self.put_order(id, Order::of(claim))?;
            }
            ["cancel", id, who] => self.cancel(id, who)?,
            ["claim", id, who, ref content @ ..] => {
                let mut order = self.order_in(id, Phase::Offered)?;
                let claim = &mut order.claim;
                if who == claim.payer || !claim.by.is_empty() && claim.by != who || !claim.proof.is_empty() {
                    return no(Code::Rule, format!("{id} isn't for {who} to claim"));
                }
                for content in content {
                    check::bytes(content).map_err(rule)?;
                    claim.content = Some(at);
                }
                claim.bond = self.take(who, bond(claim.amount))?;
                (claim.by, claim.phase, claim.since) = (who.into(), Phase::Open, day);
                self.put_order(id, order)?;
            }
            [event @ ("prove" | "reuse"), id, who, content] => {
                let mut order = self.order_in(id, Phase::Offered)?;
                let claim = &mut order.claim;
                if claim.proof.is_empty() || who == claim.payer || !claim.by.is_empty() && claim.by != who {
                    return no(Code::Rule, format!("{id} isn't for {who} to prove"));
                }
                claim.content = if event == "reuse" {
                    let source = self.order_in(content, Phase::Paid)?.claim;
                    if source.by != who || source.proof != claim.proof || source.content.is_none() {
                        return no(Code::Rule, format!("{content} needs a paid proof by {who} as {id} wants it"));
                    }
                    source.content
                } else {
                    let content = check::bytes(content).map_err(rule)?;
                    if !is_right(&claim.proof, &content, program)? {
                        return no(Code::Rule, format!("this isn't what {id} wants"));
                    }
                    Some(at)
                };
                (claim.by, claim.since) = (who.into(), day);
                self.pay(id, order)?;
            }
            ["check", program] => {
                let bytes = check::bytes(program).map_err(rule)?;
                check::valid(&bytes).map_err(rule)?;
                *self.see(Key::Check(check::hash(&bytes).into()))? = Some(Value::Check);
            }
            ["judge", who] => {
                let person = self.person(who)?;
                self.put_person(who, Person { judges: true, ..person })?;
            }
            [event @ ("dispute" | "clear" | "refute"), id, who] => self.dispute(event, id, who)?,
            ["accept", id, who] => {
                let mut order = self.order(id)?;
                let claim = &mut order.claim;
                let is_objected = claim.phase == Phase::Disputed && claim.disputed_by != who && !claim.is_doubted;
                if who != claim.payer || claim.phase != Phase::Open && !is_objected {
                    return no(Code::Rule, format!("{who} can't accept {id}"));
                }
                self.give(&claim.disputed_by, std::mem::take(&mut claim.stake))?;
                (claim.amount, claim.since) = (claim.reward.sum(), day);
                self.pay(id, order)?;
            }
            ["join", id, who, fund, target, closes, due, earned] => {
                let [target, closes, due] = [number(target)?, number(closes)?, number(due)?];
                self.join(id, who, fund, [target, closes, due], earned)?;
            }
            ["reserve", fund, who, request] => self.reserve(fund, who, request)?,
            ["day"] => self.next.day += 1,
            ["season"] => {
                self.next.seasons += 1;
                self.next.is_season = true;
                let free = std::mem::take(&mut self.next.fees.free);
                self.next.expired.free += free;
            }
            // For what the language learns later.
            [event, ..] => return no(Code::NotCovered, format!("{event} isn't covered")),
        }
        Ok(())
    }

    fn join(&mut self, id: &str, who: &str, name: &str, days: [u64; 3], earned: &str) -> Result<(), Refusal> {
        let mut order = self.order_in(id, Phase::Offered)?;
        let claim = &mut order.claim;
        let [target, closes, due] = days;
        if claim.payer != who || !order.fund.is_empty() || claim.proof.is_empty() {
            return no(Code::Rule, format!("{who} can't let {id} join"));
        }
        if closes <= self.next.day || due <= closes {
            return no(Code::Rule, format!("it is day {}, then it closes, and then the work is due", self.next.day));
        }
        if earned != claim.reward.earned.to_string() || counted(claim.reward) == 0 {
            return no(Code::Rule, format!("{id} holds {} that aren't free", claim.reward.earned));
        }
        let fund = Fund { proof: claim.proof.clone(), by: claim.by.clone(), target, closes, due, right: None };
        match self.pot(name)? {
            Some(there) if there.fund != fund => return no(Code::Rule, format!("{name} is on other terms, or over")),
            Some(_) => {}
            None => {
                *self.see(Key::Fund(name.into()))? = Some(Value::Fund(Box::new(Pot { fund, ..Pot::default() })));
            }
        }
        claim.phase = Phase::Funding;
        (order.fund, order.fund_ends) = (name.into(), closes);
        self.put_order(id, order)
    }

    /// The totals of the fund and of what the maker pays in it are enough. Then each order that waits is a step.
    fn reserve(&mut self, name: &str, who: &str, request: &str) -> Result<(), Refusal> {
        let request_key = Key::Request(who.into(), request.into());
        if self.see(request_key.clone())?.is_some() {
            return no(Code::Rule, format!("{request} of {who} is done already"));
        }
        let Some(mut pot) = self.pot(name)? else { return no(Code::Rule, format!("there is no fund {name}")) };
        let day = self.next.day;
        if pot.fund.right.is_some() || day >= pot.fund.closes || !pot.fund.by.is_empty() && pot.fund.by != who {
            return no(Code::Rule, format!("{name} isn't open for {who}"));
        }
        if pot.counted < pot.fund.target || self.waiting(name, who)? > 0 {
            return no(
                Code::Rule,
                format!("{name} counts {} of {}, or {who} pays for it", pot.counted, pot.fund.target),
            );
        }
        let (maker, request) = (who.into(), request.into());
        pot.fund.right = Some(Right { maker, request, day, orders: pot.waiting, counted: pot.counted });
        self.next.reserved = (name.into(), pot.waiting);
        *self.see(Key::Fund(name.into()))? = Some(Value::Fund(Box::new(pot)));
        *self.see(request_key)? = Some(Value::Request(name.into()));
        Ok(())
    }

    fn assign(&mut self, id: &str) -> Result<(), Refusal> {
        let mut order = self.order_in(id, Phase::Funding)?;
        let (name, left) = self.next.reserved.clone();
        let right = self.pot(&order.fund)?.and_then(|pot| Some((pot.fund.right?.maker, pot.fund.due)));
        let (Some((maker, due)), 1..) = (right.filter(|_| order.fund == name), left) else {
            return no(Code::Rule, format!("{id} isn't in the fund that was reserved"));
        };
        (order.claim.phase, order.claim.by, order.fund_ends) = (Phase::Offered, maker, due);
        self.next.reserved = if left == 1 { Default::default() } else { (name, left - 1) };
        self.put_order(id, order)
    }

    /// With a name it happens only once.
    fn once(&mut self, name: &[&str], claim: Claim) -> Result<(), Refusal> {
        let Some(name) = name.first() else { return Ok(()) };
        if self.find(name)?.is_some() {
            return no(Code::Rule, format!("{name} is done already, or something else"));
        }
        self.put_order(name, Order::of(Claim { phase: Phase::Given, ..claim }))
    }

    fn can_prove(&mut self, proof: &str) -> Result<(), Refusal> {
        let is_hex = |c: u8| c.is_ascii_digit() || (b'a'..=b'f').contains(&c);
        let Some((kind, hash)) = proof.split_once('-') else { return Ok(()) };
        if hash.len() != 64 || !hash.bytes().all(is_hex) {
            return no(Code::Rule, format!("{proof} has no hash: 64 of 0-9 and a-f"));
        }
        if kind == "check" && self.see(Key::Check(hash.into()))?.is_none() {
            return no(Code::Rule, format!("the program of {proof} isn't here"));
        }
        Ok(())
    }

    fn hand_over(&mut self, to: &str, mut part: Purse) -> Result<(), Refusal> {
        let charge = part.take(fee(part.sum())).unwrap_or_default();
        add(&mut self.next.fees, charge);
        self.give(to, part)
    }

    /// Out of what goes to the fees, a judge gets as much as the fee on the reward.
    fn pay_judge(&mut self, fees: &mut Purse, who: &str, reward: u64) -> Result<(), Refusal> {
        let part = fees.take(fee(reward).min(fees.sum())).unwrap_or_default();
        self.give(who, part)
    }

    fn pay(&mut self, id: &str, mut order: Order) -> Result<(), Refusal> {
        let claim = &mut order.claim;
        let (charge, part) = std::mem::take(&mut claim.reward).split_fee();
        claim.paid_free = u32::try_from(part.free).map_err(|_| Fault::TooLarge)?;
        add(&mut self.next.fees, charge);
        self.give(&claim.by, part)?;
        self.give(&claim.by, std::mem::take(&mut claim.bond))?;
        claim.phase = Phase::Paid;
        self.put_order(id, order)
    }

    fn cancel(&mut self, id: &str, who: &str) -> Result<(), Refusal> {
        let mut order = self.order(id)?;
        let claim = &mut order.claim;
        let is_offered = claim.phase == Phase::Offered;
        if !is_offered && claim.phase != Phase::Funding {
            return no(Code::Rule, format!("{id} is {:?}, not Offered", claim.phase));
        }
        let may_refuse = claim.proof.is_empty()
            && (claim.by.is_empty()
                || self.person(&claim.by)?.purse.sum() < bond(claim.amount)
                || self.person(&claim.payer)?.undecided > 0);
        if who != claim.payer && !(who == claim.by && may_refuse) {
            return no(Code::Rule, format!("{who} can't cancel {id}"));
        }
        if is_offered && !order.fund.is_empty() {
            return no(Code::Rule, format!("{} reserved {id} with a fund", claim.by));
        }
        let is_late = is_offered && !claim.by.is_empty() && !may_refuse && self.next.day > claim.since;
        (claim.phase, claim.since) = (if is_late { Phase::Ignored } else { Phase::Cancelled }, self.next.day);
        self.give(&claim.payer, std::mem::take(&mut claim.reward))?;
        self.put_order(id, order)
    }

    fn dispute(&mut self, event: &str, id: &str, who: &str) -> Result<(), Refusal> {
        let day = self.next.day;
        let mut order = self.order_in(id, if event == "dispute" { Phase::Open } else { Phase::Disputed })?;
        let claim = &mut order.claim;
        if event == "dispute" {
            let has_lapsed = !claim.disputed_by.is_empty() && claim.judged_by.is_empty();
            if who == claim.by || has_lapsed && who != claim.payer {
                return no(Code::Rule, format!("{who} can't dispute {id}"));
            }
            claim.stake = self.take(who, claim.amount)?;
            (claim.phase, claim.since, claim.disputed_by) = (Phase::Disputed, day, who.into());
            return self.put_order(id, order);
        }
        let people = [&claim.payer, &claim.by, &claim.disputed_by].map(Name::clone);
        if people.iter().any(|name| name == who) || !self.person(who)?.judges {
            return no(Code::Rule, format!("{who} can't judge {id}"));
        }
        // Whether there is another judge: all of them, less those who can't be it.
        let mut out = 1;
        for (i, name) in people.iter().enumerate() {
            out += u64::from(!people[..i].contains(name) && self.person(name)?.judges);
        }
        let has_others = self.tree.root().sums.judges > out;
        if claim.judged_by == who && has_others {
            return no(Code::Rule, format!("{who} has judged {id}, and now it needs another judge"));
        }
        if event == "clear" {
            let (mut charge, part) = std::mem::take(&mut claim.stake).split_fee();
            self.give(&claim.by, part)?;
            self.pay_judge(&mut charge, who, claim.amount)?;
            add(&mut self.next.fees, charge);
            (claim.phase, claim.since) = (Phase::Open, day);
            (claim.judged_by, claim.is_doubted) = (who.into(), false);
        } else if has_others && !claim.is_doubted {
            (claim.judged_by, claim.is_doubted, claim.since) = (who.into(), true, day);
        } else {
            let judges = [Name::from(who), claim.judged_by.clone()];
            self.refute(claim, &judges[..1 + usize::from(claim.is_doubted)])?;
        }
        self.put_order(id, order)
    }

    fn refute(&mut self, claim: &mut Claim, judges: &[Name]) -> Result<(), Refusal> {
        let mut bond = std::mem::take(&mut claim.bond);
        let part = bond.take(claim.amount.min(bond.sum())).unwrap_or_default();
        self.give(&claim.payer, std::mem::take(&mut claim.reward))?;
        self.hand_over(&claim.payer, part)?;
        self.give(&claim.disputed_by, std::mem::take(&mut claim.stake))?;
        for judge in judges {
            self.pay_judge(&mut bond, judge, claim.amount)?;
        }
        add(&mut self.next.fees, bond);
        (claim.phase, claim.since) = (Phase::Refuted, self.next.day);
        Ok(())
    }

    /// Nobody said anything more until this day.
    fn settle(&mut self, id: &str) -> Result<(), Refusal> {
        let mut order = self.order(id)?;
        let day = self.next.day;
        if order.ends() != Some(day) {
            return no(Code::Rule, format!("{id} doesn't end on day {day}"));
        }
        let claim = &mut order.claim;
        if matches!(claim.phase, Phase::Funding | Phase::Offered) {
            self.give(&claim.payer, std::mem::take(&mut claim.reward))?;
            claim.phase = if claim.phase == Phase::Funding { Phase::Cancelled } else { Phase::Ignored };
            claim.since = day;
        } else if claim.is_doubted {
            let judge = claim.judged_by.clone();
            self.refute(claim, &[judge])?;
        } else if claim.phase == Phase::Open {
            (claim.amount, claim.since) = (claim.reward.sum(), day);
            return self.pay(id, order);
        } else {
            self.give(&claim.disputed_by, std::mem::take(&mut claim.stake))?;
            if claim.disputed_by == claim.payer {
                self.give(&claim.payer, std::mem::take(&mut claim.reward))?;
                self.give(&claim.by, std::mem::take(&mut claim.bond))?;
                claim.phase = Phase::Lapsed;
            } else {
                claim.judged_by = Name::default();
                claim.phase = Phase::Open;
            }
            claim.since = day;
        }
        self.put_order(id, order)
    }

    fn expire(&mut self, key: &Key) -> Result<(), Refusal> {
        if !self.next.is_season {
            return no(Code::Rule, "no season ends");
        }
        let mut free = 0;
        match key {
            Key::Person(who) => {
                let mut person = self.person(who)?;
                free = std::mem::take(&mut person.purse.free);
                self.put_person(who, person)?;
            }
            Key::Order(id) => {
                let mut order = self.order(id)?;
                let claim = &mut order.claim;
                for purse in [&mut claim.reward, &mut claim.bond, &mut claim.stake] {
                    free += std::mem::take(&mut purse.free);
                }
                match claim.phase {
                    // What a fund gave to its maker goes on with less.
                    Phase::Offered if !order.fund.is_empty() => claim.amount = claim.reward.earned,
                    Phase::Offered | Phase::Funding => {
                        self.give(&claim.payer, std::mem::take(&mut claim.reward))?;
                        (claim.phase, claim.since) = (Phase::Cancelled, self.next.day);
                    }
                    _ => {}
                }
                self.put_order(id, order)?;
            }
            _ => {}
        }
        if free == 0 {
            return no(Code::Rule, "nothing here ends");
        }
        self.next.expired.free += free;
        Ok(())
    }
}

fn is_undecided(claim: &Claim) -> bool {
    matches!(claim.phase, Phase::Disputed | Phase::Lapsed) && claim.disputed_by == claim.payer
}

fn add(purse: &mut Purse, part: Purse) {
    *purse = Purse { free: purse.free + part.free, earned: purse.earned + part.earned };
}

fn is_right(proof: &str, content: &[u8], program: &[u8]) -> Result<bool, Refusal> {
    let Some(hash) = proof.strip_prefix("check-") else {
        return Ok(proof.strip_prefix("sha256-") == Some(check::hash(content).as_str()));
    };
    if check::hash(program) != hash {
        return no(Code::Missing, format!("the witness brings no program of {proof}"));
    }
    check::accepts(program, content).map_err(|why| Refusal { code: Code::Rule, why })
}

fn split(line: &str) -> (&str, Option<&str>) {
    let line = line.trim_end_matches('\r');
    match line.len().checked_sub(130).and_then(|at| line.split_at_checked(at)) {
        Some((statement, rest)) if rest.starts_with(" ~") && rest.bytes().skip(2).all(|b| b.is_ascii_hexdigit()) => {
            (statement, Some(&rest[2..]))
        }
        _ => (line, None),
    }
}

fn is_key(statement: &str) -> bool {
    statement.split_whitespace().next() == Some("key")
}

fn parse_key(statement: &str, by: &impl Signatures) -> Result<(Name, Hash), Refusal> {
    let words: Vec<&str> = statement.split_whitespace().take(5).collect();
    let ["key", name, key, _] = words[..] else {
        return no(Code::Signature, "a key is written `key NAME KEY ID`");
    };
    let is_name = !name.starts_with('.') && events::name(name, events::NAME).is_ok();
    match from_hex(key).filter(|key| is_name && by.is_key(key)) {
        Some(key) => Ok((name.into(), key)),
        None => no(Code::Signature, format!("the key of {name} isn't one")),
    }
}

fn from_hex<const N: usize>(hex: &str) -> Option<[u8; N]> {
    check::bytes(hex).ok()?.try_into().ok()
}

/// Who keeps the whole state, and shows of it what each step touches.
#[derive(Default)]
pub struct Holder {
    at: Checkpoint,
    pub(crate) tree: Tree,
    programs: BTreeMap<String, Vec<u8>>,
    /// The orders that wait in funds, by fund.
    waiting: BTreeSet<(Name, Name)>,
}

struct Trusted;

impl Signatures for Trusted {
    fn is_key(&self, _: &Hash) -> bool {
        true
    }

    fn is_signed(&self, _: &Hash, _: &[u8], _: &[u8; 64]) -> bool {
        true
    }
}

impl Holder {
    /// From a ledger that was read as a whole, and its text: the start, and the way on after what isn't covered.
    pub fn of(ledger: &Ledger, text: &str, signatures: &impl Signatures) -> Result<Self, Refusal> {
        if !text.is_empty() && !text.ends_with('\n') {
            return no(Code::Malformed, "the last line has no end");
        }
        let mut people = BTreeMap::<Name, Person>::new();
        let (mut tree, mut waiting, mut backers) = (Tree::default(), BTreeSet::new(), BTreeMap::new());
        let mut pots: BTreeMap<Name, Pot> =
            ledger.funds.from("").map(|(name, fund)| (name.into(), Pot { fund, ..Pot::default() })).collect();
        for (id, claim) in ledger.claims() {
            if is_undecided(&claim) {
                people.entry(claim.payer.clone()).or_default().undecided += 1;
            }
            let mut order = Order { fund: ledger.fund_of(&id).unwrap_or_default(), ..Order::of(claim) };
            let (claim, pot) = (&order.claim, pots.get_mut(&order.fund));
            if let Some(pot) = pot.filter(|_| !claim.phase.is_over()) {
                order.fund_ends = pot.fund.ends();
                if claim.phase == Phase::Funding {
                    pot.waiting += 1;
                    pot.counted += counted(claim.reward);
                    *backers.entry((order.fund.clone(), claim.payer.clone())).or_insert(0) += 1;
                    waiting.insert((order.fund.clone(), Name::from(&id)));
                }
            }
            tree.set(Key::Order(id.into()), Some(Value::Order(Box::new(order))))?;
        }
        for ((fund, payer), orders) in backers {
            tree.set(Key::Backer(fund, payer), Some(Value::Backer(orders)))?;
        }
        for (name, pot) in pots {
            if let Some(Right { maker, request, .. }) = &pot.fund.right {
                tree.set(Key::Request(maker.clone(), request.clone()), Some(Value::Request(name.clone())))?;
            }
            tree.set(Key::Fund(name), Some(Value::Fund(Box::new(pot))))?;
        }
        for (place, purse) in ledger.places() {
            if let Place::Person(who) = place {
                people.entry(who).or_default().purse = purse;
            }
        }
        for judge in &ledger.judges {
            people.entry(judge.into()).or_default().judges = true;
        }
        let (mut keys, mut seasons) = (Keys::Open, 0);
        for line in text.lines() {
            let (statement, _) = split(line);
            seasons += u64::from(statement.split('#').next().is_some_and(|words| words.trim() == "season"));
            if is_key(statement) {
                let (name, key) = parse_key(statement, signatures)?;
                if keys == Keys::Open {
                    keys = Keys::Admin(name.clone());
                }
                people.entry(name).or_default().key = Some(key);
            } else if keys == Keys::Open
                && !statement.trim_start().is_empty()
                && !statement.trim_start().starts_with('#')
            {
                keys = Keys::Nobody;
            }
        }
        for (who, person) in people {
            tree.set(Key::Person(who), Some(Value::Person(person)))?;
        }
        let mut programs = BTreeMap::new();
        for (hash, program) in &ledger.checks {
            tree.set(Key::Check(hash.into()), Some(Value::Check))?;
            programs.insert(hash.clone(), check::bytes(program).map_err(|why| Refusal { code: Code::Malformed, why })?);
        }
        let at = Checkpoint {
            first: text.split_once('\n').map_or(Hash::default(), |(line, _)| Sha256::digest(line).into()),
            text: Sha256::new_with_prefix(text),
            length: text.len() as u64,
            keys,
            day: ledger.day,
            seasons,
            is_season: false,
            reserved: Default::default(),
            issued: ledger.issued,
            fees: ledger.fees,
            expired: ledger.expired,
            withdrawn: ledger.withdrawn,
            root: tree.root(),
        };
        Ok(Self { at, tree, programs, waiting })
    }

    pub fn checkpoint(&self) -> &Checkpoint {
        &self.at
    }

    /// A step that has to come before the next line. The totals lead to it.
    pub fn pending(&self) -> Option<Step> {
        if self.at.reserved.1 > 0 {
            let start = (self.at.reserved.0.clone(), Name::default());
            return self.waiting.range(start..).next().map(|(_, id)| Step::Assign(id.clone()));
        }
        if let Some(Key::Order(id)) = self.tree.find(|sums| sums.ends.is_some_and(|day| day <= self.at.day)) {
            return Some(Step::Settle(id.clone()));
        }
        let key = self.at.is_season.then(|| self.tree.find(|sums| sums.held.free + sums.escrow.free > 0));
        key.flatten().map(|key| Step::Expire(key.clone()))
    }

    /// The witness for a step, which this takes as well. It gives out only what passes the check.
    pub fn step(&mut self, step: &Step, signatures: &impl Signatures) -> Result<Vec<u8>, Refusal> {
        let (witness, after) = self.show(step)?;
        let next = self.at.check(step, &witness, signatures)?;
        for (key, value) in &after.seen {
            if let (Key::Order(id), Some(Value::Order(order))) = (key, value)
                && !order.fund.is_empty()
            {
                let place = (order.fund.clone(), id.clone());
                if order.claim.phase == Phase::Funding {
                    self.waiting.insert(place);
                } else {
                    self.waiting.remove(&place);
                }
            }
        }
        after.commit(&mut self.tree)?;
        if let Step::Line(line) = step
            && let Ok(["check", program]) = events::words_in(&EVENTS, split(line).0, &mut [""; 8]).as_deref()
            && let Ok(program) = check::bytes(program)
        {
            self.programs.insert(check::hash(&program), program);
        }
        self.at = next;
        Ok(witness)
    }

    fn show(&self, step: &Step) -> Result<(Vec<u8>, Edits), Refusal> {
        let program = self.program(step).unwrap_or_default();
        let after = Book::after(&self.at, &self.tree, step, program, &Trusted)?;
        let mut paths: Vec<Hash> = after.seen.keys().map(Key::path).collect();
        paths.sort_unstable();
        let mut witness = Vec::new();
        write_number(&mut witness, program.len() as u64);
        witness.extend(program);
        let removes =
            after.seen.iter().any(|(key, value)| value.is_none() && matches!(self.tree.get(key), Ok(Some(_))));
        self.tree.show(&paths, removes, 0, &mut witness);
        Ok((witness, after))
    }

    fn program(&self, step: &Step) -> Option<&[u8]> {
        let Step::Line(line) = step else { return None };
        let mut fields = [""; 8];
        let ["prove", id, ..] = events::words_in(&EVENTS, split(line).0, &mut fields).ok()?[..] else { return None };
        let Ok(Some(Value::Order(order))) = self.tree.get(&Key::Order(id.into())) else { return None };
        self.programs.get(order.claim.proof.strip_prefix("check-")?).map(Vec::as_slice)
    }
}
