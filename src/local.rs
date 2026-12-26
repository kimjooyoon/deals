//! Checks one step of a ledger against a checkpoint, without the ledger: with a witness of what the step touches.
//! What a step may cost has a bound, however large the ledger is and whatever names others choose. So `day` and `season`
//! only open the day or the season; each claim that ends and everybody whose tokens end is a step of its own, and the
//! totals at the root say when none is left.

#[path = "local_holder.rs"]
mod holder;
#[path = "local_statements.rs"]
mod statements;
use statements::{is_key, new_key};
#[path = "local_settlement.rs"]
mod settlement;
use settlement::{add, is_undecided, sum};

use std::collections::{BTreeMap, BTreeSet};

use lines::{Name, Signer, events, is_signed, key_of, split_signature, to_hex};
use sha2::digest::common::hazmat::SerializableState;
use sha2::{Digest, Sha256};

use crate::check;
use crate::fund::{Fund, Right, counted};
use crate::ledger::{Claim, EVENTS, Ledger, Phase, Place, Purse, amount, bond, fee, is_proof};
use crate::rules::PROOF_BYTES;
use crate::tree::{Fault, Hash, Key, MOST, Order, Person, Pot, Reader, Root, Sums, Touched, Tree, Value};
use crate::tree::{NUMBER_BYTES, WAY_BYTES, write_number, write_text};

/// The most keys that one step touches: with a `refute` an order, its payer, its maker, who disputed it, and two judges.
pub(crate) const WAYS: usize = 6;
/// No step that is right needs more, whatever others have put beside its ways: this has room for all levels that a way can
/// have, and for the program of a proof.
pub const WITNESS_BYTES: usize = NUMBER_BYTES + PROOF_BYTES as usize + WAYS * WAY_BYTES;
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
    pub(crate) first: Hash,
    text: Sha256,
    pub(crate) length: u64,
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

pub(crate) const FORM: &[u8] = b"Cdeals 1\n";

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
        let [issued, fees, expired, withdrawn] = [from.totals()?, from.totals()?, from.totals()?, from.totals()?];
        let root = Root::read(&mut from)?;
        let purses = Self { issued, fees, expired, withdrawn, root, ..Self::default() };
        let read = Self { first, text, length, keys, day, seasons, is_season, reserved, ..purses };
        // One checkpoint is written in one way only, and its hash has counted the blocks of the text.
        let is_counted = read.text.serialize()[32..40] == (length / 64).to_le_bytes();
        if is_counted && read.bytes() == bytes { Ok(read) } else { Err(Fault::Malformed.into()) }
    }

    /// Whether the next line can come. Else orders have to be settled or assigned first, or free tokens ended.
    /// The totals tell that nothing was left out: no order ends today, nothing is free, no order waits.
    pub fn is_finished(&self) -> bool {
        !self.is_season && self.reserved.1 == 0 && self.root.sums.ends.is_none_or(|day| day > self.day)
    }

    /// The checkpoint after one step, if the ledger would accept it. The witness may come from anybody.
    pub fn check(&self, step: &Step, witness: &[u8]) -> Result<Self, Refusal> {
        if witness.len() > WITNESS_BYTES {
            return no(Code::TooLarge, format!("a witness has at most {WITNESS_BYTES} bytes"));
        }
        let mut from = Reader(witness);
        let length = from.number()?.min(u64::from(u32::MAX)) as usize;
        let program = from.bytes(length)?;
        let mut tree = Tree::read(&mut from, &self.first, 0)?;
        if !from.0.is_empty() {
            return Err(Fault::Malformed.into());
        }
        if tree.root() != self.root {
            return no(Code::OtherState, "the witness is of another state");
        }
        let after = Book::after(self, &tree, step, program)?;
        after.commit(&mut tree)
    }

    /// Everything that was issued is with somebody, set aside, or gone: counted from both sides.
    fn is_balanced(&self) -> bool {
        let Sums { held, escrow, .. } = self.root.sums;
        let places = [escrow, self.fees, self.expired, self.withdrawn];
        places.into_iter().try_fold(held, Purse::plus) == Some(self.issued)
    }
}

/// What a step has read, and as it leaves it.
struct Book<'a> {
    tree: &'a Tree,
    seen: BTreeMap<Key, Option<Value>>,
    next: Checkpoint,
}

pub(crate) struct Edits {
    seen: BTreeMap<Key, Option<Value>>,
    next: Checkpoint,
}

impl<'a> Book<'a> {
    fn after(before: &Checkpoint, tree: &'a Tree, step: &Step, program: &[u8]) -> Result<Edits, Refusal> {
        let mut book = Self { tree, seen: BTreeMap::new(), next: before.clone() };
        match step {
            Step::Line(line) => book.line(line, program)?,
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
                let value = self.tree.get(&self.next.first, place.key())?.cloned();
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
        let change = |n: u64, by: u64| {
            let changed = if is_in { n.checked_add(by) } else { Some(n.saturating_sub(by)) };
            changed.ok_or(Fault::TooLarge)
        };
        let mut pot = self.pot(fund)?.unwrap_or_default();
        (pot.waiting, pot.counted) = (change(pot.waiting, 1)?, change(pot.counted, counts)?);
        *self.see(Key::Fund(fund.clone()))? = Some(Value::Fund(Box::new(pot)));
        let orders = change(self.waiting(fund, payer)?, 1)?;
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
        if part == Purse::default() {
            return Ok(());
        }
        let mut person = self.person(who)?;
        add(&mut person.purse, part)?;
        sum(person.purse)?;
        self.put_person(who, person)
    }

    /// The free tokens go first.
    fn take(&mut self, who: &str, amount: u64) -> Result<Purse, Refusal> {
        let mut person = self.person(who)?;
        let has = sum(person.purse)?;
        let Some(part) = person.purse.take(amount) else {
            return no(Code::Rule, format!("{who} has only {has} of {amount}"));
        };
        self.put_person(who, person)?;
        Ok(part)
    }
}

/// Who keeps the whole state, and shows of it what each step touches.
#[derive(Default)]
pub struct Holder {
    pub(crate) at: Checkpoint,
    pub(crate) tree: Tree,
    programs: BTreeMap<String, Vec<u8>>,
    /// The orders that wait in funds, by fund.
    waiting: BTreeSet<(Name, Name)>,
}
