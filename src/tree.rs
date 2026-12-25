//! A set of leaves under one hash, whose every node carries the totals of what is below it.
//! A witness is the same tree with most of it cut off: what is left of a branch is its hash and its totals.

use lines::Name;
use sha2::{Digest, Sha256};

use crate::fund::{Fund, Right};
use crate::ledger::{Claim, Ledger, Phase, Purse};

pub type Hash = [u8; 32];

/// No amount, day or place in the text is larger, so that a few of them can be added without a check.
pub(crate) const MOST: u64 = 1 << 60;
const DEPTH: usize = 256;
const LONGEST: usize = lines::events::LONG_NAME;

#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) enum Fault {
    /// The witness leaves out something that is needed.
    Missing,
    /// It isn't written as a witness is.
    Malformed,
    TooLarge,
    /// Two keys have the same SHA-256.
    Collision,
}

/// What a branch holds in all. A rule about everything reads this at the root, and nothing has to be searched.
/// A further total is a further field here, in `values`, and in `Leaf::sums`.
#[derive(Debug, Default, Clone, Copy, PartialEq)]
pub struct Sums {
    /// What people have.
    pub held: Purse,
    /// What is set aside in orders.
    pub escrow: Purse,
    pub judges: u64,
    /// The first day on which an order ends if nobody says anything.
    pub ends: Option<u64>,
}

const SLOTS: usize = 6;

impl Sums {
    fn values(&self) -> [u64; SLOTS] {
        let Self { held, escrow, judges, ends } = *self;
        // No order ends on day 0.
        [held.free, held.earned, escrow.free, escrow.earned, judges, ends.unwrap_or(0)]
    }

    fn of([free, earned, set_free, set_earned, judges, ends]: [u64; SLOTS]) -> Result<Self, Fault> {
        if [free, earned, set_free, set_earned, judges].iter().any(|value| *value > MOST) {
            return Err(Fault::TooLarge);
        }
        let (held, escrow) = (Purse { free, earned }, Purse { free: set_free, earned: set_earned });
        Ok(Self { held, escrow, judges, ends: Some(ends).filter(|day| *day > 0) })
    }

    fn plus(&self, other: &Self) -> Result<Self, Fault> {
        let (mut values, more) = (self.values(), other.values());
        values.iter_mut().zip(more).for_each(|(value, more)| *value += more);
        let ends = [self.ends, other.ends].into_iter().flatten().min();
        values[SLOTS - 1] = ends.unwrap_or(0);
        Self::of(values)
    }

    fn write(&self, out: &mut Vec<u8>) {
        let values = self.values();
        let filled = values.iter().enumerate().filter(|(_, value)| **value > 0);
        write_number(out, filled.clone().map(|(slot, _)| 1 << slot).sum());
        filled.for_each(|(_, value)| write_number(out, *value));
    }

    fn read(from: &mut Reader) -> Result<Self, Fault> {
        let filled = from.number()?;
        if filled >> SLOTS != 0 {
            return Err(Fault::Malformed);
        }
        let mut values = [0; SLOTS];
        for (slot, value) in values.iter_mut().enumerate() {
            if filled >> slot & 1 == 1 {
                *value = from.number()?;
            }
        }
        Self::of(values)
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Root {
    pub hash: Hash,
    pub sums: Sums,
}

impl Root {
    pub(crate) fn write(&self, out: &mut Vec<u8>) {
        out.extend(self.hash);
        self.sums.write(out);
    }

    pub(crate) fn read(from: &mut Reader) -> Result<Self, Fault> {
        Ok(Self { hash: from.hash()?, sums: Sums::read(from)? })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Key {
    Person(Name),
    Order(Name),
    /// A program that was added with `check`, by its hash.
    Check(Name),
    Fund(Name),
    /// Who pays for orders that wait in a fund: the fund, and the payer.
    Backer(Name, Name),
    /// A maker, and the name of their request for a fund.
    Request(Name, Name),
}

/// All that the rules ask about somebody.
#[derive(Debug, Default, Clone, PartialEq)]
pub struct Person {
    pub purse: Purse,
    /// How many of their disputes no judge has decided.
    pub undecided: u64,
    pub judges: bool,
    pub key: Option<Hash>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Order {
    pub claim: Claim,
    /// The fund that it joined, or nothing.
    pub fund: Name,
    /// The day on which the fund gives back what it holds, if it holds anything.
    pub fund_ends: u64,
}

/// A fund, with the totals of the orders that wait in it.
#[derive(Debug, Default, Clone, PartialEq)]
pub struct Pot {
    pub fund: Fund,
    pub waiting: u64,
    pub counted: u64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Value {
    Person(Person),
    Order(Box<Order>),
    Check,
    Fund(Box<Pot>),
    /// How many of their orders wait there.
    Backer(u64),
    /// The fund that it reserved.
    Request(Name),
}

impl Key {
    pub(crate) fn path(&self) -> Hash {
        let mut bytes = vec![b'K'];
        self.write(&mut bytes);
        Sha256::digest(bytes).into()
    }

    fn write(&self, out: &mut Vec<u8>) {
        let (kind, name, second) = match self {
            Self::Person(name) => (1, name, None),
            Self::Order(name) => (2, name, None),
            Self::Check(name) => (3, name, None),
            Self::Fund(name) => (4, name, None),
            Self::Backer(name, payer) => (5, name, Some(payer)),
            Self::Request(name, request) => (6, name, Some(request)),
        };
        out.push(kind);
        write_text(out, name);
        second.into_iter().for_each(|second| write_text(out, second));
    }

    fn read(from: &mut Reader) -> Result<Self, Fault> {
        let kind = from.byte()?;
        let name = from.text()?;
        match kind {
            1 => Ok(Self::Person(name)),
            2 => Ok(Self::Order(name)),
            3 => Ok(Self::Check(name)),
            4 => Ok(Self::Fund(name)),
            5 => Ok(Self::Backer(name, from.text()?)),
            6 => Ok(Self::Request(name, from.text()?)),
            _ => Err(Fault::Malformed),
        }
    }
}

const PHASES: [Phase; 10] = [
    Phase::Offered,
    Phase::Cancelled,
    Phase::Ignored,
    Phase::Open,
    Phase::Disputed,
    Phase::Paid,
    Phase::Refuted,
    Phase::Lapsed,
    Phase::Given,
    Phase::Funding,
];

impl Value {
    fn write(&self, out: &mut Vec<u8>) {
        match self {
            Self::Person(Person { purse, undecided, judges, key }) => {
                out.push(u8::from(*judges) | u8::from(key.is_some()) << 1);
                [purse.free, purse.earned, *undecided].iter().for_each(|n| write_number(out, *n));
                out.extend(key.iter().flatten());
            }
            Self::Order(order) => {
                let Order { claim: c, fund, fund_ends } = &**order;
                out.push(c.phase as u8);
                out.push(u8::from(c.is_doubted) | u8::from(c.content.is_some()) << 1);
                let names = [&c.by, &c.payer, &c.disputed_by, &c.judged_by, &c.proof, fund];
                names.iter().for_each(|name| write_text(out, name));
                let purses = [c.reward, c.bond, c.stake].map(|purse| [purse.free, purse.earned]);
                let numbers = [c.amount, c.paid_free.into(), c.offered, c.since, *fund_ends];
                let numbers = numbers.iter().chain(purses.as_flattened()).chain(&c.content);
                numbers.for_each(|n| write_number(out, *n));
            }
            Self::Check => {}
            Self::Fund(pot) => {
                let Pot { fund: Fund { proof, by, target, closes, due, right }, waiting, counted } = &**pot;
                [proof, by].iter().for_each(|name| write_text(out, name));
                [target, closes, due, waiting, counted].iter().for_each(|n| write_number(out, **n));
                out.push(right.is_some().into());
                if let Some(Right { maker, request, day, orders, counted }) = right {
                    [maker, request].iter().for_each(|name| write_text(out, name));
                    [day, orders, counted].iter().for_each(|n| write_number(out, **n));
                }
            }
            Self::Backer(orders) => write_number(out, *orders),
            Self::Request(fund) => write_text(out, fund),
        }
    }

    fn read(key: &Key, from: &mut Reader) -> Result<Self, Fault> {
        match key {
            Key::Person(_) => {
                let flags = from.byte()?;
                let purse = from.purse()?;
                let undecided = from.number()?;
                let key = (flags & 2 != 0).then(|| from.hash()).transpose()?;
                Ok(Self::Person(Person { purse, undecided, judges: flags & 1 != 0, key }))
            }
            Key::Order(_) => {
                let phase = *PHASES.get(usize::from(from.byte()?)).ok_or(Fault::Malformed)?;
                let flags = from.byte()?;
                let [by, payer, disputed_by, judged_by, proof, fund] =
                    [from.text()?, from.text()?, from.text()?, from.text()?, from.text()?, from.text()?];
                let amount = from.number()?;
                let paid_free = u32::try_from(from.number()?).map_err(|_| Fault::Malformed)?;
                let (offered, since, fund_ends) = (from.number()?, from.number()?, from.number()?);
                let [reward, bond, stake] = [from.purse()?, from.purse()?, from.purse()?];
                let content = (flags & 2 != 0).then(|| from.number()).transpose()?;
                let is_doubted = flags & 1 != 0;
                let claim = Claim {
                    phase,
                    is_doubted,
                    by,
                    payer,
                    amount,
                    paid_free,
                    disputed_by,
                    judged_by,
                    reward,
                    bond,
                    stake,
                    proof,
                    content,
                    offered,
                    since,
                };
                Ok(Self::Order(Box::new(Order { claim, fund, fund_ends })))
            }
            Key::Check(_) => Ok(Self::Check),
            Key::Fund(_) => {
                let (proof, by) = (from.text()?, from.text()?);
                let [target, closes, due] = [from.number()?, from.number()?, from.number()?];
                let [waiting, counted] = [from.number()?, from.number()?];
                let right = if from.byte()? == 0 {
                    None
                } else {
                    let (maker, request) = (from.text()?, from.text()?);
                    let [day, orders, counted] = [from.number()?, from.number()?, from.number()?];
                    Some(Right { maker, request, day, orders, counted })
                };
                let fund = Fund { proof, by, target, closes, due, right };
                Ok(Self::Fund(Box::new(Pot { fund, waiting, counted })))
            }
            Key::Backer(..) => Ok(Self::Backer(from.number()?)),
            Key::Request(..) => Ok(Self::Request(from.text()?)),
        }
    }

    fn sums(&self) -> Result<Sums, Fault> {
        let mut sums = Sums::default();
        match self {
            Self::Person(person) => (sums.held, sums.judges) = (person.purse, person.judges.into()),
            Self::Order(order) => {
                let c = &order.claim;
                let sum = |part: fn(&Purse) -> u64| [&c.reward, &c.bond, &c.stake].map(part).iter().sum();
                sums.escrow = Purse { free: sum(|p| p.free), earned: sum(|p| p.earned) };
                sums.ends = order.ends();
            }
            Self::Check | Self::Fund(_) | Self::Backer(_) | Self::Request(_) => {}
        }
        Sums::of(sums.values())
    }
}

impl Order {
    pub fn of(claim: Claim) -> Self {
        Self { claim, fund: Name::default(), fund_ends: 0 }
    }

    /// The day that ends it if nobody says anything.
    pub fn ends(&self) -> Option<u64> {
        match self.claim.phase {
            Phase::Open | Phase::Disputed => Some(Ledger::due(&self.claim)),
            Phase::Offered | Phase::Funding if !self.fund.is_empty() => Some(self.fund_ends),
            _ => None,
        }
    }
}

pub(crate) struct Leaf {
    root: Root,
    path: Hash,
    key: Key,
    value: Value,
}

impl Leaf {
    fn new(key: Key, value: Value) -> Result<Self, Fault> {
        let mut bytes = vec![b'L'];
        key.write(&mut bytes);
        value.write(&mut bytes);
        Ok(Self {
            root: Root { hash: Sha256::digest(bytes).into(), sums: value.sums()? },
            path: key.path(),
            key,
            value,
        })
    }
}

pub(crate) struct Node {
    root: Root,
    children: [Tree; 2],
}

#[derive(Default)]
pub(crate) enum Tree {
    #[default]
    Empty,
    Leaf(Box<Leaf>),
    Node(Box<Node>),
    /// A branch that isn't shown.
    Cut(Box<Root>),
}

fn bit(path: &Hash, depth: usize) -> usize {
    usize::from(path[depth / 8] >> (7 - depth % 8) & 1)
}

impl Tree {
    pub fn root(&self) -> Root {
        match self {
            // The hash of nothing at all: every other one is of something that starts with a letter.
            Self::Empty => Root { hash: Sha256::digest([]).into(), sums: Sums::default() },
            Self::Leaf(leaf) => leaf.root,
            Self::Node(node) => node.root,
            Self::Cut(root) => **root,
        }
    }

    fn node(children: [Tree; 2]) -> Result<Self, Fault> {
        let [left, right] = [children[0].root(), children[1].root()];
        let mut bytes = Vec::with_capacity(192);
        bytes.push(b'N');
        left.write(&mut bytes);
        right.write(&mut bytes);
        let root = Root { hash: Sha256::digest(bytes).into(), sums: left.sums.plus(&right.sums)? };
        Ok(Self::Node(Box::new(Node { root, children })))
    }

    pub fn get(&self, key: &Key) -> Result<Option<&Value>, Fault> {
        let (path, mut tree) = (key.path(), self);
        for depth in 0..=DEPTH {
            match tree {
                Self::Empty => return Ok(None),
                Self::Leaf(leaf) if leaf.key == *key => return Ok(Some(&leaf.value)),
                Self::Leaf(leaf) if leaf.path == path => return Err(Fault::Collision),
                Self::Leaf(_) => return Ok(None),
                Self::Node(node) if depth < DEPTH => tree = &node.children[bit(&path, depth)],
                Self::Node(_) => break,
                Self::Cut(_) => return Err(Fault::Missing),
            }
        }
        Err(Fault::Malformed)
    }

    /// After an error the tree is of no more use.
    pub fn set(&mut self, key: Key, value: Option<Value>) -> Result<(), Fault> {
        match value {
            Some(value) => self.put(Leaf::new(key, value)?, 0),
            None => self.remove(&key.path(), &key, 0),
        }
    }

    fn put(&mut self, leaf: Leaf, depth: usize) -> Result<(), Fault> {
        match std::mem::take(self) {
            Self::Empty => *self = Self::Leaf(Box::new(leaf)),
            Self::Leaf(there) if there.key == leaf.key => *self = Self::Leaf(Box::new(leaf)),
            Self::Leaf(there) if there.path == leaf.path => return Err(Fault::Collision),
            Self::Leaf(there) => {
                let (old, new) = (bit(&there.path, depth), bit(&leaf.path, depth));
                let mut children = [Self::Empty, Self::Empty];
                children[old] = Self::Leaf(there);
                children[new].put(leaf, depth + 1)?;
                *self = Self::node(children)?;
            }
            Self::Node(_) if depth >= DEPTH => return Err(Fault::Malformed),
            Self::Node(mut node) => {
                node.children[bit(&leaf.path, depth)].put(leaf, depth + 1)?;
                *self = Self::node(node.children)?;
            }
            Self::Cut(_) => return Err(Fault::Missing),
        }
        Ok(())
    }

    /// A branch with one leaf is that leaf, so the same leaves always make the same tree.
    fn remove(&mut self, path: &Hash, key: &Key, depth: usize) -> Result<(), Fault> {
        match std::mem::take(self) {
            Self::Leaf(there) if there.key == *key => Ok(()),
            Self::Node(mut node) if depth < DEPTH => {
                node.children[bit(path, depth)].remove(path, key, depth + 1)?;
                *self = match node.children {
                    [Self::Empty, Self::Cut(_)] | [Self::Cut(_), Self::Empty] => return Err(Fault::Missing),
                    [Self::Empty, leaf @ Self::Leaf(_)] | [leaf @ Self::Leaf(_), Self::Empty] => leaf,
                    children => Self::node(children)?,
                };
                Ok(())
            }
            Self::Cut(_) => Err(Fault::Missing),
            _ => Err(Fault::Malformed),
        }
    }

    /// The leaves with these paths, or what shows that they aren't there, and the rest cut off.
    /// To remove a leaf, one has to see what kind of tree is beside it: `beside` shows that too.
    pub fn show(&self, paths: &[Hash], beside: bool, depth: usize, out: &mut Vec<u8>) {
        match self {
            Self::Empty => out.push(0),
            Self::Leaf(leaf) if beside || !paths.is_empty() => {
                out.push(1);
                leaf.key.write(out);
                leaf.value.write(out);
            }
            Self::Node(node) if beside || !paths.is_empty() => {
                out.push(2);
                let (left, right) = paths.split_at(paths.partition_point(|path| bit(path, depth) == 0));
                let beside = beside && !paths.is_empty();
                node.children[0].show(left, beside, depth + 1, out);
                node.children[1].show(right, beside, depth + 1, out);
            }
            _ => {
                out.push(3);
                self.root().write(out);
            }
        }
    }

    pub fn read(from: &mut Reader, depth: usize) -> Result<Self, Fault> {
        match from.byte()? {
            0 => Ok(Self::Empty),
            1 => {
                let key = Key::read(from)?;
                let value = Value::read(&key, from)?;
                Ok(Self::Leaf(Box::new(Leaf::new(key, value)?)))
            }
            2 if depth < DEPTH => Self::node([Self::read(from, depth + 1)?, Self::read(from, depth + 1)?]),
            3 => {
                let root = Root::read(from)?;
                // Taken for a branch, an empty one would keep the leaf beside it from moving up.
                if root.hash == Self::Empty.root().hash {
                    return Err(Fault::Malformed);
                }
                Ok(Self::Cut(Box::new(root)))
            }
            _ => Err(Fault::Malformed),
        }
    }

    #[cfg(test)]
    pub fn each(&self, see: &mut impl FnMut(&Key, &Value)) {
        match self {
            Self::Leaf(leaf) => see(&leaf.key, &leaf.value),
            Self::Node(node) => node.children.iter().for_each(|child| child.each(see)),
            _ => {}
        }
    }

    /// A leaf that counts for something, found by the totals alone.
    pub fn find(&self, counts: impl Fn(&Sums) -> bool) -> Option<&Key> {
        let mut tree = self;
        loop {
            match tree {
                Self::Leaf(leaf) => return counts(&leaf.root.sums).then_some(&leaf.key),
                Self::Node(node) => tree = node.children.iter().find(|child| counts(&child.root().sums))?,
                _ => return None,
            }
        }
    }
}

pub(crate) fn write_number(out: &mut Vec<u8>, mut n: u64) {
    while n >= 128 {
        out.push(n as u8 | 128);
        n >>= 7;
    }
    out.push(n as u8);
}

pub(crate) fn write_text(out: &mut Vec<u8>, text: &str) {
    write_number(out, text.len() as u64);
    out.extend(text.as_bytes());
}

/// Reads what somebody else wrote: it can be anything, but every number is at most `MOST`, and every name short.
pub(crate) struct Reader<'a>(pub &'a [u8]);

impl<'a> Reader<'a> {
    pub fn bytes(&mut self, n: usize) -> Result<&'a [u8], Fault> {
        let (bytes, rest) = self.0.split_at_checked(n).ok_or(Fault::Malformed)?;
        self.0 = rest;
        Ok(bytes)
    }

    pub fn byte(&mut self) -> Result<u8, Fault> {
        self.bytes(1).map(|byte| byte[0])
    }

    pub fn number(&mut self) -> Result<u64, Fault> {
        let mut n = 0;
        for shift in (0..63).step_by(7) {
            let byte = self.byte()?;
            n |= u64::from(byte & 127) << shift;
            if byte < 128 {
                return if n <= MOST { Ok(n) } else { Err(Fault::Malformed) };
            }
        }
        Err(Fault::Malformed)
    }

    pub fn purse(&mut self) -> Result<Purse, Fault> {
        Ok(Purse { free: self.number()?, earned: self.number()? })
    }

    pub fn hash(&mut self) -> Result<Hash, Fault> {
        self.bytes(32)?.try_into().map_err(|_| Fault::Malformed)
    }

    pub fn text(&mut self) -> Result<Name, Fault> {
        let length = self.number()?;
        if length > LONGEST as u64 {
            return Err(Fault::Malformed);
        }
        std::str::from_utf8(self.bytes(length as usize)?).map(Name::from).map_err(|_| Fault::Malformed)
    }
}
