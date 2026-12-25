//! A set of leaves under one hash, whose every node carries the totals of what is below it.
//! A witness is the same tree with most of it cut off: what is left of a branch is its hash and its totals, and of a leaf
//! that is only beside the way, its path as well. So what others put beside a way takes the same room whatever they write.

use lines::Name;
use lines::events::{LONG_NAME, NAME};
use sha2::{Digest, Sha256};

use crate::fund::{Fund, Right};
use crate::ledger::{Claim, Ledger, Phase, Purse};
use crate::local::WAYS;

pub type Hash = [u8; 32];

/// No count, day, place in the text or amount of one order is larger, so that a few of them can be added without a check.
/// What people have and what adds up over a whole ledger can be anything that the ledger itself can count.
pub(crate) const MOST: u64 = 1 << 60;
pub(crate) const DEPTH: usize = 256;

/// What one level of a way takes at most: that there are two branches, and the one beside the way.
const LEVEL_BYTES: usize = 1 + CUT_BYTES;
const CUT_BYTES: usize = 1 + 32 + SUMS_BYTES;
const SUMS_BYTES: usize = 1 + SLOTS * NUMBER_BYTES;
pub(crate) const NUMBER_BYTES: usize = 10;
/// The key and the value of an order: no other leaf is longer. A proof is `sha256-` or `check-` and 64 digits.
const LEAF_BYTES: usize = 4 + 2 * (2 + LONG_NAME) + 4 * (1 + NAME) + (1 + 71) + 12 * NUMBER_BYTES;
/// A way through all levels there can be, with the leaf at its end. Where a leaf is taken out, the branch that is left
/// beside it is opened once, to see that it isn't a leaf that moves up; or the path of that leaf is shown.
pub(crate) const WAY_BYTES: usize = DEPTH * LEVEL_BYTES + LEVEL_BYTES + LEAF_BYTES;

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

    fn of([free, earned, set_free, set_earned, judges, ends]: [u64; SLOTS]) -> Self {
        let (held, escrow) = (Purse { free, earned }, Purse { free: set_free, earned: set_earned });
        Self { held, escrow, judges, ends: Some(ends).filter(|day| *day > 0) }
    }

    /// Each of these is a part of what was issued, so that it fits wherever the ledger itself goes on.
    fn plus(&self, other: &Self) -> Result<Self, Fault> {
        Ok(Self {
            held: self.held.plus(other.held).ok_or(Fault::TooLarge)?,
            escrow: self.escrow.plus(other.escrow).ok_or(Fault::TooLarge)?,
            judges: self.judges.checked_add(other.judges).ok_or(Fault::TooLarge)?,
            ends: [self.ends, other.ends].into_iter().flatten().min(),
        })
    }

    pub(crate) fn has_free(&self) -> bool {
        self.held.free > 0 || self.escrow.free > 0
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
                *value = from.total()?;
            }
        }
        Ok(Self::of(values))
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
    /// Where it is in the tree of this ledger. Names that come close to another are found by trying many, and with the
    /// ledger in the path such work is of no use for any other.
    pub(crate) fn path(&self, ledger: &Hash) -> Hash {
        let mut bytes = vec![b'K'];
        bytes.extend(ledger);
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
                let purse = from.totals()?;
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
                let [waiting, counted] = [from.number()?, from.total()?];
                let right = if from.byte()? == 0 {
                    None
                } else {
                    let (maker, request) = (from.text()?, from.text()?);
                    let [day, orders, counted] = [from.number()?, from.number()?, from.total()?];
                    Some(Right { maker, request, day, orders, counted })
                };
                let fund = Fund { proof, by, target, closes, due, right };
                Ok(Self::Fund(Box::new(Pot { fund, waiting, counted })))
            }
            Key::Backer(..) => Ok(Self::Backer(from.number()?)),
            Key::Request(..) => Ok(Self::Request(from.text()?)),
        }
    }

    fn sums(&self) -> Sums {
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
    /// The hash of the key and the value.
    content: Hash,
    /// Nothing if the leaf is only beside a way. That its path is another shows that a key isn't there, and is all it
    /// takes to put a leaf beside it or to move it up.
    shown: Option<(Key, Value)>,
}

impl Leaf {
    fn new(ledger: &Hash, key: Key, value: Value) -> Self {
        let mut bytes = vec![b'V'];
        key.write(&mut bytes);
        value.write(&mut bytes);
        let mut leaf = Self::closed(key.path(ledger), Sha256::digest(bytes).into(), value.sums());
        leaf.shown = Some((key, value));
        leaf
    }

    fn closed(path: Hash, content: Hash, sums: Sums) -> Self {
        let hash = Sha256::new_with_prefix(b"L").chain_update(path).chain_update(content).finalize().into();
        Self { root: Root { hash, sums }, path, content, shown: None }
    }

    /// What it says of the key that has its path.
    fn open(&self, key: &Key) -> Result<&Value, Fault> {
        match &self.shown {
            Some((there, value)) if there == key => Ok(value),
            Some(_) => Err(Fault::Collision),
            None => Err(Fault::Missing),
        }
    }

    fn write(&self, is_open: bool, out: &mut Vec<u8>) {
        match self.shown.as_ref().filter(|_| is_open) {
            Some((key, value)) => {
                out.push(1);
                key.write(out);
                value.write(out);
            }
            None => {
                out.push(4);
                out.extend(self.path);
                out.extend(self.content);
                self.root.sums.write(out);
            }
        }
    }
}

/// The path of a key that a step touches, and whether a leaf is there after the step.
pub(crate) type Touched = (Hash, bool);

pub(crate) struct Node {
    /// Nothing only while `apply` writes.
    root: Option<Root>,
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
            Self::Node(node) => node.root.expect("apply sums up what it has written"),
            Self::Cut(root) => **root,
        }
    }

    fn node(root: Option<Root>, children: [Tree; 2]) -> Self {
        Self::Node(Box::new(Node { root, children }))
    }

    fn sum_up(children: &[Tree; 2]) -> Result<Root, Fault> {
        let [left, right] = [children[0].root(), children[1].root()];
        let mut bytes = Vec::with_capacity(192);
        bytes.push(b'N');
        left.write(&mut bytes);
        right.write(&mut bytes);
        Ok(Root { hash: Sha256::digest(bytes).into(), sums: left.sums.plus(&right.sums)? })
    }

    fn seal(&mut self) -> Result<(), Fault> {
        if let Self::Node(node) = self
            && node.root.is_none()
        {
            node.children.iter_mut().try_for_each(Self::seal)?;
            node.root = Some(Self::sum_up(&node.children)?);
        }
        Ok(())
    }

    pub fn get(&self, ledger: &Hash, key: &Key) -> Result<Option<&Value>, Fault> {
        let (path, mut tree) = (key.path(ledger), self);
        for depth in 0..=DEPTH {
            match tree {
                Self::Empty => return Ok(None),
                Self::Leaf(leaf) if leaf.path == path => return leaf.open(key).map(Some),
                Self::Leaf(_) => return Ok(None),
                Self::Node(node) if depth < DEPTH => tree = &node.children[bit(&path, depth)],
                Self::Node(_) => break,
                Self::Cut(_) => return Err(Fault::Missing),
            }
        }
        Err(Fault::Malformed)
    }

    /// Writes all that a step changes, and then sums up once: halfway, what one gives to another would count for both, and
    /// that can be more than there may be. What is taken out comes last: `show` counts on it. After an error the tree is
    /// of no more use.
    pub fn apply(
        &mut self,
        ledger: &Hash,
        changes: impl IntoIterator<Item = (Key, Option<Value>)>,
    ) -> Result<(), Fault> {
        let mut gone = Vec::new();
        for (key, value) in changes {
            match value {
                Some(value) => self.put(Leaf::new(ledger, key, value), 0)?,
                None => gone.push(key),
            }
        }
        for key in gone {
            self.remove(&key.path(ledger), &key, 0)?;
        }
        self.seal()
    }

    fn put(&mut self, leaf: Leaf, depth: usize) -> Result<(), Fault> {
        match std::mem::take(self) {
            Self::Empty => *self = Self::Leaf(Box::new(leaf)),
            Self::Leaf(there) if there.path == leaf.path => {
                if let Some((key, _)) = &leaf.shown {
                    there.open(key)?;
                }
                *self = Self::Leaf(Box::new(leaf));
            }
            // Only under a root that somebody made up is a leaf where its path doesn't lead.
            Self::Leaf(_) if depth >= DEPTH => return Err(Fault::Malformed),
            Self::Leaf(there) => {
                let (old, new) = (bit(&there.path, depth), bit(&leaf.path, depth));
                let mut children = [Self::Empty, Self::Empty];
                children[old] = Self::Leaf(there);
                children[new].put(leaf, depth + 1)?;
                *self = Self::node(None, children);
            }
            Self::Node(_) if depth >= DEPTH => return Err(Fault::Malformed),
            Self::Node(mut node) => {
                node.children[bit(&leaf.path, depth)].put(leaf, depth + 1)?;
                *self = Self::node(None, node.children);
            }
            Self::Cut(_) => return Err(Fault::Missing),
        }
        Ok(())
    }

    /// A branch with one leaf is that leaf, so the same leaves always make the same tree.
    fn remove(&mut self, path: &Hash, key: &Key, depth: usize) -> Result<(), Fault> {
        match std::mem::take(self) {
            Self::Leaf(there) if there.path == *path => there.open(key).map(|_| ()),
            Self::Node(mut node) if depth < DEPTH => {
                node.children[bit(path, depth)].remove(path, key, depth + 1)?;
                *self = match node.children {
                    [Self::Empty, Self::Cut(_)] | [Self::Cut(_), Self::Empty] => return Err(Fault::Missing),
                    [Self::Empty, leaf @ Self::Leaf(_)] | [leaf @ Self::Leaf(_), Self::Empty] => leaf,
                    children => Self::node(None, children),
                };
                Ok(())
            }
            Self::Cut(_) => Err(Fault::Missing),
            _ => Err(Fault::Malformed),
        }
    }

    /// The leaves that a step touches, in the order of their paths, or what shows that they aren't there, and the rest cut
    /// off. All leaves are put in before others are taken out: then what is beside a branch matters only if nothing of
    /// that branch is left. A leaf there moves up, and anything else stays.
    pub fn show(&self, touched: &[Touched], depth: usize, out: &mut Vec<u8>) {
        match self {
            Self::Empty => out.push(0),
            Self::Leaf(leaf) if !touched.is_empty() => {
                leaf.write(touched.iter().any(|(path, _)| *path == leaf.path), out);
            }
            Self::Node(node) if !touched.is_empty() => {
                out.push(2);
                let (left, right) = touched.split_at(touched.partition_point(|(path, _)| bit(path, depth) == 0));
                let [one, other] = &node.children;
                for (branch, mine, beside, others) in [(one, left, other, right), (other, right, one, left)] {
                    if mine.is_empty() && beside.is_emptied(others, depth + 1) {
                        branch.show_kind(out);
                    } else {
                        branch.show(mine, depth + 1, out);
                    }
                }
            }
            _ => {
                out.push(3);
                self.root().write(out);
            }
        }
    }

    fn show_kind(&self, out: &mut Vec<u8>) {
        match self {
            Self::Leaf(leaf) => leaf.write(false, out),
            Self::Node(node) => {
                out.push(2);
                node.children.iter().for_each(|child| child.show(&[], 0, out));
            }
            _ => self.show(&[], 0, out),
        }
    }

    /// Whether a step takes out all that is here.
    fn is_emptied(&self, touched: &[Touched], depth: usize) -> bool {
        !matches!(self, Self::Empty) && touched.iter().all(|(_, stays)| !stays) && self.is_all_of(touched, depth)
    }

    fn is_all_of(&self, touched: &[Touched], depth: usize) -> bool {
        match self {
            Self::Empty => true,
            Self::Leaf(leaf) => touched.iter().any(|(path, _)| *path == leaf.path),
            Self::Node(node) if !touched.is_empty() => {
                let (left, right) = touched.split_at(touched.partition_point(|(path, _)| bit(path, depth) == 0));
                node.children[0].is_all_of(left, depth + 1) && node.children[1].is_all_of(right, depth + 1)
            }
            _ => false,
        }
    }

    /// Reads no more branches than the ways of a step can have levels: each takes a hash, and only a byte to ask for it.
    pub fn read(from: &mut Reader, ledger: &Hash, depth: usize) -> Result<Self, Fault> {
        Self::read_part(from, ledger, depth, &mut (WAYS * (DEPTH + 1)))
    }

    fn read_part(from: &mut Reader, ledger: &Hash, depth: usize, room: &mut usize) -> Result<Self, Fault> {
        match from.byte()? {
            0 => Ok(Self::Empty),
            1 => {
                let key = Key::read(from)?;
                let value = Value::read(&key, from)?;
                Ok(Self::Leaf(Box::new(Leaf::new(ledger, key, value))))
            }
            4 => Ok(Self::Leaf(Box::new(Leaf::closed(from.hash()?, from.hash()?, Sums::read(from)?)))),
            2 if depth < DEPTH && *room > 0 => {
                *room -= 1;
                let left = Self::read_part(from, ledger, depth + 1, room)?;
                let children = [left, Self::read_part(from, ledger, depth + 1, room)?];
                Ok(Self::node(Some(Self::sum_up(&children)?), children))
            }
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
    pub fn set(&mut self, ledger: &Hash, key: Key, value: Option<Value>) -> Result<(), Fault> {
        self.apply(ledger, [(key, value)])
    }

    /// A leaf of nobody knows what, as others could put it there if they found a name for this path.
    #[cfg(test)]
    pub fn put_beside(&mut self, path: Hash, sums: Sums) {
        self.put(Leaf::closed(path, path, sums), 0).and_then(|()| self.seal()).unwrap();
    }

    #[cfg(test)]
    pub fn each(&self, see: &mut impl FnMut(&Key, &Value)) {
        match self {
            Self::Leaf(leaf) => leaf.shown.iter().for_each(|(key, value)| see(key, value)),
            Self::Node(node) => node.children.iter().for_each(|child| child.each(see)),
            _ => {}
        }
    }

    /// A leaf that counts for something, found by the totals alone.
    pub fn find(&self, counts: impl Fn(&Sums) -> bool) -> Option<&Key> {
        let mut tree = self;
        loop {
            match tree {
                Self::Leaf(leaf) => return leaf.shown.as_ref().filter(|_| counts(&leaf.root.sums)).map(|(key, _)| key),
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

/// Reads what somebody else wrote: it can be anything, but every number is written in one way only, and every name is
/// short.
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

    /// One of which a few can be added without a check.
    pub fn number(&mut self) -> Result<u64, Fault> {
        self.total().and_then(|n| if n <= MOST { Ok(n) } else { Err(Fault::Malformed) })
    }

    /// Whatever a ledger can count.
    pub fn total(&mut self) -> Result<u64, Fault> {
        let mut n = 0;
        for shift in (0..64).step_by(7) {
            let byte = self.byte()?;
            n |= u64::from(byte & 127) << shift;
            if byte < 128 {
                // The tenth byte has room for one bit, and a last byte of nothing would be a second way to write it.
                let is_right = (shift < 63 || byte < 2) && (shift == 0 || byte > 0);
                return if is_right { Ok(n) } else { Err(Fault::Malformed) };
            }
        }
        Err(Fault::Malformed)
    }

    pub fn purse(&mut self) -> Result<Purse, Fault> {
        Ok(Purse { free: self.number()?, earned: self.number()? })
    }

    pub fn totals(&mut self) -> Result<Purse, Fault> {
        Ok(Purse { free: self.total()?, earned: self.total()? })
    }

    pub fn hash(&mut self) -> Result<Hash, Fault> {
        self.bytes(32)?.try_into().map_err(|_| Fault::Malformed)
    }

    pub fn text(&mut self) -> Result<Name, Fault> {
        let length = self.number()?;
        if length > LONG_NAME as u64 {
            return Err(Fault::Malformed);
        }
        std::str::from_utf8(self.bytes(length as usize)?).map(Name::from).map_err(|_| Fault::Malformed)
    }
}
