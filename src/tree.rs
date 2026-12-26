//! A set of leaves under one hash, whose every node carries the totals of what is below it.
//! A witness is the same tree with most of it cut off: what is left of a branch is its hash and its totals, and of a leaf
//! that is only beside the way, its path as well. So what others put beside a way takes the same room whatever they write.

#[path = "leaf_codec.rs"]
mod codec;
pub(crate) use codec::{Reader, write_number, write_text};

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

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Root {
    pub hash: Hash,
    pub sums: Sums,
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
