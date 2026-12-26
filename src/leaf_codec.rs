use super::*;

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
    pub(super) fn plus(&self, other: &Self) -> Result<Self, Fault> {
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

    pub(super) fn write(&self, out: &mut Vec<u8>) {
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

impl Root {
    pub(crate) fn write(&self, out: &mut Vec<u8>) {
        out.extend(self.hash);
        self.sums.write(out);
    }

    pub(crate) fn read(from: &mut Reader) -> Result<Self, Fault> {
        Ok(Self { hash: from.hash()?, sums: Sums::read(from)? })
    }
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

impl Leaf {
    pub(super) fn new(ledger: &Hash, key: Key, value: Value) -> Self {
        let mut bytes = vec![b'V'];
        key.write(&mut bytes);
        value.write(&mut bytes);
        let mut leaf = Self::closed(key.path(ledger), Sha256::digest(bytes).into(), value.sums());
        leaf.shown = Some((key, value));
        leaf
    }

    pub(super) fn closed(path: Hash, content: Hash, sums: Sums) -> Self {
        let hash = Sha256::new_with_prefix(b"L").chain_update(path).chain_update(content).finalize().into();
        Self { root: Root { hash, sums }, path, content, shown: None }
    }

    /// What it says of the key that has its path.
    pub(super) fn open(&self, key: &Key) -> Result<&Value, Fault> {
        match &self.shown {
            Some((there, value)) if there == key => Ok(value),
            Some(_) => Err(Fault::Collision),
            None => Err(Fault::Missing),
        }
    }

    pub(super) fn write(&self, is_open: bool, out: &mut Vec<u8>) {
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

impl Tree {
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
}
