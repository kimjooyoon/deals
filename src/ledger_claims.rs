use super::*;

impl Purse {
    pub fn sum(self) -> u64 {
        self.free + self.earned
    }

    /// Nothing if it is more than a ledger can count, at which the ledger itself stops.
    pub(crate) fn plus(self, other: Purse) -> Option<Purse> {
        Some(Purse { free: self.free.checked_add(other.free)?, earned: self.earned.checked_add(other.earned)? })
    }

    pub fn split_fee(mut self) -> (Purse, Purse) {
        let charge = self.take(fee(self.sum())).unwrap_or_default();
        (charge, self)
    }

    pub(crate) fn take(&mut self, amount: u64) -> Option<Purse> {
        let free = amount.min(self.free);
        let part = Purse { free, earned: amount - free };
        *self = Purse { free: self.free - free, earned: self.earned.checked_sub(part.earned)? };
        Some(part)
    }
}

impl Phase {
    pub(super) const ALL: [Self; 10] = [
        Self::Offered,
        Self::Cancelled,
        Self::Ignored,
        Self::Open,
        Self::Disputed,
        Self::Paid,
        Self::Refuted,
        Self::Lapsed,
        Self::Given,
        Self::Funding,
    ];

    pub(super) fn bucket(self, doubted: bool) -> usize {
        if self == Self::Disputed && doubted { Self::ALL.len() } else { self as usize }
    }

    pub fn is_over(self) -> bool {
        !matches!(self, Phase::Offered | Phase::Funding | Phase::Open | Phase::Disputed)
    }
}

impl Claim {
    pub(super) fn borrowed(&self) -> Claim<&str> {
        Claim {
            by: &self.by,
            payer: &self.payer,
            amount: self.amount,
            paid_free: self.paid_free,
            disputed_by: &self.disputed_by,
            judged_by: &self.judged_by,
            is_doubted: self.is_doubted,
            reward: self.reward,
            bond: self.bond,
            stake: self.stake,
            proof: &self.proof,
            phase: self.phase,
            content: self.content,
            offered: self.offered,
            since: self.since,
        }
    }
}

impl<N> Claim<N> {
    pub fn payout(&self) -> Option<Purse> {
        (self.phase == Phase::Paid).then(|| {
            let free = u64::from(self.paid_free);
            Purse { free, earned: self.amount - fee(self.amount) - free }
        })
    }
}

impl Claim {
    pub(crate) fn people(&self) -> [&Name; 3] {
        [&self.payer, &self.by, &self.disputed_by]
    }

    pub(super) fn places(&self, id: &str) -> [(Place, Purse); 3] {
        [
            (Place::Reward(id.into()), self.reward),
            (Place::Bond(id.into()), self.bond),
            (Place::Stake(id.into()), self.stake),
        ]
    }

    pub(super) fn held(&mut self, place: &Place) -> Option<&mut Purse> {
        match place {
            Place::Reward(_) => Some(&mut self.reward),
            Place::Bond(_) => Some(&mut self.bond),
            Place::Stake(_) => Some(&mut self.stake),
            _ => None,
        }
    }

    pub(super) fn deadline(&self) -> Option<u64> {
        matches!(self.phase, Phase::Open | Phase::Disputed).then(|| Ledger::due(self))
    }

    pub(super) fn due(&self, id: &str) -> Option<Name> {
        self.deadline().map(|day| name!("due {day:010} {id}"))
    }

    pub(super) fn lists(&self, id: &str) -> Vec<Name> {
        let mut lists = Vec::with_capacity(5);
        self.each_list(id, &mut |key| lists.push(name!("{key}")));
        lists
    }

    pub(super) fn each_list(&self, id: &str, add: &mut dyn FnMut(std::fmt::Arguments<'_>)) {
        let people = self.people().into_iter().filter(|who| !who.is_empty());
        for who in people {
            add(format_args!("a {who} {id}"));
        }
        match self.phase {
            Phase::Offered => {
                let day = self.since + if self.by.is_empty() { WINDOW } else { 1 };
                if day < 100 {
                    add(format_args!("m {} /{day:02} {id}", self.payer));
                } else {
                    add(format_args!("m {} {day:010} {id}", self.payer));
                }
                let dear = price_key(self.amount);
                add(format_args!("o {dear} {id}"));
                match (&*self.by, &*self.proof) {
                    ("", "") => add(format_args!("w {dear} {id}")),
                    ("", _) => add(format_args!("p {dear} {id}")),
                    (by, "") => add(format_args!("f {by} {dear} {id}")),
                    (by, _) => add(format_args!("v {by} {dear} {id}")),
                }
            }
            Phase::Open => add(format_args!("m {} /00 {id}", self.payer)),
            Phase::Disputed => {
                let due = Ledger::due(self);
                add(format_args!("disputes {due:010} {id}"));
                if self.disputed_by != self.payer {
                    add(format_args!("m {} /00 {id}", self.payer));
                }
                for who in BTreeSet::from(self.people()) {
                    add(format_args!("in {who} {due:010} {id}"));
                }
            }
            _ => {}
        }
    }
}

impl Ledger {
    pub fn due<N>(claim: &Claim<N>) -> u64 {
        claim.since + if claim.phase == Phase::Disputed && !claim.is_doubted { JUDGE_WINDOW } else { WINDOW }
    }
}

pub fn fee(amount: u64) -> u64 {
    (amount * FEE_PERCENT).div_ceil(100)
}

pub fn is_proof(word: &str) -> bool {
    word.starts_with("sha256-") || word.starts_with("check-")
}

pub fn least() -> u64 {
    (1..).find(|amount| *amount > fee(*amount)).expect("the fee is less than all")
}

pub fn bond(reward: u64) -> u64 {
    reward * BOND_MULTIPLE
}

pub(crate) fn amount(digits: &str) -> Result<u64, String> {
    let wrong = || format!("{digits} isn't a whole number from 1 to 1000000000");
    digits.parse().ok().filter(|n| (1..=1_000_000_000).contains(n)).ok_or_else(wrong)
}
