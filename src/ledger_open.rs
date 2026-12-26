use super::*;

#[derive(Clone)]
pub(super) struct OpenRow<N = Name>(pub(super) Claim<N>);

#[derive(Serialize, Deserialize)]
enum Stored<N, C> {
    Offer { by: N, payer: N, proof: N, reward: Purse, day: u64 },
    Full(C),
}

impl Serialize for OpenRow {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let c = &self.0;
        let row = if c.phase == Phase::Offered
            && c.offered == c.since
            && c.reward.free.checked_add(c.reward.earned) == Some(c.amount)
            && c.paid_free == 0
            && c.content.is_none()
            && !c.is_doubted
            && c.disputed_by.is_empty()
            && c.judged_by.is_empty()
            && c.bond == Purse::default()
            && c.stake == Purse::default()
        {
            Stored::Offer { by: &c.by, payer: &c.payer, proof: &c.proof, reward: c.reward, day: c.since }
        } else {
            Stored::Full(c)
        };
        row.serialize(serializer)
    }
}

impl<'de, N: Deserialize<'de> + Default> Deserialize<'de> for OpenRow<N> {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Ok(Self(match Stored::deserialize(deserializer)? {
            Stored::Offer { by, payer, proof, reward, day } => Claim {
                by,
                payer,
                proof,
                reward,
                offered: day,
                since: day,
                amount: reward
                    .free
                    .checked_add(reward.earned)
                    .ok_or_else(|| serde::de::Error::custom("invalid offer reward"))?,
                ..Claim::default()
            },
            Stored::Full(c) => c,
        }))
    }
}

impl OpenRow {
    pub(super) fn borrowed(&self) -> OpenRow<&str> {
        OpenRow(self.0.borrowed())
    }
}

#[derive(Default)]
pub(super) struct OpenClaims {
    pub(super) rows: Map<OpenRow>,
    pub(super) proof_buffer: Name,
    pub(super) proofs: lines::Array<[[u8; 8]; 9]>,
    pub(super) counts: lines::Array<u64>,
    pub(super) vacant: Vec<usize>,
    pub(super) recent: HashSet<u64>,
    pub(super) tags: HashMap<u64, usize>,
    pub(super) hash: RandomState,
}

impl OpenClaims {
    pub(super) const RADIX: usize = (b'~' - b'!' + 1) as usize;
    pub(super) const SLOTS: usize = Self::RADIX * Self::RADIX;

    pub(super) fn proof_at(&self, slot: usize) -> &str {
        let (len, bytes) = self.proofs[slot].as_flattened().split_first().unwrap();
        std::str::from_utf8(&bytes[..*len as usize]).expect("validated proof")
    }

    pub(super) fn pack(&mut self, mut c: Claim) -> Claim {
        if c.proof.is_empty() {
            return c;
        }
        debug_assert!(c.proof.len() > 2);
        if self.tags.is_empty() && self.vacant.is_empty() {
            for i in 0..self.proofs.len() {
                if self.counts[i] == 0 {
                    self.vacant.push(i);
                } else {
                    self.tags.insert(self.hash.hash_one(self.proof_at(i)), i);
                }
            }
        }
        let tag = self.hash.hash_one(c.proof.as_str());
        let slot = if let Some(&slot) = self.tags.get(&tag) {
            if self.proof_at(slot) != c.proof.as_str() {
                return c;
            }
            slot
        } else {
            if self.proofs.len() == Self::SLOTS && self.vacant.is_empty() {
                return c;
            }
            if !self.recent.remove(&tag) {
                if self.recent.len() == Self::SLOTS {
                    let mut keep = false;
                    self.recent.retain(|_| {
                        keep = !keep;
                        keep
                    });
                }
                self.recent.insert(tag);
                return c;
            }
            let mut entry = [[0; 8]; 9];
            let bytes = entry.as_flattened_mut();
            bytes[0] = c.proof.len() as u8;
            bytes[1..=c.proof.len()].copy_from_slice(c.proof.as_bytes());
            let slot = if let Some(i) = self.vacant.pop() {
                assert_eq!(self.counts[i], 0);
                self.proofs[i] = entry;
                i
            } else {
                self.proofs.push(entry);
                self.counts.push(0);
                self.proofs.len() - 1
            };
            self.tags.insert(tag, slot);
            slot
        };
        self.proof_buffer = std::mem::take(&mut c.proof);
        self.counts[slot] += 1;
        let digits = [b'!' + (slot / Self::RADIX) as u8, b'!' + (slot % Self::RADIX) as u8];
        c.proof = std::str::from_utf8(&digits[usize::from(slot < Self::RADIX)..]).unwrap().into();
        c
    }

    pub(super) fn code(proof: &str) -> Option<usize> {
        match proof.as_bytes() {
            [code] => Some(usize::from(*code - b'!')),
            [a, b] => Some(usize::from(*a - b'!') * Self::RADIX + usize::from(*b - b'!')),
            _ => None,
        }
    }

    pub(super) fn lookup(&self, proof: &str) -> Option<&str> {
        Some(self.proof_at(Self::code(proof)?))
    }

    pub(super) fn release(&mut self, c: &Claim) {
        if let Some(slot) = Self::code(&c.proof) {
            let count = &mut self.counts[slot];
            *count -= 1;
            if *count == 0 && !self.tags.is_empty() {
                let tag = self.hash.hash_one(self.proof_at(slot));
                if self.tags.get(&tag) == Some(&slot) {
                    self.tags.remove(&tag);
                }
                self.vacant.push(slot);
            }
        }
    }

    pub(super) fn expand(&self, c: Claim) -> Claim {
        self.expand_into(c, &mut Name::default())
    }

    pub(super) fn expand_into(&self, mut c: Claim, buffer: &mut Name) -> Claim {
        if let Some(full) = self.lookup(&c.proof) {
            buffer.clear();
            buffer.push_str(full);
            c.proof = std::mem::take(buffer);
        }
        c
    }

    pub(super) fn borrow<'a>(&'a self, mut c: Claim<&'a str>) -> Claim<&'a str> {
        if let Some(full) = self.lookup(c.proof) {
            c.proof = full;
        }
        c
    }

    pub(super) fn get(&self, id: &str) -> Option<Claim> {
        self.rows.get(id).map(|c| self.expand(c.0))
    }

    pub(super) fn from<'a>(&'a self, start: &str) -> impl Iterator<Item = (&'a str, Claim)> + use<'a> {
        self.rows.from(start).map(|(id, c)| (id, self.expand(c.0)))
    }

    pub(super) fn view(&self, id: &str) -> Option<Claim<&str>> {
        self.rows.view(id, OpenRow::borrowed).expect("same claim layout").map(|c| self.borrow(c.0))
    }

    pub(super) fn views<'a>(&'a self) -> impl FnMut(&str) -> Option<Claim<&'a str>> {
        let mut read = self.rows.views(OpenRow::borrowed);
        move |id| read(id).expect("same claim layout").map(|c| self.borrow(c.0))
    }

    pub(super) fn scan_borrower<'a>(&'a self) -> impl Fn(Claim<&'a str>) -> Claim<&'a str> {
        let slots = if self.rows.scan_bound() >= 4 * self.proofs.len() {
            (0..self.proofs.len()).map(|i| self.proof_at(i)).collect::<Vec<_>>()
        } else {
            Vec::new()
        };
        move |mut c| {
            if let Some(slot) = Self::code(c.proof) {
                c.proof = slots.get(slot).copied().unwrap_or_else(|| self.proof_at(slot));
            }
            c
        }
    }

    pub(super) fn values(&self) -> impl Iterator<Item = Claim<&str>> {
        let borrow = self.scan_borrower();
        self.rows.value_views(OpenRow::borrowed).map(move |c| borrow(c.expect("same claim layout").0))
    }
}
