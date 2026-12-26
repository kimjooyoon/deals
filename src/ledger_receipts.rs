use super::*;

pub(super) struct Payment {
    pub(super) by: Name,
    pub(super) payer: Name,
    pub(super) reward: Purse,
    pub(super) bond: Purse,
}

impl Payment {
    pub(super) fn new(claim: Claim) -> Self {
        debug_assert_eq!(claim.phase, Phase::Paid);
        debug_assert_eq!(claim.amount, claim.reward.sum());
        debug_assert_eq!(claim.stake, Purse::default());
        Self { by: claim.by, payer: claim.payer, reward: claim.reward, bond: claim.bond }
    }
}

pub(super) enum Archived<'a> {
    Single(Option<lines::Prepared<Receipt>>),
    Next(&'a mut lines::Ready<Receipt>),
}

impl Archived<'_> {
    pub(super) fn commit(&mut self, over: &mut Log<Receipt>, id: &str, groups: [&str; 3]) -> Prior<Receipt> {
        match self {
            Self::Single(one) => over.commit_with_history(id, groups, one.take().expect("archived"), 0),
            Self::Next(ready) => over.commit_next_with_history(id, groups, ready, 0),
        }
    }
}

pub(super) enum Ending {
    Pay(Payment),
    Other(Box<Claim>),
}

#[derive(Serialize, Deserialize)]
pub(super) struct Receipt<N = Name> {
    pub(super) phase: Phase,
    pub(super) is_doubted: bool,
    pub(super) by: N,
    pub(super) payer: N,
    pub(super) amount: u64,
    pub(super) paid_free: u32,
    pub(super) offered: u64,
    pub(super) since: u64,
    pub(super) details: Option<ReceiptDetails<N>>,
}

#[derive(Default, Serialize, Deserialize)]
pub(super) struct ReceiptDetails<N> {
    pub(super) disputed_by: N,
    pub(super) judged_by: N,
    pub(super) proof: N,
    pub(super) content: Option<u64>,
}

impl From<Claim> for Receipt {
    fn from(c: Claim) -> Self {
        let details = if c.disputed_by.is_empty() && c.judged_by.is_empty() && c.proof.is_empty() && c.content.is_none()
        {
            None
        } else {
            Some(ReceiptDetails {
                disputed_by: c.disputed_by,
                judged_by: c.judged_by,
                proof: c.proof,
                content: c.content,
            })
        };
        Self {
            phase: c.phase,
            is_doubted: c.is_doubted,
            by: c.by,
            payer: c.payer,
            amount: c.amount,
            paid_free: c.paid_free,
            offered: c.offered,
            since: c.since,
            details,
        }
    }
}

impl<N: Default> From<Receipt<N>> for Claim<N> {
    fn from(r: Receipt<N>) -> Self {
        let ReceiptDetails { disputed_by, judged_by, proof, content } = r.details.unwrap_or_default();
        Self {
            phase: r.phase,
            is_doubted: r.is_doubted,
            by: r.by,
            payer: r.payer,
            amount: r.amount,
            paid_free: r.paid_free,
            offered: r.offered,
            since: r.since,
            disputed_by,
            judged_by,
            proof,
            content,
            ..Self::default()
        }
    }
}

impl Claim {
    pub(super) fn archive<R>(
        &mut self,
        prepare: impl FnOnce(&Receipt) -> Result<R, String>,
    ) -> Result<Option<R>, String> {
        if !self.phase.is_over() {
            return Ok(None);
        }
        #[cfg(test)]
        archive_fault()?;
        if self.phase == Phase::Paid {
            self.paid_free =
                u32::try_from(self.reward.split_fee().1.free).map_err(|_| "Reward exceeds receipt limit")?;
        }
        let held = (self.reward, self.bond, self.stake);
        let receipt = Receipt::from(std::mem::take(self));
        let record = prepare(&receipt);
        *self = receipt.into();
        (self.reward, self.bond, self.stake) = held;
        record.map(Some)
    }

    pub(crate) fn ending(mut self, day: u64) -> Self {
        self.since = day;
        self.phase = match self.phase {
            Phase::Offered | Phase::Funding => Phase::Cancelled,
            _ if self.is_doubted => Phase::Refuted,
            Phase::Disputed if self.disputed_by != self.payer => {
                self.judged_by = Name::default();
                Phase::Open
            }
            Phase::Disputed => Phase::Lapsed,
            _ => {
                self.amount = self.reward.sum();
                Phase::Paid
            }
        };
        self
    }
}
