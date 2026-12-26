use super::*;

#[derive(Default, Clone, Serialize, Deserialize)]
pub(super) struct Purchases {
    pub(super) jobs: u64,
    pub(super) gross: u64,
    pub(super) last: Option<u64>,
}

impl Purchases {
    pub(super) fn record(&mut self, claim: &Claim) {
        if claim.phase == Phase::Paid {
            self.payment(claim.amount, claim.since);
        }
    }

    pub(super) fn payment(&mut self, amount: u64, day: u64) {
        if amount > 0 {
            self.jobs += 1;
            self.gross += amount;
            self.last = self.last.max(Some(day));
        }
    }
}

pub(super) struct ActivityWatch {
    pub(super) token: String,
    pub(super) names: String,
    pub(super) slots: Vec<ActivitySlot>,
    pub(super) order: Vec<usize>,
    pub(super) width: usize,
    pub(super) len: usize,
    pub(super) pending: Vec<usize>,
}

pub(super) struct ActivitySlot {
    end: usize,
    through: usize,
    pub(super) last: Activity,
    pub(super) pending: bool,
}

impl ActivityWatch {
    pub(super) fn payer(&self, i: usize) -> &str {
        let start = if i == 0 { 0 } else { self.slots[i - 1].end };
        &self.names[start..self.slots[i].end]
    }

    pub(super) fn mark(&mut self, who: &str) {
        if let Some(i) = watch_index(who, self.slots.len(), |i| self.payer(i))
            && !self.slots[i].pending
        {
            self.pending.push(i);
            self.slots[i].pending = true;
        }
    }
}

impl Ledger {
    pub fn activity(&self, payer: &str) -> Activity {
        let totals = self.purchase_totals(payer);
        let purse = self.people.get(payer).unwrap_or_default();
        (totals.jobs, totals.gross, totals.last, purse.free, purse.earned)
    }

    pub fn watch_activity(&self, payers: &[&str], revision: &str) -> (String, Vec<Activity>) {
        use sha2::{Digest, Sha256};
        let mut hash = Sha256::new();
        hash.update(b"activity:");
        hash.update((revision.len() as u64).to_le_bytes());
        hash.update(revision);
        for &payer in payers {
            hash.update((payer.len() as u64).to_le_bytes());
            hash.update(payer);
        }
        let len = payers.len();
        let width = watch_period(payers);
        let block = &payers[..width];
        let order = watch_order(block);
        let position = |i: usize| if order.is_empty() { i } else { order[i] };
        let mut rows = vec![Activity::default(); len];
        let (mut count, mut bytes) = (0, 0);
        for i in 0..width {
            let payer = block[position(i)];
            if i == 0 || payer != block[position(i - 1)] {
                count += 1;
                bytes += payer.len();
            }
        }
        let mut names = String::with_capacity(bytes);
        let mut slots = Vec::with_capacity(count);
        let mut i = 0;
        while i < width {
            let payer = block[position(i)];
            names.push_str(payer);
            let last = self.activity(payer);
            while i < width && block[position(i)] == payer {
                rows[position(i)] = last;
                i += 1;
            }
            slots.push(ActivitySlot { end: names.len(), through: i, last, pending: false });
        }
        if width < len {
            let (first, rest) = rows.split_at_mut(width);
            for copy in rest.chunks_exact_mut(width) {
                copy.copy_from_slice(first);
            }
        }
        let token = lines::to_hex(&hash.finalize());
        *self.activity_watch.lock().unwrap() = Some(Box::new(ActivityWatch {
            token: token.clone(),
            names,
            slots,
            order,
            width,
            len,
            pending: Vec::new(),
        }));
        (token, rows)
    }

    pub(super) fn mark_activity(&mut self, who: &str) {
        if let Some(watch) = self.activity_watch.get_mut().unwrap() {
            watch.mark(who);
        }
        self.sessions.get_mut().unwrap().push(who, WatchEdit::Activity);
    }

    pub fn activity_changes(&self, token: &str, revision: &str) -> Option<(String, Vec<(usize, Activity)>)> {
        let mut guard = self.activity_watch.lock().unwrap();
        let watch = guard.as_mut().filter(|w| w.token == token)?;
        let mut changes = Vec::new();
        while let Some(i) = watch.pending.pop() {
            let row = self.activity(watch.payer(i));
            let start = if i == 0 { 0 } else { watch.slots[i - 1].through };
            let slot = &mut watch.slots[i];
            slot.pending = false;
            if row != slot.last {
                slot.last = row;
                for j in start..slot.through {
                    let pos = if watch.order.is_empty() { j } else { watch.order[j] };
                    changes.extend((pos..watch.len).step_by(watch.width).map(|k| (k, row)));
                }
            }
        }
        if !changes.is_empty() {
            changes.sort_unstable_by_key(|x| x.0);
            watch.token = check::hash(format!("{}:{revision}", watch.token).as_bytes());
        }
        Some((watch.token.clone(), changes))
    }
}

impl Ledger {
    pub fn bought(&self, payer: &str) -> impl Iterator<Item = (String, Claim)> {
        self.over.of(0, payer).map(|(id, r)| (id, r.into()))
    }

    fn purchase_totals(&self, payer: &str) -> Purchases {
        self.purchases.get(payer).unwrap_or_else(|| {
            let mut totals = Purchases::default();
            if let Some((_, claim)) = self.bought(payer).next() {
                totals.record(&claim);
            }
            totals
        })
    }

    pub fn committed(&self, payer: &str) -> u64 {
        self.committed.get(payer).unwrap_or(0)
    }

    pub fn usage(&self, payer: &str) -> lines::Value {
        let totals = self.purchase_totals(payer);
        lines::json!({"payer":payer,"day":self.day,"paid_jobs":totals.jobs,"gross_rewards":totals.gross,"last_paid_day":totals.last})
    }

    pub fn ordered<'a>(&'a self, maker: &str, product: &str) -> impl Iterator<Item = (String, Claim)> + use<'a> {
        self.over.of(2, &name!("{maker} {product}")).map(|(id, r)| (id, r.into()))
    }

    pub fn last_order(&self, payer: &str, maker: &str, product: &str) -> Option<Phase> {
        let mut purchases = self.over.rows_of(0, payer);
        let mut orders = self.over.rows_of(2, &name!("{maker} {product}"));
        while let (Some(mut purchase), Some(mut order)) = (purchases.next(), orders.next()) {
            for _ in 0..16 {
                match purchase.cmp(&order) {
                    std::cmp::Ordering::Greater => purchase = purchases.next()?,
                    std::cmp::Ordering::Less => order = orders.next()?,
                    std::cmp::Ordering::Equal => break,
                }
            }
            let (id, receipt) = self.over.entry_view::<Receipt<&str>>(purchase.min(order))?;
            if receipt.payer == payer
                && receipt.by == maker
                && Self::suffix(id) == product
                && matches!(receipt.phase, Phase::Paid | Phase::Ignored | Phase::Refuted)
            {
                return Some(receipt.phase);
            }
        }
        None
    }

    pub fn failed(&self, maker: &str, product: &str) -> u64 {
        self.lost.get(&name!("{maker} {product}")).unwrap_or(0)
    }

    pub fn undecided(&self, payer: &str) -> u64 {
        self.undecided.get(payer).unwrap_or(0)
    }

    pub fn lost(&self, maker: &str) -> u64 {
        self.lost.get(maker).unwrap_or(0)
    }

    pub fn called(&self, start: &str) -> impl Iterator<Item = (String, Claim)> {
        let is_called =
            move |id: &str| id.strip_prefix(start).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'));
        let open = self.open.from(start).take_while(move |(id, _)| id.starts_with(start));
        let open = open.map(|(id, claim)| (id.to_string(), claim));
        open.chain(self.over.of(1, first(start)).map(|(id, r)| (id, r.into()))).filter(move |(id, _)| is_called(id))
    }
}
