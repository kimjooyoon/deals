use super::*;

pub(super) const EXACT_HISTORY: usize = 512;

impl PartialEq for ExactMarker {
    fn eq(&self, other: &Self) -> bool {
        self.1 == other.1 && std::sync::Arc::ptr_eq(&self.0, &other.0)
    }
}

pub(super) struct Skipped {
    pub(super) exact: bool,
    pub(super) who: Name,
    pub(super) first: Name,
    pub(super) through: Name,
    pub(super) count: usize,
    pub(super) costs: std::ops::Range<u64>,
}

impl Skipped {
    pub(super) fn contains(&self, id: &str, c: &Claim) -> bool {
        c.phase == Phase::Offered && !c.proof.is_empty() && (c.by.is_empty() || c.by == self.who) && {
            let key = name!("{} {id}", price_key(c.amount));
            self.first <= key && key <= self.through
        }
    }
}

pub(super) struct OfferWatch {
    pub(super) revision: String,
    pub(super) added: BTreeSet<Name>,
    pub(super) removed: BTreeSet<Name>,
    /// What an append took out of `added`, and with true out of `removed`, in case it fails.
    undone: Vec<(Name, bool)>,
    /// Where the lines before that append end.
    pub(super) append: u64,
}

impl OfferWatch {
    fn begin(&mut self, append: u64) {
        if self.append != append {
            self.undone.clear();
            self.append = append;
        }
    }

    /// The news of an append that failed: `ledger` has the lines before it, which end at `append`.
    /// Whether the reader was told of an offer has not changed. So what the ledger has decides.
    pub(super) fn resume(&mut self, ledger: &Ledger, append: u64) {
        self.begin(append);
        let added = std::mem::take(&mut self.added).into_iter().map(|id| (id, false));
        let removed = std::mem::take(&mut self.removed).into_iter().map(|id| (id, true));
        for (id, is_told) in added.chain(removed).chain(std::mem::take(&mut self.undone)) {
            let is_there = ledger.open.view(&id).is_some_and(|claim| claim.phase == Phase::Offered);
            match (is_told, is_there) {
                (false, true) => _ = self.added.insert(id),
                (true, false) => _ = self.removed.insert(id),
                _ => {}
            }
        }
    }
}

impl Ledger {
    pub fn exact_marker(&self, who: &str) -> ExactMarker {
        let mut marker = self.exact_marker.lock().unwrap();
        if let Some(current) = marker.as_ref()
            && current.0.as_ref() == who
        {
            return current.clone();
        }
        marker.insert(ExactMarker(who.into(), 0)).clone()
    }

    pub fn exact_changes_since(
        &self,
        previous: &ExactMarker,
    ) -> Option<impl Iterator<Item = ExactChange> + Clone + '_> {
        let guard = self.exact_marker.lock().unwrap();
        let current = guard.as_ref()?;
        if !std::sync::Arc::ptr_eq(&current.0, &previous.0) {
            return None;
        }
        let count = usize::try_from(current.1.checked_sub(previous.1)?).ok()?;
        let start = self.exact_changes.len().checked_sub(count)?;
        Some(self.exact_changes.range(start..).copied())
    }

    pub(super) fn exact_offer_changed(&mut self, claim: &Claim, added: bool) {
        let marker = self.exact_marker.get_mut().unwrap();
        let Some(current) = marker else { return };
        let proof = self.open.lookup(&claim.proof).unwrap_or(&claim.proof);
        if !proof.starts_with("sha256-")
            || claim.payer.as_str() == current.0.as_ref()
            || (!claim.by.is_empty() && claim.by.as_str() != current.0.as_ref())
        {
            return;
        }
        if current.1 == u64::MAX {
            *marker = None;
            return;
        }
        current.1 += 1;
        let maker = current.0.clone();
        let earned = claim.reward.split_fee().1.earned;
        let payout = if earned > 0 && self.paid_source(&maker, proof).is_some() { earned } else { 0 };
        if self.exact_changes.len() == EXACT_HISTORY {
            self.exact_changes.pop_front();
        }
        let payout = u32::try_from(payout).expect("offer amount is at most one billion");
        self.exact_changes.push_back(if added { ExactChange::Added(payout) } else { ExactChange::Removed(payout) });
    }

    pub fn offer_changes(&self, since: Option<&str>, current: &str) -> Option<(BTreeSet<Name>, BTreeSet<Name>)> {
        let mut guard = self.offers_since.lock().unwrap();
        if let Some(expected) = since {
            let watch = guard.as_mut().filter(|w| w.revision == expected)?;
            current.clone_into(&mut watch.revision);
            watch.undone = Vec::new();
            return Some((std::mem::take(&mut watch.added), std::mem::take(&mut watch.removed)));
        }
        *guard = Some(Box::new(OfferWatch {
            revision: current.to_owned(),
            added: BTreeSet::new(),
            removed: BTreeSet::new(),
            undone: Vec::new(),
            append: u64::MAX,
        }));
        Some(Default::default())
    }

    /// Where the lines before the append end that is being tried.
    pub(super) fn append(&self) -> Option<u64> {
        if let Some(Text::Supposed(_, end, _)) = &self.text { Some(*end) } else { None }
    }

    pub(super) fn offer_changed(&mut self, id: &Name, added: bool) {
        let append = self.append();
        if self.outgrown_offers.as_ref().is_some_and(|watch| Some(watch.append) != append) {
            self.outgrown_offers = None;
        }
        Self::edit_offers(self.offers_since.get_mut().unwrap(), &mut self.outgrown_offers, id, added, append);
        let sessions = self.sessions.get_mut().unwrap();
        if sessions.append.map(|(end, _)| end) != append {
            sessions.append = append.map(|end| (end, sessions.edits.len()));
        }
        sessions.push(id, WatchEdit::Offer(added));
    }

    pub(super) fn edit_offers(
        slot: &mut Option<Box<OfferWatch>>,
        outgrown: &mut Option<Box<OfferWatch>>,
        id: &Name,
        added: bool,
        append: Option<u64>,
    ) {
        let Some(watch) = slot else { return };
        let opposite = if added { &mut watch.removed } else { &mut watch.added };
        if let Some(id) = opposite.take(id) {
            if let Some(end) = append {
                watch.begin(end);
                watch.undone.push((id, added));
            }
            return;
        }
        if watch.added.len() + watch.removed.len() == 1024 {
            if let Some(end) = append {
                watch.begin(end);
                *outgrown = slot.take();
            }
            *slot = None;
        } else if added {
            watch.added.insert(id.clone());
        } else {
            watch.removed.insert(id.clone());
        }
    }

    pub(super) fn inserted_offer(&mut self, id: &str, c: &Claim) {
        let Some(range) = self.skipped.get_mut().unwrap().as_ref() else { return };
        if !range.contains(id, c) {
            return;
        }
        let who = range.who.clone();
        let earned = c.reward.split_fee().1.earned;
        let available = c.payer != who && earned > 0 && self.paid_source(&who, &c.proof).is_some();
        let range = self.skipped.get_mut().unwrap().as_mut().unwrap();
        if available {
            range.costs.start = range.costs.start.max(earned);
        }
        range.count += 1;
    }
}
