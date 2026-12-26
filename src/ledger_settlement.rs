use super::*;

impl Ledger {
    fn put(&mut self, place: &Place, about: &mut Option<(Name, Claim)>, change: impl Fn(&mut Purse)) {
        match place {
            Place::Person(who) => {
                self.mark_activity(who);
                self.people.update(who.clone(), |there| {
                    let mut purse = there.unwrap_or_default();
                    change(&mut purse);
                    *there = Some(purse).filter(|purse| purse.sum() > 0);
                })
            }
            Place::Reward(id) | Place::Bond(id) | Place::Stake(id) => match about {
                Some((name, claim)) if name == id => claim.held(place).into_iter().for_each(change),
                _ => self.open.rows.update(id.clone(), |claim| {
                    claim.iter_mut().filter_map(|claim| claim.0.held(place)).for_each(change);
                }),
            },
            Place::Fees => change(&mut self.state.fees),
            Place::Expired => change(&mut self.state.expired),
            Place::Withdrawn => change(&mut self.state.withdrawn),
        }
    }
}

impl Ledger {
    pub(super) fn end(id: &str, claim: Claim) -> Change {
        let moves = match claim.phase {
            Phase::Offered => Vec::new(),
            Phase::Cancelled | Phase::Ignored => {
                vec![(Place::Reward(id.into()), Place::Person(claim.payer.clone()), claim.reward)]
            }
            Phase::Refuted => refute(id, &claim, &[&claim.judged_by]),
            Phase::Open => vec![(Place::Stake(id.into()), Place::Person(claim.disputed_by.clone()), claim.stake)],
            Phase::Lapsed => claim
                .places(id)
                .into_iter()
                .zip(claim.people())
                .map(|((place, part), who)| (place, Place::Person(who.clone()), part))
                .collect(),
            Phase::Paid => Vec::new(),
            _ => unreachable!("only the outcomes of ending"),
        };
        Change { moves, claim: Some((id.into(), claim)), ..Change::default() }
    }
}

impl Ledger {
    pub(super) fn pay(
        &mut self,
        id: Name,
        payment: Payment,
        mut archived: Archived,
        rest: Option<&mut std::vec::IntoIter<(Name, Ending)>>,
    ) {
        let Payment { by, payer, reward, bond } = payment;
        let product = Self::product(&id, &by);
        let mut credit = self.credit(&id, reward, bond);
        let mut totals = Purchases::default();
        totals.payment(reward.sum(), self.day);
        let prior = archived.commit(&mut self.over, &id, [&payer, first(&id), &product]);
        let removed = rest.is_some();
        if let Some(rest) = rest {
            let suffix = Self::suffix(&id);
            while let Some((next, Ending::Pay(p))) = rest.as_slice().first() {
                if p.by != by || p.payer != payer || Self::suffix(next) != suffix {
                    break;
                }
                let Some((key, Ending::Pay(p))) = rest.next() else { unreachable!() };
                add(&mut credit, self.credit(&key, p.reward, p.bond));
                totals.payment(p.reward.sum(), self.day);
                archived.commit(&mut self.over, &key, [&payer, first(&key), &product]);
            }
        }
        self.put(&Place::Person(by), &mut None, |purse| add(purse, credit));
        self.record_purchases(payer, prior, totals);
        if !removed {
            self.update_open(id, Phase::Paid, None, false);
        }
    }

    fn credit(&mut self, id: &str, reward: Purse, bond: Purse) -> Purse {
        let (fee, mut credit) = reward.split_fee();
        add(&mut credit, bond);
        add(&mut self.state.fees, fee);
        self.state.phase_totals[Phase::Paid as usize] += 1;
        self.record_phase(id, Phase::Paid, false);
        credit
    }

    pub(super) fn suffix(id: &str) -> &str {
        id.rsplit_once('.').map_or("", |(_, product)| product)
    }

    pub(super) fn product(id: &str, maker: &str) -> Name {
        let product = Self::suffix(id);
        name!("{maker} {product}")
    }

    fn record_purchases(&mut self, payer: Name, prior: Prior<Receipt>, mut totals: Purchases) {
        self.mark_activity(&payer);
        match prior {
            Prior::Empty if totals.jobs < 2 => return,
            Prior::One(first) => totals.record(&first.into()),
            _ => {}
        }
        if totals.jobs > 0 {
            self.purchases.update(payer, |entry| {
                let old = entry.get_or_insert_default();
                old.jobs += totals.jobs;
                old.gross += totals.gross;
                old.last = old.last.max(totals.last);
            });
        }
    }

    pub(super) fn apply(&mut self, mut change: Change, mut archived: Archived) {
        let is_new = change.remaining.is_some();
        if let Some((place, part)) = change.issued {
            add(&mut self.state.issued, part);
            self.put(&place, &mut None, |purse| add(purse, part));
        }
        if let Some((who, remaining)) = change.remaining {
            self.mark_activity(&who);
            if remaining.sum() == 0 {
                self.people.remove_owned(who);
            } else {
                self.people.insert(who, remaining);
            }
        }
        for (from, to, part) in change.moves {
            let rest =
                |purse: &mut Purse| *purse = Purse { free: purse.free - part.free, earned: purse.earned - part.earned };
            self.put(&from, &mut change.claim, rest);
            self.put(&to, &mut change.claim, |purse| add(purse, part));
        }
        let state = &mut *self.state;
        state.judges.extend(change.judge);
        state.checks.extend(change.check);
        state.day += u64::from(change.day);
        if let Some((id, claim)) = change.claim {
            let phase = claim.phase;
            if phase == Phase::Paid {
                if change.brings && !claim.proof.is_empty() {
                    let marker = self.exact_marker.get_mut().unwrap();
                    if marker.as_ref().is_some_and(|m| m.0.as_ref() == claim.by.as_str())
                        && claim.proof.starts_with("sha256-")
                    {
                        *marker = None;
                    }
                    let key = name!("{} {}", claim.by, claim.proof);
                    let row = self.over.next_number();
                    if let Some((slot, _)) = self.source_slot(&key, &claim.by, &claim.proof) {
                        self.source_rows[slot] = row;
                    } else {
                        let prefix = self.skipped.get_mut().unwrap();
                        if prefix.as_ref().is_some_and(|p| p.who == claim.by) {
                            *prefix = None;
                        }
                        self.sources.push(&key);
                        self.source_rows.push(row);
                    }
                }
                let mut claim = claim;
                if !claim.proof.is_empty() {
                    self.open.proof_buffer = std::mem::take(&mut claim.proof);
                }
                self.pay(id, Payment::new(claim), archived, None);
                return;
            }
            self.state.phase_totals[phase.bucket(claim.is_doubted)] += 1;
            self.record_phase(&id, phase, claim.is_doubted);
            if phase == Phase::Offered {
                self.demand_changed(&id, &claim, true);
                self.exact_offer_changed(&claim, true);
                self.offer_changed(&id, true);
                self.inserted_offer(&id, &claim);
            }
            let is_new = is_new && phase == Phase::Offered;
            if is_new {
                let charge = if claim.proof.is_empty() { claim.amount.saturating_mul(2) } else { claim.amount };
                self.committed.update(claim.payer.clone(), |total| {
                    *total = Some(total.unwrap_or(0).saturating_add(charge));
                });
            }
            if self.rebuild && is_new {
                let stored = self.open.pack(claim);
                self.open.rows.insert(id, OpenRow(stored));
                return;
            }
            if phase.is_over() {
                let failed = matches!(phase, Phase::Refuted | Phase::Ignored);
                let product = failed.then(|| Self::product(&id, &claim.by));
                debug_assert_eq!((claim.reward, claim.bond, claim.stake), Default::default());
                let groups = [&*claim.payer, first(&id), product.as_deref().unwrap_or_default()];
                let prior = archived.commit(&mut self.over, &id, groups);
                self.record_purchases(claim.payer.clone(), prior, Purchases::default());
                if phase == Phase::Given {
                    return;
                }
                for name in (phase == Phase::Refuted).then(|| claim.by.clone()).into_iter().chain(product) {
                    self.lost.update(name, |count| *count = Some(count.unwrap_or(0) + 1));
                }
            }
            self.update_open(id, phase, Some(claim), is_new);
        }
    }

    fn update_open(&mut self, id: Name, phase: Phase, claim: Option<Claim>, is_new: bool) {
        debug_assert_eq!(claim.is_none(), phase == Phase::Paid);
        let is_undecided =
            |claim: &Claim| matches!(claim.phase, Phase::Disputed | Phase::Lapsed) && claim.disputed_by == claim.payer;
        let is_now = claim.as_ref().is_some_and(is_undecided);
        let has_lapsed = matches!(phase, Phase::Lapsed | Phase::Open)
            && claim.as_ref().is_some_and(|claim| claim.judged_by.is_empty());
        let is_over = phase.is_over();
        if is_over && !self.ids.ranges.is_empty() {
            self.ids.dictionary.retired += 1;
        }
        let short = if is_new { None } else { self.ids.encode(&id) };
        let key = short.as_deref().unwrap_or(&id);
        let is_due = claim.as_ref().and_then(|claim| claim.due(key));
        let next = claim.filter(|_| !is_over).map(|c| self.open.pack(c));
        let mut before = None;
        self.open
            .rows
            .update(id.clone(), |there| before = std::mem::replace(there, next.map(OpenRow)).map(|row| row.0));
        if let Some(old) = &before {
            self.state.phase_totals[old.phase.bucket(old.is_doubted)] -= 1;
        }
        if let Some(old) = before.as_ref().filter(|c| c.phase == Phase::Offered) {
            debug_assert_ne!(phase, Phase::Offered, "{id} would be told as added, which it was");
            self.demand_changed(&id, old, false);
            self.exact_offer_changed(old, false);
            self.offer_changed(&id, false);
        }
        if let Some(old) = before.as_ref().filter(|c| matches!(c.phase, Phase::Offered | Phase::Funding)) {
            self.open.release(old);
        }
        if let Some(prefix) = self.skipped.get_mut().unwrap()
            && before.as_ref().is_some_and(|c| prefix.contains(&id, c))
        {
            prefix.count -= 1;
        }
        if let Some(before) = before.as_ref().filter(|before| is_undecided(before) != is_now) {
            self.undecided.update(before.payer.clone(), |count| {
                let known = count.unwrap_or(0);
                *count = Some(if is_now { known + 1 } else { known - 1 });
            });
        }
        if !matches!(phase, Phase::Disputed | Phase::Paid)
            && before.as_ref().is_some_and(|before| before.phase == Phase::Disputed)
        {
            self.state.ended += 1;
            self.state.lapsed += u64::from(has_lapsed);
        }
        let was_due = before.as_ref().and_then(|claim| claim.due(key));
        if was_due != is_due {
            was_due.into_iter().for_each(|place| self.lists.remove_owned(place));
            is_due.into_iter().for_each(|place| self.list_place(place));
        }
        if !self.rebuild {
            if is_over && self.is_sweeping {
                debug_assert!(!self.changed.contains_key(&id));
            } else if is_over {
                if let Some(places) = self.changed.remove(&id) {
                    for place in places {
                        self.lists.remove_owned(place);
                    }
                } else if let Some(before) = before {
                    before.each_list(key, &mut |place| {
                        self.lists.remove_owned(name!("{place}"));
                    });
                }
            } else {
                self.changed.entry(id.clone()).or_insert_with(|| before.map_or(Vec::new(), |claim| claim.lists(key)));
                if self.changed.len() == 1024 && self.lists.prefix_len("a ", 1) == 0 {
                    self.changed = HashMap::new();
                    self.rebuild = true;
                }
            }
        }
    }

    pub(super) fn list_place(&mut self, place: Name) {
        self.listed += 1;
        self.lists.insert(place, ());
    }

    pub(super) fn replace_lists(&mut self, lists: Map<()>) {
        (self.lists, self.listed, self.is_swept) = (lists, 0, false);
    }

    /// Takes the keys of all orders that end out of the lists in one pass, if they are many.
    /// Taking them one by one marks them, and marked keys leave at the next packing, which then sorts what is there.
    /// So the saved bytes are the same if at least one key would be marked and not only taken from those that were
    /// put in since the last packing: hence more keys have to leave than were put in.
    pub(super) fn sweep(&mut self, ended: &[(Name, Ending)]) -> bool {
        #[cfg(test)]
        if ONE_BY_ONE.get() {
            return false;
        }
        if ended.len() < 1024 || self.rebuild || !self.changed.is_empty() {
            return false;
        }
        let is_over = |end: &Ending| !matches!(end, Ending::Other(claim) if !claim.phase.is_over());
        let gone: HashSet<&[u8]> = ended.iter().filter(|(_, end)| is_over(end)).map(|(id, _)| id.as_bytes()).collect();
        let most = gone.len() * 32;
        if gone.len() < 1024 || gone.len() <= self.listed || self.lists.prefix_len("", most + 1) > most {
            return false;
        }
        let ids = &self.ids;
        let mut buffer = String::new();
        self.lists.retain_keys(|key| {
            let raw = key.rsplit(|b| *b == b' ').next().unwrap();
            !gone.contains(ids.expand_into(std::str::from_utf8(raw).unwrap(), &mut buffer).as_bytes())
        });
        self.is_swept = true;
        #[cfg(test)]
        SWEPT.set(SWEPT.get() + 1);
        true
    }
}
