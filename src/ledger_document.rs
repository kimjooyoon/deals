use super::*;

impl Ledger {
    fn prepare_lists(&mut self) {
        let n = self.changed.len();
        let recycle = !self.ids.ranges.is_empty() && self.ids.dictionary.retired >= self.ids.ranges.len().div_ceil(2);
        let doubled = self.ids.ranges.len() * 2;
        let expand = n >= 1024 && doubled != 0 && self.open.rows.prefix_len("", doubled) == doubled;
        if expand || recycle || (n >= 1024 && self.lists.prefix_len("a ", n + 1) <= n) {
            self.changed = HashMap::new();
            self.rebuild = true;
        }
    }
}

impl lines::records::RecordDocument for Ledger {
    const DOMAIN: &'static str = "kimjooyoon/deals";

    fn record_signer<'a>(&self, line: &'a str) -> Signer<'a> {
        let mut fields = [""; 8];
        let Ok(words) = events::words_in(&EVENTS, line, &mut fields) else { return Signer::Nobody };
        match words.first() {
            // Program registration was unsigned in v1. New records need the bank's pin.
            Some(&"check") => Signer::Admin,
            Some(_) => events::signer(&EVENTS, line),
            None => Signer::Nobody,
        }
    }
}

impl lines::Document for Ledger {
    const VALIDATES_ON_ADD: bool = true;
    const SOURCE: &'static str = env!("SOURCE");
    const LONGEST_LINE: usize = crate::LINE_BYTES;

    fn new(text: Text) -> Self {
        Ledger { text: Some(text), ..Ledger::default() }
    }

    fn text(&mut self) -> &mut Text {
        self.text.get_or_insert(Text::Memory(String::new()))
    }

    fn check(&self, line: &str) -> Result<(), String> {
        self.change(line, &mut Name::default()).map(|_| ())
    }

    fn resume_from(&mut self, previous: &mut Self) -> bool {
        // Only after an append that failed is it known which lines `previous` has and `self` has not.
        let append = previous.append();
        let sessions = previous.sessions.get_mut().unwrap();
        let offers = previous.offers_since.get_mut().unwrap();
        if append.is_none() && (!sessions.others.is_empty() || offers.is_some()) {
            return false;
        }
        sessions.flush();
        let mut others = std::mem::take(&mut sessions.others);
        let mut active = Watches {
            cursor: 0,
            phases: previous.watch.get_mut().unwrap().take(),
            activity: previous.activity_watch.get_mut().unwrap().take(),
            offers: offers.take(),
            outgrown: previous.outgrown_offers.take(),
        };
        for watches in others.values_mut().chain([&mut active]) {
            watches.resume(self, append);
        }
        let current = sessions.current;
        let sessions = self.sessions.get_mut().unwrap();
        (sessions.current, sessions.others) = (current, others);
        sessions.flush();
        *self.watch.get_mut().unwrap() = active.phases;
        *self.activity_watch.get_mut().unwrap() = active.activity;
        *self.offers_since.get_mut().unwrap() = active.offers;
        if let Some(end) = append {
            // A claim that only the failed append changed is visited too, and is found as it was.
            let outgrown = previous.outgrown_claims.take().filter(|(at, _)| *at == end).map(|(_, claims)| claims);
            *self.tracked.get_mut().unwrap() = previous.tracked.get_mut().unwrap().take().or(outgrown);
        }
        true
    }

    fn prepare_batch<'a>(&mut self, verbs: impl Iterator<Item = &'a str>) {
        self.prepare_append(verbs);
    }

    fn prepare_append<'a>(&mut self, statements: impl Iterator<Item = &'a str>) {
        let (mut payments, mut key_bytes) = (0, 0usize);
        for statement in statements {
            let width = if let Some(("reuse" | "prove", rest)) = statement.split_once(' ') {
                rest.split_once(' ').map_or(rest.len(), |(key, _)| key.len())
            } else {
                let mut words = statement.split_whitespace();
                if !matches!(words.next(), Some("reuse" | "prove")) {
                    return;
                }
                words.next().map_or(0, str::len)
            };
            key_bytes = key_bytes.saturating_add(width);
            payments += 1;
        }
        if payments < 1023 || self.rebuild {
            return;
        }
        let limit = payments * 2 + 1;
        if self.open.rows.prefix_len("", limit + 1) > limit {
            return;
        }
        self.changed = HashMap::new();
        self.rebuild = true;
        if self.lists.prefix_len("due ", 1) == 0 {
            self.lists = Map::default();
            self.ids = ListIds::default();
        }
        self.over.prefetch_appends(payments);
        self.over.reserve_appends(payments, key_bytes);
    }

    fn settle(&mut self) {
        self.prepare_lists();
        if std::mem::take(&mut self.rebuild) {
            let count = self.open.rows.prefix_len("", usize::MAX);
            let (ids, ranks) = ListIds::choose(&self.open.rows, count);
            self.ids = ids;
            let lists = if self.ids.dictionary.prefixes.len() > 1 { 5 } else { 4 };
            let lists = Map::build_set(count * lists, |add| {
                let mut n = 0;
                for (id, OpenRow(claim)) in self.open.rows.from("") {
                    let short = if ranks {
                        Some(self.ids.append(id))
                    } else if self.ids.dictionary.prefixes.is_empty() {
                        None
                    } else {
                        let prefixes = &self.ids.dictionary.prefixes;
                        while n < prefixes.len() && prefixes[n].as_str() <= id {
                            n += 1;
                        }
                        Some(self.ids.encode_prefix(id, n))
                    };
                    let id = short.as_deref().unwrap_or(id);
                    if let Some(due) = claim.due(id) {
                        add(format_args!("{due}"));
                    }
                    claim.each_list(id, add);
                }
            });
            self.replace_lists(lists);
            return;
        }
        for (id, before) in std::mem::take(&mut self.changed) {
            let after = self
                .open
                .get(&id)
                .map_or(Vec::new(), |claim| claim.lists(self.ids.encode(&id).as_deref().unwrap_or(&id)));
            before.iter().filter(|place| !after.contains(place)).for_each(|place| self.lists.remove(place));
            after.into_iter().filter(|place| !before.contains(place)).for_each(|place| self.list_place(place));
        }
    }

    fn parts(&mut self) -> Vec<&mut dyn Part> {
        self.audited.take();
        self.prepare_lists();
        if std::mem::take(&mut self.is_swept) {
            // As if the keys that were swept out had only been marked, and left with this packing.
            self.lists.retain_keys(|_| true);
        }
        self.listed = 0;
        let mut parts = self.over.parts();
        parts.extend(self.people.parts());
        parts.extend(self.purchases.parts());
        parts.extend(self.committed.parts());
        parts.extend(self.sources.parts());
        parts.push(&mut self.source_rows);
        parts.extend(self.funds.parts());
        parts.extend(self.fund_lists.parts());
        parts.extend(self.undecided.parts());
        parts.extend(self.lost.parts());
        parts.extend(self.open.rows.parts());
        parts.push(&mut self.open.proofs);
        parts.push(&mut self.open.counts);
        parts.extend(self.lists.parts());
        parts.push(&mut self.ids.dictionary);
        parts.push(&mut self.ids.ranges);
        parts.push(&mut self.ids.bytes);
        parts.push(&mut self.state);
        parts
    }

    fn signer<'a>(&self, line: &'a str) -> Signer<'a> {
        events::signer(&EVENTS, line)
    }

    fn add(&mut self, at: u64, line: &str) -> Result<(), String> {
        let mut buffer = std::mem::take(&mut self.open.proof_buffer);
        let change = self.change(line, &mut buffer);
        self.open.proof_buffer = buffer;
        let mut change = change?;
        if let Some((_, claim)) = change.claim.as_mut().filter(|_| change.brings) {
            claim.content = Some(at);
        }
        let (mut batch, mut kept) = (lines::Batch::default(), 0);
        let mut prepare = |id: Name, mut claim: Claim| {
            kept += usize::from(claim.archive(|receipt| batch.push(receipt))?.is_some());
            let ending = if claim.phase == Phase::Paid {
                Ending::Pay(Payment::new(claim))
            } else {
                Ending::Other(Box::new(claim))
            };
            Ok::<_, String>((id, ending))
        };
        // Most ledgers have none, and pay nothing for them when a day or a season ends.
        let has_funds = (change.day || change.expires_rewards) && !self.funds.is_empty();
        let mut ended: Vec<_> = if change.day {
            let day = self.day + 1;
            let prefix = format!("due {day:010} ");
            let due = self.lists.prefix_len(&prefix, usize::MAX);
            self.over.prefetch_appends(due);
            if due == 0 {
                Vec::new()
            } else if due >= 1024 && self.open.rows.prefix_len("", due * 2 + 1) <= due * 2 {
                let mut ended = Vec::with_capacity(due);
                for (id, claim) in self.open.from("") {
                    if claim.deadline() == Some(day) {
                        ended.push(prepare(id.into(), claim.ending(day))?);
                    }
                }
                debug_assert_eq!(ended.len(), due);
                ended
            } else {
                let mut read = self.open.rows.views(OpenRow::clone);
                let mut ended = Vec::with_capacity(due);
                for (key, ()) in self.lists.from(&prefix).take(due) {
                    let raw = key.strip_prefix(&prefix).ok_or("inconsistent deadline index")?;
                    let id = self.ids.decode(raw);
                    let OpenRow(claim) = read(&id).map_err(|e| e.to_string())?.ok_or("missing scheduled claim")?;
                    if claim.deadline() != Some(day) {
                        return Err("inconsistent claim deadline".into());
                    }
                    ended.push(prepare(id.into(), self.open.expand(claim).ending(day))?);
                }
                ended
            }
        } else if change.expires_rewards && !has_funds {
            self.settle();
            self.list("offers", "")
                .filter(|(.., claim)| claim.reward.earned < claim.amount)
                .map(|(_, id, mut claim)| {
                    claim.reward.free = 0;
                    prepare(id, claim.ending(self.day))
                })
                .collect::<Result<_, _>>()?
        } else {
            Vec::new()
        };
        if has_funds {
            if change.expires_rewards {
                self.settle();
            }
            for (id, claim) in if change.day { self.day_endings() } else { self.season_endings() } {
                ended.push(prepare(id, claim)?);
            }
        }
        let mut ready = batch.ready(kept)?;
        let archive = match &mut change.claim {
            Some((_, claim)) => claim.archive(|claim| self.over.prepare_next(claim))?,
            None => None,
        };
        let fund = change.fund.take();
        let funded = fund.as_ref().map_or(&[][..], |fund| &fund.2);
        self.track_edits(
            change
                .claim
                .as_ref()
                .map(|(id, _)| (id, change.proof_target.take()))
                .into_iter()
                .chain(ended.iter().map(|(id, _)| (id, None)))
                .chain(funded.iter().map(|(id, _)| (id, None))),
        );
        self.audited.take();
        if change.expires_rewards {
            *self.demand_marker.get_mut().unwrap() = None;
            *self.exact_marker.get_mut().unwrap() = None;
            *self.skipped.get_mut().unwrap() = None;
            let shared = self.demand_pool.get_mut().unwrap();
            if matches!(shared, Shared::Kept(_)) {
                *shared = Shared::Asked;
            }
        }
        let already_removed = change.day
            && ended.len() >= 1024
            && self.changed.is_empty()
            && ended.iter().all(|(_, end)| matches!(end, Ending::Pay(_)))
            && (!self.rebuild || self.open.rows.prefix_len("", ended.len() * 16 + 1) <= ended.len() * 16)
            && self.lists.prefix_len("", ended.len() * 32 + 1) <= ended.len() * 32;
        if already_removed {
            self.state.phase_totals[Phase::Open as usize] -= ended.len() as u64;
        }
        let limit = ended.len() + ended.len() / 8;
        let open = already_removed.then(|| self.open.rows.prefix_len("", limit + 1));
        if open == Some(ended.len()) {
            self.open = OpenClaims::default();
            self.lists = Map::default();
            self.ids = ListIds::default();
        } else if open.is_some_and(|n| self.rebuild || n <= limit) && ended.is_sorted_by(|a, b| a.0 < b.0) {
            let mut paid = ended.iter().peekable();
            self.open.rows.retain_keys(|id| paid.next_if(|(name, _)| name.as_bytes() == id).is_none());
            debug_assert!(paid.next().is_none());
            self.rebuild = true;
            if self.lists.prefix_len("due ", ended.len() + 1) == ended.len() {
                self.lists = Map::default();
                self.ids = ListIds::default();
            } else {
                let today = format!("due {:010} ", self.day + 1);
                self.lists.retain_keys(|key| key.starts_with(b"due ") && !key.starts_with(today.as_bytes()));
            }
        } else if already_removed {
            let paid: HashSet<&[u8]> = ended.iter().map(|(id, _)| id.as_bytes()).collect();
            let first = *paid.iter().min().unwrap();
            let last = *paid.iter().max().unwrap();
            let keep = |id: &[u8]| id < first || id > last || !paid.contains(id);
            self.open.rows.retain_keys(keep);
            if !self.ids.ranges.is_empty() {
                self.ids.dictionary.retired += paid.len();
            }
            let ids = &self.ids;
            self.lists.retain_keys(|key| {
                let raw = key.rsplit(|b| *b == b' ').next().unwrap();
                if ids.plain() { keep(raw) } else { keep(ids.decode(std::str::from_utf8(raw).unwrap()).as_bytes()) }
            });
        }
        if already_removed {
            (self.listed, self.is_swept) = (0, false);
        } else {
            self.is_sweeping = self.sweep(&ended);
        }
        if change.day && has_funds {
            self.end_funds(self.day + 1);
        }
        self.apply(change, Archived::Single(archive));
        if let Some(fund) = fund {
            let (name, fund, orders) = *fund;
            self.put_fund(name, fund, &orders);
            for order in orders {
                self.apply(Change { claim: Some(order), ..Change::default() }, Archived::Single(None));
            }
        }
        let mut ended = ended.into_iter();
        while let Some((id, ending)) = ended.next() {
            match ending {
                Ending::Pay(payment) => {
                    let rest = already_removed.then_some(&mut ended);
                    self.pay(id, payment, Archived::Next(&mut ready), rest);
                }
                Ending::Other(claim) => {
                    if claim.phase == Phase::Offered {
                        // A reserved order goes on with less: it leaves every list of offers, and enters them anew.
                        let out = Claim { phase: Phase::Funding, ..(*claim).clone() };
                        self.apply(
                            Change { claim: Some((id.clone(), out)), ..Change::default() },
                            Archived::Single(None),
                        );
                    }
                    self.apply(Self::end(&id, *claim), Archived::Next(&mut ready))
                }
            }
        }
        self.is_sweeping = false;
        Ok(())
    }
}
