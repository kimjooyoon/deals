use super::*;

impl Edits {
    pub(super) fn commit(self, tree: &mut Tree) -> Result<Checkpoint, Refusal> {
        let Self { seen, mut next } = self;
        let mut changes = Vec::with_capacity(seen.len());
        for (key, value) in seen {
            if tree.get(&next.first, &key)? != value.as_ref() {
                changes.push((key, value));
            }
        }
        tree.apply(&next.first, changes)?;
        next.root = tree.root();
        next.is_season &= next.root.sums.has_free();
        if [next.length, next.day, next.seasons].iter().any(|count| *count > MOST) {
            return Err(Fault::TooLarge.into());
        }
        if next.is_balanced() { Ok(next) } else { no(Code::Unbalanced, "what was issued isn't all there") }
    }

    pub(crate) fn touched(&self) -> Vec<Touched> {
        let ledger = &self.next.first;
        let mut touched: Vec<_> = self.seen.iter().map(|(key, value)| (key.path(ledger), value.is_some())).collect();
        touched.sort_unstable();
        touched
    }
}

impl Holder {
    /// From a ledger that was read as a whole, and its text: the start, and the way on after what isn't covered.
    pub fn of(ledger: &Ledger, text: &str) -> Result<Self, Refusal> {
        if !text.is_empty() && !text.ends_with('\n') {
            return no(Code::Malformed, "the last line has no end");
        }
        let first = text.split_once('\n').map_or(Hash::default(), |(line, _)| Sha256::digest(line).into());
        let mut people = BTreeMap::<Name, Person>::new();
        let (mut changes, mut waiting, mut backers) = (Vec::new(), BTreeSet::new(), BTreeMap::new());
        let mut set = |key, value| changes.push((key, Some(value)));
        let mut pots: BTreeMap<Name, Pot> =
            ledger.funds.from("").map(|(name, fund)| (name.into(), Pot { fund, ..Pot::default() })).collect();
        for (id, claim) in ledger.claims() {
            if is_undecided(&claim) {
                people.entry(claim.payer.clone()).or_default().undecided += 1;
            }
            let mut order = Order { fund: ledger.fund_of(&id).unwrap_or_default(), ..Order::of(claim) };
            let (claim, pot) = (&order.claim, pots.get_mut(&order.fund));
            if let Some(pot) = pot.filter(|_| !claim.phase.is_over()) {
                order.fund_ends = pot.fund.ends();
                if claim.phase == Phase::Funding {
                    pot.waiting += 1;
                    pot.counted += counted(claim.reward);
                    *backers.entry((order.fund.clone(), claim.payer.clone())).or_insert(0) += 1;
                    waiting.insert((order.fund.clone(), Name::from(&id)));
                }
            }
            set(Key::Order(id.into()), Value::Order(Box::new(order)));
        }
        for ((fund, payer), orders) in backers {
            set(Key::Backer(fund, payer), Value::Backer(orders));
        }
        for (name, pot) in pots {
            if let Some(Right { maker, request, .. }) = &pot.fund.right {
                set(Key::Request(maker.clone(), request.clone()), Value::Request(name.clone()));
            }
            set(Key::Fund(name), Value::Fund(Box::new(pot)));
        }
        for (place, purse) in ledger.places() {
            if let Place::Person(who) = place {
                people.entry(who).or_default().purse = purse;
            }
        }
        for judge in &ledger.judges {
            people.entry(judge.into()).or_default().judges = true;
        }
        let (mut keys, mut seasons) = (Keys::Open, 0);
        for line in text.lines() {
            let (statement, _) = split_signature(line);
            seasons += u64::from(statement.split('#').next().is_some_and(|words| words.trim() == "season"));
            if is_key(statement) {
                let (name, key) = new_key(statement)?;
                if keys == Keys::Open {
                    keys = Keys::Admin(name.clone());
                }
                people.entry(name).or_default().key = Some(key);
            } else if keys == Keys::Open
                && !statement.trim_start().is_empty()
                && !statement.trim_start().starts_with('#')
            {
                keys = Keys::Nobody;
            }
        }
        for (who, person) in people {
            set(Key::Person(who), Value::Person(person));
        }
        let mut programs = BTreeMap::new();
        for (hash, program) in &ledger.checks {
            set(Key::Check(hash.into()), Value::Check);
            programs.insert(hash.clone(), check::bytes(program).map_err(|why| Refusal { code: Code::Malformed, why })?);
        }
        let mut tree = Tree::default();
        tree.apply(&first, changes)?;
        let at = Checkpoint {
            first,
            text: Sha256::new_with_prefix(text),
            length: text.len() as u64,
            keys,
            day: ledger.day,
            seasons,
            is_season: false,
            reserved: Default::default(),
            issued: ledger.issued,
            fees: ledger.fees,
            expired: ledger.expired,
            withdrawn: ledger.withdrawn,
            root: tree.root(),
        };
        Ok(Self { at, tree, programs, waiting })
    }

    pub fn checkpoint(&self) -> &Checkpoint {
        &self.at
    }

    /// A step that has to come before the next line. The totals lead to it.
    pub fn pending(&self) -> Option<Step> {
        if self.at.reserved.1 > 0 {
            let start = (self.at.reserved.0.clone(), Name::default());
            return self.waiting.range(start..).next().map(|(_, id)| Step::Assign(id.clone()));
        }
        if let Some(Key::Order(id)) = self.tree.find(|sums| sums.ends.is_some_and(|day| day <= self.at.day)) {
            return Some(Step::Settle(id.clone()));
        }
        // An order can give what doesn't end back to its payer, who has room for it once their own free tokens are gone.
        let in_hand = || self.tree.find(|sums| sums.held.free > 0);
        let key = self.at.is_season.then(|| in_hand().or_else(|| self.tree.find(Sums::has_free)));
        key.flatten().map(|key| Step::Expire(key.clone()))
    }

    /// The witness for a step, which this takes as well. It gives out only what passes the check.
    pub fn step(&mut self, step: &Step) -> Result<Vec<u8>, Refusal> {
        let (witness, after) = self.show(step)?;
        let next = self.at.check(step, &witness)?;
        for (key, value) in &after.seen {
            if let (Key::Order(id), Some(Value::Order(order))) = (key, value)
                && !order.fund.is_empty()
            {
                let place = (order.fund.clone(), id.clone());
                if order.claim.phase == Phase::Funding {
                    self.waiting.insert(place);
                } else {
                    self.waiting.remove(&place);
                }
            }
        }
        after.commit(&mut self.tree)?;
        if let Step::Line(line) = step
            && let Ok(["check", program]) = events::words_in(&EVENTS, split_signature(line).0, &mut [""; 8]).as_deref()
            && let Ok(program) = check::bytes(program)
        {
            self.programs.insert(check::hash(&program), program);
        }
        self.at = next;
        Ok(witness)
    }

    pub(crate) fn show(&self, step: &Step) -> Result<(Vec<u8>, Edits), Refusal> {
        let program = self.program(step).unwrap_or_default();
        let after = Book::after(&self.at, &self.tree, step, program)?;
        debug_assert!(after.seen.len() <= WAYS, "{step:?}");
        let mut witness = Vec::new();
        write_number(&mut witness, program.len() as u64);
        witness.extend(program);
        self.tree.show(&after.touched(), 0, &mut witness);
        Ok((witness, after))
    }

    fn program(&self, step: &Step) -> Option<&[u8]> {
        let Step::Line(line) = step else { return None };
        let mut fields = [""; 8];
        let ["prove", id, ..] = events::words_in(&EVENTS, split_signature(line).0, &mut fields).ok()?[..] else {
            return None;
        };
        let Ok(Some(Value::Order(order))) = self.tree.get(&self.at.first, &Key::Order(id.into())) else { return None };
        self.programs.get(order.claim.proof.strip_prefix("check-")?).map(Vec::as_slice)
    }
}
