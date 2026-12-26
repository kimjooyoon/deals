use super::*;

impl Ledger {
    pub fn list<'a>(&'a self, list: &str, from: &str) -> impl Iterator<Item = (Name, Name, Claim)> + use<'a> {
        let checked = list.strip_prefix("for ").map(|who| self.index(&format!("verify {who}"), from));
        merge(self.index(list, from), checked.into_iter().flatten(), |a, b| a.0 <= b.0)
    }

    pub(crate) fn index<'a>(&'a self, list: &str, from: &str) -> impl Iterator<Item = (Name, Name, Claim)> + use<'a> {
        self.positions(list, from).filter_map(|(place, id)| {
            let claim = self.open.get(&id)?;
            Some((place, id, claim))
        })
    }

    pub fn offer_page(&self, from: &str, limit: usize, max_bytes: usize) -> (String, Option<Name>) {
        let mut ids = String::new();
        for (i, key) in self.list_keys("offers", &packed_price(from)).enumerate() {
            let (_, raw) = key.split_once(' ').unwrap();
            let (prefix, rest) = self.ids.pieces(raw);
            if i == limit || ids.len() + usize::from(i > 0) + prefix.len() + rest.len() > max_bytes {
                return (ids, Some(price_cursor(key, raw, &self.ids.decode(raw))));
            }
            if i > 0 {
                ids.push(' ');
            }
            ids.push_str(prefix);
            ids.push_str(rest);
        }
        (ids, None)
    }

    pub(super) fn list_keys<'a>(&'a self, list: &str, from: &str) -> impl Iterator<Item = &'a str> + use<'a> {
        debug_assert!(
            list == "due" || (!self.rebuild && self.changed.is_empty()),
            "the lists are behind: settle first"
        );
        let kind = list.split(' ').next().unwrap();
        let tag = match kind {
            "offers" => "o",
            "work" => "w",
            "proof" => "p",
            "for" => "f",
            "verify" => "v",
            "mine" => "m",
            "of" => "a",
            "in" | "due" | "disputes" => kind,
            _ => "unknown",
        };
        let list = format!("{tag}{} ", &list[kind.len()..]);
        let mut seek = format!("{list}{from}");
        self.ids.seek(&mut seek);
        self.lists.from(&seek).map_while(move |(key, ())| key.strip_prefix(&list)).fuse()
    }

    pub(super) fn positions<'a>(&'a self, list: &str, from: &str) -> impl Iterator<Item = (Name, Name)> + use<'a> {
        let owners = matches!(list, "mine" | "for" | "verify");
        let owner = list.split_once(' ').filter(|(_, who)| !who.contains(' ')).map(|(kind, _)| kind);
        let priced =
            matches!(list, "offers" | "work" | "proof" | "for" | "verify") || matches!(owner, Some("for" | "verify"));
        let mine = list == "mine" || owner == Some("mine");
        let encode = |cursor: &str| -> Name {
            if priced {
                packed_price(cursor)
            } else if let Some(rest) = cursor.strip_prefix(EARLY) {
                name!("/{rest}")
            } else if cursor < EARLY {
                Name::default()
            } else {
                cursor.into()
            }
        };
        let encoded = if owners {
            from.split_once(' ').map(|(who, rest)| name!("{who} {}", encode(rest)))
        } else {
            (priced || mine).then(|| encode(from))
        };
        self.list_keys(list, encoded.as_deref().unwrap_or(from)).filter_map(move |key| {
            let raw = key.rsplit(' ').next()?;
            let id: Name = self.ids.decode(raw).into();
            let rank = if owners { key.split_once(' ')?.1 } else { key };
            let mut place = if priced {
                price_cursor(rank, raw, &id)
            } else if mine && rank.starts_with('/') {
                name!("{EARLY}{}{id}", &rank[1..rank.len() - raw.len()])
            } else if self.ids.plain() {
                rank.into()
            } else {
                name!("{}{id}", &rank[..rank.len() - raw.len()])
            };
            if owners {
                place = name!("{}{place}", &key[..key.len() - rank.len()]);
            }
            Some((place, id))
        })
    }

    pub fn offers(&self, who: &str, proof: bool, most: u64) -> impl Iterator<Item = (Name, Claim)> {
        self.ranked(who, proof, most, u64::MAX)
    }

    pub fn proof_ids_below<'a>(
        &'a self,
        who: &str,
        bound: usize,
    ) -> Option<impl Iterator<Item = std::borrow::Cow<'a, str>> + use<'a>> {
        Some(self.proof_keys_below(who, bound)?.map(|raw| self.ids.decode(raw)))
    }

    pub fn visit_proof_ids_below(&self, who: &str, bound: usize, mut visit: impl FnMut(&str)) -> Option<()> {
        let mut buffer = String::new();
        for raw in self.proof_keys_below(who, bound)? {
            visit(self.ids.expand_into(raw, &mut buffer));
        }
        Some(())
    }

    fn proof_keys_below<'a>(&'a self, who: &str, bound: usize) -> Option<impl Iterator<Item = &'a str> + use<'a>> {
        if self.rebuild || !self.changed.is_empty() {
            return None;
        }
        let left = bound - self.lists.prefix_len("p ", bound);
        if left == 0 || self.lists.prefix_len(&format!("v {who} "), left) == left {
            return None;
        }
        let assigned = self.list_keys(&format!("verify {who}"), "");
        Some(self.list_keys("proof", "").chain(assigned).map(|key| key.rsplit(' ').next().unwrap()))
    }

    pub fn proof_views<'a>(
        &'a self,
        who: &str,
        from: &str,
    ) -> impl Iterator<Item = (Name, Name, Claim<&'a str>)> + use<'a> {
        let assigned = self.positions(&format!("verify {who}"), from);
        let mut read = self.open.views();
        merge(assigned, self.positions("proof", from), |a, b| a.0 <= b.0).filter_map(move |(place, id)| {
            let c = read(&id)?;
            Some((place, id, c))
        })
    }

    pub fn proof_ids<'a>(
        &'a self,
        who: &'a str,
        assigned: bool,
        most: u64,
    ) -> impl Iterator<Item = (std::borrow::Cow<'a, str>, &'a str)> + 'a {
        self.proof_rewards(who, assigned, most).map(|(id, proof, _)| (id, proof))
    }

    pub fn proof_rewards<'a>(
        &'a self,
        who: &'a str,
        assigned: bool,
        most: u64,
    ) -> impl Iterator<Item = (std::borrow::Cow<'a, str>, &'a str, Purse)> + 'a {
        self.proof_offers(who, assigned, most).map(|(id, c)| (id, c.proof, c.reward))
    }

    pub fn proof_offers<'a>(
        &'a self,
        who: &'a str,
        assigned: bool,
        most: u64,
    ) -> impl Iterator<Item = (std::borrow::Cow<'a, str>, Claim<&'a str>)> + 'a {
        let list = if assigned { format!("verify {who}") } else { "proof".to_owned() };
        let mut read = self.open.views();
        self.list_keys(&list, &price_key(most.min(1_000_000_000))).filter_map(move |key| {
            let id = self.ids.decode(key.rsplit(' ').next()?);
            let c = read(&id)?;
            (c.payer != who).then_some((id, c))
        })
    }

    pub fn ranked_proof_offers<'a>(
        &'a self,
        who: &'a str,
    ) -> impl Iterator<Item = (std::borrow::Cow<'a, str>, Claim<&'a str>)> + 'a {
        merge(self.proof_offers(who, true, u64::MAX), self.proof_offers(who, false, u64::MAX), |a, b| {
            a.1.amount >= b.1.amount
        })
    }

    pub(super) fn dense_market(&self, who: &str, public: bool, assigned: bool) -> bool {
        let bound = self.open.rows.scan_bound().div_ceil(4);
        let open = if public { self.lists.prefix_len("p ", bound) } else { 0 };
        open == bound || (assigned && self.lists.prefix_len(&format!("v {who} "), bound - open) == bound - open)
    }

    pub fn dense_offers<'a>(
        &'a self,
        who: &'a str,
        public: bool,
        assigned: bool,
        matches: Option<usize>,
    ) -> Option<impl Iterator<Item = (&'a str, Claim<&'a str>)> + 'a> {
        let dense = matches
            .map_or_else(|| self.dense_market(who, public, assigned), |n| n >= self.open.rows.scan_bound().div_ceil(4));
        dense.then(|| {
            let borrow = self.open.scan_borrower();
            self.open.rows.entry_views(OpenRow::borrowed).filter_map(move |(id, row)| {
                let c = row.expect("same claim layout").0;
                let visible = if c.by.is_empty() { public } else { assigned && c.by == who };
                (visible && c.phase == Phase::Offered && !c.proof.is_empty() && c.payer != who).then(|| (id, borrow(c)))
            })
        })
    }

    pub fn demand_views<'a>(&'a self, who: &'a str) -> (bool, impl Iterator<Item = Claim<&'a str>> + 'a) {
        let payer_keys = self.payer_keys(who);
        let grouped = payer_keys.is_some();
        let eligible =
            move |c: &Claim<&str>| c.phase == Phase::Offered && !c.proof.is_empty() && (c.by.is_empty() || c.by == who);
        let jobs: Box<dyn Iterator<Item = Claim<&'a str>> + 'a>;
        let keys: Box<dyn Iterator<Item = &'a str> + 'a> = if let Some(all) = payer_keys {
            Box::new(all)
        } else {
            let assigned = format!("verify {who}");
            if self.dense_market(who, true, true) {
                jobs = Box::new(self.open.values().filter(eligible));
                return (false, jobs);
            }
            Box::new(self.list_keys(&assigned, "").chain(self.list_keys("proof", "")))
        };
        let mut read = self.open.views();
        let mut id = String::new();
        jobs = Box::new(
            keys.filter_map(move |key| read(self.ids.expand_into(key.rsplit(' ').next()?, &mut id))).filter(eligible),
        );
        (grouped, jobs)
    }

    fn payer_keys<'a>(&'a self, who: &str) -> Option<impl Iterator<Item = &'a str> + use<'a>> {
        let assigned = format!("v {who} ");
        let count = |limit| self.lists.prefix_len("p ", limit) + self.lists.prefix_len(&assigned, limit);
        if count(128) < 128 {
            return None;
        }
        let mine = || self.lists.from("m ").take_while(|(k, ())| k.starts_with("m "));
        let mut previous = "";
        let mut distinct = 0;
        for (key, ()) in mine().take(128) {
            let payer = key.split(' ').nth(1)?;
            if payer != previous {
                distinct += 1;
                previous = payer;
            }
        }
        if distinct < 16 {
            return None;
        }
        let n = count(usize::MAX);
        let max = n + n / 4;
        if self.lists.prefix_len("m ", max + 1) > max {
            return None;
        }
        Some(mine().map(|(key, ())| key))
    }

    pub fn work(&self, who: &str) -> impl Iterator<Item = (Name, Claim)> {
        let most = self.purse(&Place::Person(who.into())).sum() / bond(1);
        let checked = self.offers(who, true, u64::MAX);
        let judged = self.ranked(who, false, most, most);
        merge(checked, judged, |a, b| a.1.amount >= b.1.amount)
    }

    pub(crate) fn ranked(
        &self,
        who: &str,
        proof: bool,
        public: u64,
        assigned: u64,
    ) -> impl Iterator<Item = (Name, Claim)> {
        let (kind, target) = if proof { ("proof", "verify") } else { ("work", "for") };
        let own = self.index(&format!("{target} {who}"), &dear(assigned));
        let all = self.index(kind, &dear(public)).filter(move |(.., c)| c.payer != who);
        merge(own, all, |a, b| a.2.amount >= b.2.amount).map(|(_, id, claim)| (id, claim))
    }
}

pub(super) fn merge<T>(
    a: impl Iterator<Item = T>,
    b: impl Iterator<Item = T>,
    first: impl Fn(&T, &T) -> bool,
) -> impl Iterator<Item = T> {
    let (mut a, mut b) = (a.peekable(), b.peekable());
    std::iter::from_fn(move || match (a.peek(), b.peek()) {
        (Some(x), Some(y)) if first(x, y) => a.next(),
        (_, Some(_)) => b.next(),
        _ => a.next(),
    })
}

const EARLY: &str = "00000000";
const NINES: &str = "9999999999";

pub(super) fn price_key(mut amount: u64) -> Name {
    if amount < 80 {
        return std::str::from_utf8(&[b'~' - amount as u8]).unwrap().into();
    }
    let mut bytes = [0; 11];
    let mut i = NINES.len();
    while amount != 0 {
        bytes[i] = b'9' - (amount % 10) as u8;
        amount /= 10;
        i -= 1;
    }
    bytes[i] = b'!' + i as u8;
    std::str::from_utf8(&bytes[i..]).unwrap().into()
}

pub(super) fn price_cursor(key: &str, raw: &str, id: &str) -> Name {
    let tag = key.as_bytes()[0];
    if tag >= b'/' {
        return name!("{}{:02} {id}", &NINES[..8], tag - b'/' + 20);
    }
    let digits = (tag - b'!') as usize;
    name!("{}{}{id}", &NINES[..digits], &key[1..key.len() - raw.len()])
}

pub(super) fn packed_price(cursor: &str) -> Name {
    if let Some(tail) = cursor.strip_prefix(&NINES[..8])
        && let [tens @ b'2'..=b'9', rest @ ..] = tail.as_bytes()
    {
        let start = b'/' + (tens - b'2') * 10;
        return match rest {
            [ones @ b'0'..=b'9', ..] => name!("{}{}", char::from(start + (ones - b'0')), &tail[2..]),
            [c, ..] if *c > b'9' => name!("{}", char::from(start + 10)),
            _ => name!("{}", char::from(start)),
        };
    }
    let n = cursor.bytes().take(8).take_while(|&b| b == b'9').count();
    if cursor.as_bytes().get(n).is_some_and(|&b| b > b'9') {
        return "\u{7f}".into();
    }
    name!("{}{}", char::from(b'!' + n as u8), &cursor[n..])
}

pub(super) fn dear(amount: u64) -> Name {
    name!("{:010}", 9_999_999_999 - amount.min(9_999_999_999))
}

pub(super) fn first(id: &str) -> &str {
    id.split('.').next().unwrap_or_default()
}
