use super::*;

pub(super) struct Origin {
    pub(super) id: Name,
    pub(super) maker: Name,
    pub(super) proof: Name,
    pub(super) at: u64,
}

impl Ledger {
    pub fn purse(&self, place: &Place) -> Purse {
        match place {
            Place::Person(who) => self.people.get(who).unwrap_or_default(),
            Place::Reward(id) | Place::Bond(id) | Place::Stake(id) => {
                self.open.get(id).and_then(|mut claim| claim.held(place).copied()).unwrap_or_default()
            }
            Place::Fees => self.fees,
            Place::Expired => self.expired,
            Place::Withdrawn => self.withdrawn,
        }
    }

    pub fn active_claim(&self, id: &str) -> Option<Claim<&str>> {
        self.open.view(id)
    }

    pub fn find(&self, id: &str) -> Option<Claim> {
        self.find_into(id, &mut Name::default())
    }

    pub(super) fn find_into(&self, id: &str, buffer: &mut Name) -> Option<Claim> {
        self.open.rows.get(id).map(|c| self.open.expand_into(c.0, buffer)).or_else(|| self.over.get(id).map(Into::into))
    }

    pub(super) fn views<'a, R: Deserialize<'a> + Into<T>, T>(
        &'a self,
        mut active: impl FnMut(&str) -> Option<T>,
    ) -> impl FnMut(&str) -> Option<T> {
        let mut read = self.over.views::<R>();
        let mut archive = move |id: &str| read(id).map(Into::into);
        let mut closed = false;
        move |id| {
            let first = if closed { archive(id) } else { active(id) };
            first.or_else(|| {
                let other = if closed { active(id) } else { archive(id) }?;
                closed = !closed;
                Some(other)
            })
        }
    }

    pub fn claim_views<'a>(&'a self) -> impl FnMut(&str) -> Option<Claim<&'a str>> {
        self.views::<Receipt<&str>, _>(self.open.views())
    }

    pub(super) fn phase_views(&self) -> impl FnMut(&str) -> WatchedPhase {
        let mut active = self.open.rows.views(OpenRow::borrowed);
        self.views::<(Phase, bool), _>(move |id| {
            active(id).expect("same claim layout").map(|OpenRow(c)| (c.phase, c.is_doubted))
        })
    }

    pub fn phase_labels(&self) -> impl FnMut(&str) -> Option<&'static str> {
        let mut read = self.phase_views();
        move |id| read(id).map(|(phase, doubted)| phase.label(doubted))
    }

    pub fn paid_sources<'a>(&'a self, maker: &'a str) -> PaidSources<'a> {
        PaidSources { ledger: self, maker, recent: Default::default(), key: String::new() }
    }

    pub fn paid_source(&self, maker: &str, proof: &str) -> Option<Name> {
        self.source_slot(&name!("{maker} {proof}"), maker, proof).map(|(_, id)| id.into())
    }

    pub(super) fn source_slot(&self, key: &str, maker: &str, proof: &str) -> Option<(usize, &str)> {
        let mut found = None;
        self.sources.find(key, |slot| {
            let row = self.source_rows[slot as usize];
            if let Some((id, claim)) = self.over.entry_view::<Receipt<&str>>(row)
                && claim.by == maker
                && claim.details.as_ref().map_or("", |d| d.proof) == proof
            {
                found = Some((slot as usize, id));
            }
            found.is_some()
        });
        found
    }

    pub fn has(&self, id: &str) -> bool {
        self.open.rows.has(id) || self.over.has(id)
    }

    pub fn knows(&self, who: &str) -> bool {
        self.judges.contains(who) || self.people.get(who).is_some_and(|p| p.sum() > 0)
    }

    pub fn like(&self, who: &str) -> Option<String> {
        if who.len() > events::NAME {
            return None;
        }
        let known = |other: &str| other != who && self.knows(other);
        let mut other = Name::with_capacity(who.len() + 1);
        if who.is_ascii() {
            other.push_str(who);
            other.make_ascii_lowercase();
            if known(&other) {
                return Some(other.into());
            }
            other.make_ascii_uppercase();
            if known(&other) {
                return Some(other.into());
            }
        } else if let Some(found) = [who.to_lowercase(), who.to_uppercase()].into_iter().find(|s| known(s)) {
            return Some(found);
        }
        let long = who.chars().nth(4).is_some();
        for at in who.char_indices().map(|(i, _)| i).chain([who.len()]) {
            let (prefix, rest) = who.split_at(at);
            let mut signs = rest.chars();
            let sign = signs.next();
            let tail = signs.as_str();
            let next = signs.next();
            other.clear();
            other.push_str(prefix);
            let mut matches = |middle: &[char], suffix: &str| {
                other.truncate(at);
                other.extend(middle);
                other.push_str(suffix);
                known(&other)
            };
            if let (Some(a), Some(b)) = (sign, next)
                && !(a.is_ascii_digit() && b.is_ascii_digit())
                && matches(&[b, a], signs.as_str())
            {
                return Some(other.into());
            }
            if let Some(c) = sign
                && let Some(alike) = ["0oO", "1lIi"].into_iter().find(|s| s.contains(c))
                && alike.chars().any(|c| matches(&[c], tail))
            {
                return Some(other.into());
            }
            if long {
                let letters = || ('a'..='z').chain(['-', '.']);
                if letters().any(|c| matches(&[c], rest)) {
                    return Some(other.into());
                }
                let end = |c: Option<char>| matches!(c, None | Some('-' | '.'));
                if sign.is_some_and(|c| !c.is_ascii_digit())
                    && !(end(prefix.chars().next_back()) && end(next))
                    && (matches(&[], tail) || letters().any(|c| matches(&[c], tail)))
                {
                    return Some(other.into());
                }
            }
        }
        None
    }

    pub(crate) fn audited_balances(&self) -> (u64, u64) {
        *self.audited.get_or_init(|| {
            let people = self.people.from("").map(|(_, purse)| purse.sum()).sum();
            let held = self
                .open
                .rows
                .value_views(OpenRow::borrowed)
                .map(|row| {
                    let claim = row.expect("same claim layout").0;
                    claim.reward.sum() + claim.bond.sum() + claim.stake.sum()
                })
                .sum();
            (people, held)
        })
    }

    pub fn places(&self) -> impl Iterator<Item = (Place, Purse)> {
        let held = self.open.rows.from("").flat_map(|(id, claim)| claim.0.places(id));
        let people = self.people.from("").map(|(who, purse)| (Place::Person(who.into()), purse));
        let others = [(Place::Fees, self.fees), (Place::Expired, self.expired), (Place::Withdrawn, self.withdrawn)];
        people.chain(others).chain(held).filter(|(_, purse)| purse.sum() > 0)
    }
}

impl Ledger {
    pub fn phase_totals(&self) -> BTreeMap<&'static str, u64> {
        Phase::ALL
            .into_iter()
            .map(|p| (p, false))
            .chain([(Phase::Disputed, true)])
            .filter_map(|(phase, doubted)| {
                let n = self.state.phase_totals[phase.bucket(doubted)];
                (n != 0).then(|| (phase.label(doubted), n))
            })
            .collect()
    }

    pub fn claims(&self) -> BTreeMap<String, Claim> {
        self.finished().chain(self.open.from("").map(|(id, claim)| (id.to_string(), claim))).collect()
    }
}
