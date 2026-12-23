use lines::{Name, name};
use serde::{Deserialize, Serialize};

use crate::ledger::{Claim, Ledger, Phase, Purse, amount, fee};

pub(crate) const LAST_DAY: u64 = 1_000_000_000;

/// Orders of several payers with one proof. One maker may deliver them once their earned tokens reach the target.
#[derive(Debug, Default, Clone, PartialEq, Serialize, Deserialize)]
pub struct Fund {
    pub proof: Name,
    /// Who may reserve it, or nobody in particular.
    pub by: Name,
    pub target: u64,
    pub closes: u64,
    pub due: u64,
    pub right: Option<Right>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Right {
    pub maker: Name,
    pub request: Name,
    pub day: u64,
    pub orders: u64,
    pub counted: u64,
}

impl Fund {
    pub fn state(&self, day: u64) -> &'static str {
        match self.right {
            None if day < self.closes => "open",
            None => "closed",
            Some(_) if day < self.due => "reserved",
            Some(_) => "ended",
        }
    }

    /// The day on which what its orders still hold goes back.
    pub fn ends(&self) -> u64 {
        if self.right.is_some() { self.due } else { self.closes }
    }
}

/// What a maker gets of it for sure, also if a season ends before: free tokens never count.
pub fn counted(reward: Purse) -> u64 {
    reward.earned - fee(reward.earned)
}

/// A fund as an event leaves it, with the orders that this changes.
pub(crate) type Funded = (Name, Fund, Vec<(Name, Claim)>);

impl Ledger {
    pub fn fund(&self, name: &str) -> Option<Fund> {
        self.funds.get(name)
    }

    pub fn fund_of(&self, order: &str) -> Option<Name> {
        self.fund_lists.get(&format!("in {order}"))
    }

    /// The orders that ever joined it, from this one on.
    pub fn fund_orders(&self, fund: &str, from: &str) -> impl Iterator<Item = (Name, Claim)> {
        let list = format!("of {fund} ");
        let ids = self.fund_lists.from(&format!("{list}{from}"));
        ids.map_while(move |(key, _)| key.strip_prefix(&list).map(Name::from))
            .filter_map(|id| self.find(&id).map(|claim| (id, claim)))
    }

    /// The funds that are open or reserved, as `DAY FUND` in the order in which they end.
    pub fn live_funds(&self, from: &str) -> impl Iterator<Item = (Name, Name)> {
        // Every day and season asks this, mostly of a ledger without funds.
        let places = (!self.funds.is_empty()).then(|| self.fund_lists.from(&format!("due {from}")));
        places.into_iter().flatten().map_while(|(key, _)| {
            let place = key.strip_prefix("due ")?;
            Some((place.into(), place.split_once(' ')?.1.into()))
        })
    }

    /// How many orders wait in it, and what they count.
    pub fn raised(&self, fund: &str) -> (u64, u64) {
        let waiting = self.fund_orders(fund, "").filter(|(_, claim)| claim.phase == Phase::Funding);
        waiting.fold((0, 0), |(orders, sum), (_, claim)| (orders + 1, sum + counted(claim.reward)))
    }

    pub(crate) fn join(&self, id: &str, who: &str, fund: &str, terms: [&str; 4]) -> Result<Funded, String> {
        let mut claim = self.find(id).ok_or_else(|| format!("order_unknown: there is no order {id}"))?;
        if claim.payer != who {
            return Err(format!("not_payer: only {} can let {id} join", claim.payer));
        }
        if let Some(there) = self.fund_of(id) {
            return Err(format!("order_joined: {id} joined {there} already"));
        }
        if claim.phase != Phase::Offered {
            return Err(format!("order_unavailable: {id} is {}", claim.phase_name()));
        }
        if claim.proof.is_empty() {
            return Err(format!("order_unproved: people have to judge {id}, and only a proof can be shared"));
        }
        let wrong = |error| format!("bad_terms: {error}");
        let [target, closes, due] = [terms[0], terms[1], terms[2]].map(|word| amount(word).map_err(wrong));
        let (target, closes, due) = (target?, closes?, due?);
        if closes <= self.day || due <= closes {
            return Err(format!("bad_terms: it is day {}, then it closes, and then the work is due", self.day));
        }
        let Purse { free, earned } = claim.reward;
        if terms[3] != earned.to_string() {
            return Err(format!("split_changed: {id} holds {earned} earned and {free} free"));
        }
        if counted(claim.reward) == 0 {
            return Err(format!("no_earned: free tokens don't count, and {id} holds {free} of them"));
        }
        let proposed = Fund { proof: claim.proof.clone(), by: claim.by.clone(), target, closes, due, right: None };
        if let Some(there) = self.fund(fund) {
            self.open_fund(fund, &there)?;
            if there != proposed {
                let Fund { proof, by, target, closes, due, .. } = there;
                return Err(format!(
                    "terms_differ: {fund} has target {target}, closes {closes}, due {due}, maker `{by}` and {proof}"
                ));
            }
        }
        claim.phase = Phase::Funding;
        Ok((fund.into(), proposed, vec![(id.into(), claim)]))
    }

    pub(crate) fn reserve(&self, name: &str, who: &str, request: &str) -> Result<Funded, String> {
        match self.fund_lists.get(&format!("by {who} {request}")) {
            Some(there) if there == name => return Err(format!("done: {request} reserved {name} already")),
            Some(there) => return Err(format!("request_reused: {request} of {who} reserved {there}")),
            None => {}
        }
        let mut fund = self.fund(name).ok_or_else(|| format!("fund_unknown: there is no fund {name}"))?;
        self.open_fund(name, &fund)?;
        if !fund.by.is_empty() && fund.by != who {
            return Err(format!("maker_refused: {name} is for {} only", fund.by));
        }
        let mut orders: Vec<_> =
            self.fund_orders(name, "").filter(|(_, claim)| claim.phase == Phase::Funding).collect();
        let sum = orders.iter().map(|(_, claim)| counted(claim.reward)).sum();
        if sum < fund.target {
            return Err(format!("below_target: {name} counts {sum} of {}", fund.target));
        }
        for (id, claim) in &mut orders {
            if claim.payer == who {
                return Err(format!("maker_refused: {who} pays for {id}"));
            }
            (claim.phase, claim.by) = (Phase::Offered, who.into());
        }
        let (maker, request, day) = (who.into(), request.into(), self.day);
        fund.right = Some(Right { maker, request, day, orders: orders.len() as u64, counted: sum });
        Ok((name.into(), fund, orders))
    }

    fn open_fund(&self, name: &str, fund: &Fund) -> Result<(), String> {
        match (&fund.right, fund.state(self.day)) {
            (Some(right), _) => Err(format!("fund_reserved: {} reserved {name} on day {}", right.maker, right.day)),
            (None, "open") => Ok(()),
            _ => Err(format!("fund_closed: {name} closed on day {}", fund.closes)),
        }
    }

    pub(crate) fn put_fund(&mut self, name: Name, fund: Fund, orders: &[(Name, Claim)]) {
        if let Some(Right { maker, request, .. }) = &fund.right {
            self.fund_lists.insert(name!("by {maker} {request}"), name.clone());
            self.fund_lists.remove(&format!("due {:010} {name}", fund.closes));
        } else {
            for (id, _) in orders {
                self.fund_lists.insert(name!("in {id}"), name.clone());
                self.fund_lists.insert(name!("of {name} {id}"), Name::default());
            }
        }
        self.fund_lists.insert(name!("due {:010} {name}", fund.ends()), Name::default());
        self.funds.insert(name, fund);
    }

    fn funds_until(&self, day: u64) -> impl Iterator<Item = (Name, Name)> {
        let end = name!("{:010}", day + 1);
        self.live_funds("").take_while(move |(place, _)| *place < end)
    }

    /// The orders that still hold something in the live funds that end until this day.
    pub(crate) fn funded(&self, day: u64) -> impl Iterator<Item = (Name, Claim)> {
        self.funds_until(day)
            .flat_map(|(_, fund)| Vec::from_iter(self.fund_orders(&fund, "")))
            .filter(|(_, claim)| !claim.phase.is_over())
    }

    /// What the next day makes of the orders in funds.
    #[cold]
    pub(crate) fn day_endings(&self) -> Box<dyn Iterator<Item = (Name, Claim)> + '_> {
        let day = self.day + 1;
        Box::new(self.funded(day).map(move |(id, mut claim)| {
            claim.since = day;
            claim.phase = if claim.phase == Phase::Funding { Phase::Cancelled } else { Phase::Ignored };
            (id, claim)
        }))
    }

    /// What the end of a season makes of all offers of a ledger with funds. A ledger without any ends them in a loop
    /// of its own: looking there whether each is in a fund cost it 75 instructions per offer, also if nobody looked.
    #[cold]
    pub(crate) fn season_endings(&self) -> Box<dyn Iterator<Item = (Name, Claim)> + '_> {
        let others = self.list("offers", "").map(|(_, id, claim)| (id, claim));
        let others = others.filter(|(id, claim)| claim.reward.free > 0 && self.fund_of(id).is_none());
        let funded = self.funded(LAST_DAY).filter(|(_, claim)| claim.reward.free > 0);
        let ended = others.map(|order| (order, false)).chain(funded.map(|order| (order, true)));
        Box::new(ended.map(move |((id, mut claim), is_funded)| {
            claim.reward.free = 0;
            if is_funded && claim.phase == Phase::Offered {
                claim.amount = claim.reward.earned;
            } else {
                claim = claim.ending(self.day);
            }
            (id, claim)
        }))
    }

    pub(crate) fn end_funds(&mut self, day: u64) {
        for (place, _) in Vec::from_iter(self.funds_until(day)) {
            self.fund_lists.remove(&format!("due {place}"));
        }
    }
}
