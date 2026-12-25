mod ask;
mod check;
mod fund;
#[cfg(test)]
mod funding;
mod ledger;
mod pool;
#[cfg(test)]
mod resuming;
mod rule;
#[rustfmt::skip]
mod rules;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod verdicts;
#[cfg(test)]
mod watching;
#[cfg(test)]
mod weigh;

pub use ask::{TOOL, todo};
pub use check::hash;
pub use fund::{Fund, Right, counted};
pub type Claim = ledger::Claim<lines::Name>;
pub type ClaimView<'a> = ledger::Claim<&'a str>;

pub use ledger::{
    Activity, ClaimMarker, DemandChange, DemandMarker, EVENTS, ExactChange, ExactMarker, ExactMatch, ExactMatches,
    Ledger, PaidSources, Phase, PhaseDelta, PhaseIdDelta, PhaseIds, PhaseMarker, Place, Purse, bond, fee, is_proof,
    least,
};
pub use pool::DemandGroup;
pub use rule::{RULES, Work};

pub fn rules_accept_dot(rules: &str) -> Result<bool, String> {
    if rules.len() as u64 > rules::PROOF_BYTES {
        return Err(format!("this has more than {} bytes", rules::PROOF_BYTES));
    }
    rule::check(rules)?;
    rule::accept(rules, ".")
}
