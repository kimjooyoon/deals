//! `deals`: settles a document in the Deals Language, and answers questions about it.

mod ask;
mod check;
mod ledger;
mod rule;
#[rustfmt::skip]
mod rules;
#[cfg(test)]
mod tests;

pub use ask::{TOOL, todo};
pub use check::hash;
pub type Claim = ledger::Claim<lines::Name>;
pub type ClaimView<'a> = ledger::Claim<&'a str>;

pub use ledger::{
    Activity, ClaimMarker, DemandChange, DemandMarker, EVENTS, ExactChange, ExactMarker, ExactMatch, Ledger,
    PaidSources, Phase, PhaseDelta, PhaseIdDelta, PhaseIds, Place, Purse, bond, fee, is_proof, least,
};
pub use rule::RULES;

/// Validate plain-text offer rules before publication and flag rules that pay for a dot.
pub fn rules_accept_dot(rules: &str) -> Result<bool, String> {
    if rules.len() as u64 > rules::PROOF_BYTES {
        return Err(format!("this has more than {} bytes", rules::PROOF_BYTES));
    }
    rule::check(rules)?;
    rule::accept(rules, ".")
}
