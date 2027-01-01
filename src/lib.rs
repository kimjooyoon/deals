mod ask;
mod check;
mod fund;
#[cfg(test)]
mod funding;
#[cfg(test)]
mod leantests;
mod ledger;
mod local;
#[cfg(test)]
mod localcost;
#[cfg(test)]
mod localtests;
mod pool;
#[cfg(test)]
mod resuming;
mod rule;
#[rustfmt::skip]
mod rules;
#[cfg(test)]
mod tests;
mod tree;
#[cfg(test)]
mod verdicts;
#[cfg(test)]
mod watching;
#[cfg(test)]
mod waytests;
#[cfg(test)]
mod weigh;

pub use ask::{TOOL, todo};
pub use check::hash;
pub use fund::{Fund, Right, counted};
pub type Claim = ledger::Claim<lines::Name>;
pub type ClaimView<'a> = ledger::Claim<&'a str>;
pub type Records = lines::records::Records<Ledger>;

pub use ledger::{
    Activity, ClaimMarker, DemandChange, DemandMarker, EVENTS, ExactChange, ExactMarker, ExactMatch, ExactMatches,
    InputChecks, InputState, Ledger, PaidSources, Phase, PhaseDelta, PhaseIdDelta, PhaseIds, PhaseMarker, Place, Purse,
    bond, fee, is_proof, least,
};
pub use lines::{Signer, records::Pins};
pub use local::{Checkpoint, Code, Holder, LINE_BYTES, Refusal, Step, WITNESS_BYTES};
pub use pool::DemandGroup;
pub use rule::{RULES, Work};
pub use tree::{Hash, Key, Root, Sums};

pub fn rules_accept_dot(rules: &str) -> Result<bool, String> {
    if rules.len() as u64 > rules::PROOF_BYTES {
        return Err(format!("this has more than {} bytes", rules::PROOF_BYTES));
    }
    rule::check(rules)?;
    rule::accept(rules, ".")
}
