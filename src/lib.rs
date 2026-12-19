//! `deals`: settles a document in the Deals Language, and answers questions about it.

mod ask;
mod check;
mod ledger;
#[rustfmt::skip]
mod rules;
#[cfg(test)]
mod tests;

pub use ask::{TOOL, ended, todo};
pub use ledger::{Claim, EVENTS, Ledger, Phase, Place, Purse, bond, fee, is_proof, least};
