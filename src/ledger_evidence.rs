use super::{Ledger, Name, Phase, Work, check};
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InputState {
    Paid,
    Matched,
    Mismatch,
    Pending,
}

pub struct InputChecks<'a, B = Work> {
    ledger: &'a Ledger,
    rules: B,
    bytes: Work,
    checked: HashMap<(u64, Name), bool>,
    reads: usize,
}

impl<'a> InputChecks<'a> {
    pub fn new(ledger: &'a Ledger, limit: u64) -> Self {
        Self::with_work(ledger, limit, Work::new(limit))
    }
}

impl<'a, B: std::borrow::Borrow<Work>> InputChecks<'a, B> {
    pub fn with_work(ledger: &'a Ledger, byte_limit: u64, rules: B) -> Self {
        Self { ledger, rules, bytes: Work::new(byte_limit), checked: HashMap::new(), reads: 0 }
    }

    pub fn reads(&self) -> usize {
        self.reads
    }

    pub fn decide(&mut self, id: &str, required: &str, may_read: bool) -> InputState {
        let Some(claim) = self.ledger.find(id) else { return InputState::Pending };
        let Some(at) = claim.content else { return InputState::Pending };
        if claim.phase != Phase::Paid || self.ledger.proof(required).is_err() {
            return InputState::Pending;
        }
        if claim.proof == required {
            return InputState::Paid;
        }
        if !may_read {
            return InputState::Pending;
        }
        let key = (at, Name::from(required));
        let accepted = if let Some(&matched) = self.checked.get(&key) {
            matched
        } else {
            let hash = required.strip_prefix("sha256-");
            let rules = self.rules.borrow();
            if self.reads >= 4096
                || self.bytes.is_spent()
                || (hash.is_none() && (rules.is_spent() || !self.ledger.has_text_rules(required)))
            {
                return InputState::Pending;
            }
            self.reads += 1;
            let result = self.ledger.with_original(at, |digits| {
                if !self.bytes.take(1, digits.len() / 2) {
                    return Ok(None);
                }
                let raw = check::bytes(digits)?;
                if let Some(hash) = hash {
                    return Ok(Some(check::hash(&raw) == hash));
                }
                let Ok(text) = std::str::from_utf8(&raw) else { return Ok(None) };
                let mut draft = self.ledger.draft_within(text, Some(rules))?;
                Ok(draft(required))
            });
            let Ok(Some(matched)) = result else { return InputState::Pending };
            self.checked.insert(key, matched);
            matched
        };
        if accepted { InputState::Matched } else { InputState::Mismatch }
    }
}

#[cfg(test)]
#[path = "ledger_evidence_tests.rs"]
mod tests;
