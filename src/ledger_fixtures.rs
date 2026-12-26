use super::*;

#[cfg(test)]
impl Ledger {
    /// As after so many lines that nobody can wait for them: this is with somebody, and this was withdrawn.
    pub(crate) fn hold(&mut self, who: &str, purse: Purse, withdrawn: Purse) {
        self.people.update(who.into(), |there| *there = Some(purse));
        (self.state.issued, self.state.withdrawn) = (purse.plus(withdrawn).unwrap(), withdrawn);
    }

    /// The saved bytes of each field.
    pub(crate) fn fields(&mut self) -> Vec<(&'static str, Vec<u8>)> {
        lines::Document::settle(self);
        // Packs what is saved, and picks the ids.
        lines::Document::parts(self);
        fn all<'a>(parts: impl IntoIterator<Item = &'a mut dyn Part>) -> Vec<&'a mut dyn Part> {
            parts.into_iter().collect()
        }
        let fields = [
            ("over", all(self.over.parts())),
            ("people", all(self.people.parts())),
            ("purchases", all(self.purchases.parts())),
            ("committed", all(self.committed.parts())),
            ("sources", all(self.sources.parts())),
            ("source_rows", vec![&mut self.source_rows]),
            ("funds", all(self.funds.parts())),
            ("fund_lists", all(self.fund_lists.parts())),
            ("undecided", all(self.undecided.parts())),
            ("lost", all(self.lost.parts())),
            ("open.rows", all(self.open.rows.parts())),
            ("open.proofs", vec![&mut self.open.proofs]),
            ("open.counts", vec![&mut self.open.counts]),
            ("lists", all(self.lists.parts())),
            ("ids.dictionary", vec![&mut self.ids.dictionary]),
            ("ids.ranges", vec![&mut self.ids.ranges]),
            ("ids.bytes", vec![&mut self.ids.bytes]),
            ("state", vec![&mut self.state]),
        ];
        fields.into_iter().map(|(name, parts)| (name, crate::tests::written(parts).1)).collect()
    }

    /// The keys of the lists with the ids they stand for.
    pub(crate) fn listed(&self) -> Vec<String> {
        let full = |key: &str| {
            let (list, raw) = key.rsplit_once(' ').unwrap();
            format!("{list} {}", self.ids.decode(raw))
        };
        self.lists.from("").map(|(key, ())| full(key)).collect()
    }

    pub(super) fn edits(&self, marker: &mut ClaimMarker) -> Option<BTreeMap<Name, Option<(Phase, Name)>>> {
        let mut edits = BTreeMap::new();
        self.visit_claim_changes(marker, |_, id, prior| {
            edits.insert(id.into(), prior.map(|(phase, by)| (phase, by.into())));
            Some(())
        })?;
        Some(edits)
    }
}

#[cfg(test)]
pub(super) fn archive_fault() -> Result<(), String> {
    let left = FAIL_ARCHIVE.get();
    FAIL_ARCHIVE.set(left.saturating_sub(1));
    if left == 1 {
        return Err(std::io::Error::other("injected archive error").to_string());
    }
    Ok(())
}
