use super::*;

impl Ledger {
    pub fn proof<'a>(&self, word: &'a str) -> Result<&'a str, String> {
        let is_hex = |c: u8| c.is_ascii_digit() || (b'a'..=b'f').contains(&c);
        match word.split_once('-') {
            Some((_, hash)) if hash.len() != 64 || !hash.bytes().all(is_hex) => {
                Err(format!("{word} has no hash: 64 of 0-9 and a-f"))
            }
            Some(("sha256", _)) => Ok(word),
            Some(("check", hash)) if self.checks.contains_key(hash) => Ok(word),
            _ => Err(format!("the program of {word} isn't here: add `check HEX`")),
        }
    }

    pub(crate) fn prefix(&self, end: u64) -> Result<(u64, String), String> {
        use sha2::{Digest, Sha256};
        let mut hash = Sha256::new();
        let text = self.text.as_ref().ok_or("no document")?;
        let at = text.lines(0..end, |at, line| {
            hash.update(at.to_le_bytes());
            hash.update(line);
        });
        Ok((at.map_err(|e| e.to_string())?, lines::to_hex(&hash.finalize())))
    }

    pub(crate) fn finished(&self) -> impl Iterator<Item = (String, Claim)> {
        self.over.all().map(|(id, r)| (id, r.into()))
    }

    fn delivery_at(&self, id: &str) -> Result<u64, String> {
        self.find(id)
            .and_then(|claim| claim.content)
            .ok_or_else(|| format!("{id} brought no text: `claim {id}` says what became of it"))
    }

    pub(crate) fn delivery(&self, id: &str) -> Result<(String, std::range::Range<usize>), String> {
        self.original_at(self.delivery_at(id)?)
    }

    pub fn original_bytes(&self, id: &str) -> Result<Vec<u8>, String> {
        let (line, range) = self.delivery(id)?;
        check::bytes(&line[range])
    }

    pub fn content(&self, id: &str) -> Result<String, String> {
        let (line, range) = self.delivery(id)?;
        let digits = &line[range];
        Ok(String::from_utf8(check::bytes(digits)?).unwrap_or_else(|_| digits.to_owned()))
    }

    pub(super) fn with_original<T>(&self, at: u64, f: impl FnOnce(&str) -> Result<T, String>) -> Result<T, String> {
        let (line, range) = self.original_at(at)?;
        f(&line[range])
    }

    fn original_at(&self, at: u64) -> Result<(String, std::range::Range<usize>), String> {
        let line = self.text.as_ref().ok_or("no document")?.line(at).map_err(|e| e.to_string())?;
        let mut fields = [""; 6];
        let words = events::words_in(&EVENTS, &line, &mut fields)?;
        let range = line.substr_range(words.get(3).ok_or("no original")?).ok_or("no original")?;
        Ok((line, range))
    }

    pub fn has_text_rules(&self, proof: &str) -> bool {
        proof.strip_prefix("check-").and_then(|hash| self.checks.get(hash)).is_some_and(|hex| !hex.starts_with("00"))
    }

    pub fn rules(&self, proof: &str) -> Option<String> {
        let program = check::bytes(self.checks.get(proof.strip_prefix("check-")?)?).ok()?;
        check::rules(&program).map(str::to_string)
    }

    fn validate_draft(bytes: usize) -> Result<(), String> {
        let max = crate::rules::PROOF_BYTES;
        if bytes as u64 > max {
            return Err(format!("this has more than {max} bytes"));
        }
        Ok(())
    }

    pub fn draft_parts<'a>(
        &'a self,
        prefix: &'a str,
        texts: &'a [&str],
        suffix: &'a str,
    ) -> Result<impl Fn(&str) -> Option<usize> + 'a, (usize, String)> {
        self.draft_parts_within(prefix, texts, suffix, None)
    }

    /// As [`Ledger::draft_parts`]. A None says nothing once `work` is spent.
    pub fn draft_parts_within<'a>(
        &'a self,
        prefix: &'a str,
        texts: &'a [&str],
        suffix: &'a str,
        work: Option<&'a Work>,
    ) -> Result<impl Fn(&str) -> Option<usize> + 'a, (usize, String)> {
        let shared = prefix.len().saturating_add(suffix.len());
        let mut longest = 0;
        for (i, text) in texts.iter().enumerate() {
            let size = shared.saturating_add(text.len());
            Self::validate_draft(size).map_err(|e| (i, e))?;
            longest = longest.max(size);
        }
        Ok(move |proof: &str| {
            let program = check::bytes(self.checks.get(proof.strip_prefix("check-")?)?).ok()?;
            let rules = Rules::read(check::rules(&program)?).ok()?;
            let accepts = |text: &str| work.is_none_or(|w| w.take(rules.count(), text.len())) && rules.accept(text);
            if shared == 0 || texts.is_empty() {
                return texts.iter().position(|text| accepts(text));
            }
            let mut joined = String::with_capacity(longest);
            joined.push_str(prefix);
            texts.iter().position(|part| {
                joined.truncate(prefix.len());
                joined.push_str(part);
                joined.push_str(suffix);
                accepts(&joined)
            })
        })
    }

    pub fn draft<'a>(&'a self, text: &'a str) -> Result<impl FnMut(&str) -> Option<bool> + 'a, String> {
        self.draft_within(text, None)
    }

    /// As [`Ledger::draft`]. A None says nothing once `work` is spent.
    pub fn draft_within<'a>(
        &'a self,
        text: &'a str,
        work: Option<&'a Work>,
    ) -> Result<impl FnMut(&str) -> Option<bool> + 'a, String> {
        Self::validate_draft(text.len())?;
        let mut digest = None;
        let mut checks = HashMap::<Name, Option<bool>>::new();
        Ok(move |proof: &str| {
            if let Some(hash) = proof.strip_prefix("sha256-") {
                return Some(hash == digest.get_or_insert_with(|| check::hash(text.as_bytes())).as_str());
            }
            if let Some(result) = checks.get(proof) {
                return *result;
            }
            if work.is_some_and(Work::is_spent) {
                return None;
            }
            let rules = self.rules(proof);
            let rules = rules.filter(|rules| work.is_none_or(|w| w.take(rules.split(';').count(), text.len())));
            let result = rules.and_then(|rules| crate::rule::accept(&rules, text).ok());
            checks.insert(proof.into(), result);
            result
        })
    }

    /// Takes from `work` what [`Ledger::attempt`] needs for a text of so many bytes, unless too little is left.
    pub fn may_attempt(&self, proof: &str, bytes: usize, work: &Work) -> bool {
        if !proof.starts_with("check-") {
            return true;
        }
        match self.rules(proof) {
            Some(rules) => work.take(rules.split(';').count(), bytes),
            None => work.take(1, crate::rules::CHECK_STEPS as usize),
        }
    }

    pub fn attempt(&self, id: &str, content: &str) -> Result<bool, String> {
        let claim = self.find(id).ok_or(format!("there is no claim {id}"))?;
        if claim.proof.is_empty() {
            return Err(format!("{id} has no hash, so people have to judge it"));
        }
        self.is_right(&claim.proof, &check::bytes(content)?)
    }

    pub(super) fn is_right(&self, proof: &str, content: &[u8]) -> Result<bool, String> {
        match proof.split_once('-') {
            Some(("check", hash)) => {
                let program = self.checks.get(hash).ok_or("the program is gone")?;
                check::accepts(&check::bytes(program)?, content)
            }
            _ => Ok(proof == format!("sha256-{}", check::hash(content))),
        }
    }
}
