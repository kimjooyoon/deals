use super::*;

pub(super) struct TrackedClaims {
    pub(super) marker: ClaimMarker,
    pub(super) range: WatchRange,
    pub(super) count: usize,
    pub(super) runs: Vec<ClaimRun>,
    pub(super) scattered: Option<Box<ScatteredClaims>>,
}

pub(super) struct ScatteredClaims {
    pub(super) codes: ClaimCodes,
    pub(super) priors: Vec<Option<(Phase, Name)>>,
}

pub(super) enum ClaimCodes {
    Single(Vec<u64>),
    Mixed(Box<[u8]>),
}

pub(super) fn marked(words: &[u64]) -> impl Iterator<Item = usize> + '_ {
    words.iter().enumerate().flat_map(|(i, &word)| {
        let mut bits = word;
        std::iter::from_fn(move || {
            if bits == 0 {
                return None;
            }
            let offset = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            Some(i * 64 + offset)
        })
    })
}

impl ScatteredClaims {
    fn contains(&self, i: usize) -> bool {
        match &self.codes {
            ClaimCodes::Single(words) => words.get(i / 64).is_some_and(|w| w & (1 << (i % 64)) != 0),
            ClaimCodes::Mixed(bytes) => bytes[i] != 0,
        }
    }

    fn mark(&mut self, count: usize, range: std::ops::Range<usize>, code: u8) {
        if let ClaimCodes::Single(words) = &mut self.codes {
            if code == 1 {
                let len = range.end.div_ceil(64);
                if words.len() < len {
                    words.resize(len.next_power_of_two(), 0);
                }
                for i in range {
                    words[i / 64] |= 1 << (i % 64);
                }
                return;
            }
            let mut bytes = vec![0; count].into_boxed_slice();
            for i in marked(words) {
                bytes[i] = 1;
            }
            self.codes = ClaimCodes::Mixed(bytes);
        }
        if let ClaimCodes::Mixed(bytes) = &mut self.codes {
            bytes[range].fill(code);
        }
    }

    fn code(&mut self, prior: Option<(Phase, Name)>) -> Option<u8> {
        if let Some(i) = self.priors.iter().position(|p| *p == prior) {
            return Some((i + 1) as u8);
        }
        if self.priors.len() == 64 {
            return None;
        }
        self.priors.push(prior);
        Some(self.priors.len() as u8)
    }

    fn from_runs(count: usize, runs: Vec<ClaimRun>) -> Self {
        let mut edits = Self { codes: ClaimCodes::Single(Vec::new()), priors: Vec::new() };
        for run in runs {
            let code = edits.code(run.prior).expect("at most 64 original runs");
            edits.mark(count, run.start as usize..run.end as usize, code);
        }
        edits
    }
}

pub(super) struct ClaimRun {
    pub(super) start: u32,
    pub(super) end: u32,
    pub(super) prior: Option<(Phase, Name)>,
}

impl Ledger {
    pub fn track_claims(
        &self,
        prefix: &str,
        digits: usize,
        numbers: std::iter::StepBy<std::ops::Range<u32>>,
    ) -> Option<ClaimMarker> {
        let count = numbers.len();
        let range = WatchRange::numbered(prefix, digits, numbers)?;
        let marker = ClaimMarker(std::sync::Arc::new(()));
        *self.tracked.lock().unwrap() = Some(Box::new(TrackedClaims {
            marker: ClaimMarker(marker.0.clone()),
            range,
            count,
            runs: Vec::new(),
            scattered: None,
        }));
        Some(marker)
    }

    pub fn release_claims(&self, marker: ClaimMarker) {
        let mut slot = self.tracked.lock().unwrap();
        if slot.as_ref().is_some_and(|t| std::sync::Arc::ptr_eq(&t.marker.0, &marker.0)) {
            *slot = None;
        }
    }

    pub fn visit_claim_changes(
        &self,
        marker: &mut ClaimMarker,
        mut visit: impl FnMut(u32, &str, Option<(Phase, &str)>) -> Option<()>,
    ) -> Option<()> {
        use std::fmt::Write;
        let mut slot = self.tracked.lock().unwrap();
        let tracked = slot.as_mut()?;
        if !std::sync::Arc::ptr_eq(&tracked.marker.0, &marker.0) {
            return None;
        }
        if tracked.runs.is_empty() && tracked.scattered.is_none() {
            return Some(());
        }
        let WatchRange { stem, first, step, digits, .. } = &tracked.range;
        let (mut id, first, step, digits) = (stem.to_string(), *first, *step, *digits);
        let prefix = id.len();
        let runs = std::mem::take(&mut tracked.runs);
        let scattered = tracked.scattered.take();
        drop(slot);
        let mut emit = |i: u32, prior: &Option<(Phase, Name)>| {
            let number = (first + step * i as i64) as u32;
            id.truncate(prefix);
            write!(id, "{number:0digits$}").ok()?;
            visit(number, &id, prior.as_ref().map(|(phase, by)| (*phase, by.as_str())))
        };
        for run in runs {
            for i in run.start..run.end {
                emit(i, &run.prior)?;
            }
        }
        if let Some(edits) = scattered {
            match &edits.codes {
                ClaimCodes::Single(words) => {
                    for i in marked(words) {
                        emit(i as u32, &edits.priors[0])?;
                    }
                }
                ClaimCodes::Mixed(bytes) => {
                    for (i, &code) in bytes.iter().enumerate() {
                        if code != 0 {
                            emit(i as u32, &edits.priors[usize::from(code) - 1])?;
                        }
                    }
                }
            }
        }
        Some(())
    }

    pub(super) fn track_edits<'a>(&mut self, ids: impl Iterator<Item = (&'a Name, Option<Name>)>) {
        let append = self.append();
        let outgrown = &mut self.outgrown_claims;
        let mut end = |slot: &mut Option<Box<TrackedClaims>>| *outgrown = append.zip(slot.take());
        let slot = self.tracked.get_mut().unwrap();
        let Some(tracked) = slot else { return };
        for (id, target) in ids {
            let Some(i) = tracked.range.position(id).filter(|&i| i < tracked.count) else { continue };
            let original =
                || target.map(|by| (Phase::Offered, by)).or_else(|| self.open.view(id).map(|c| (c.phase, c.by.into())));
            if let Some(edits) = &mut tracked.scattered {
                if !edits.contains(i) {
                    let Some(code) = edits.code(original()) else {
                        end(slot);
                        break;
                    };
                    edits.mark(tracked.count, i..i + 1, code);
                }
                continue;
            }
            let i = i as u32;
            let runs = &mut tracked.runs;
            let at = runs.partition_point(|r| r.end <= i);
            if runs.get(at).is_some_and(|r| r.start <= i) {
                continue;
            }
            let prior = original();
            let left = at > 0 && runs[at - 1].end == i && runs[at - 1].prior == prior;
            let right = runs.get(at).is_some_and(|r| r.start == i + 1 && r.prior == prior);
            if left {
                runs[at - 1].end = if right { runs.remove(at).end } else { i + 1 };
            } else if right {
                runs[at].start = i;
            } else if runs.len() == 64 {
                if tracked.count > 32768 {
                    end(slot);
                    break;
                }
                let mut edits = ScatteredClaims::from_runs(tracked.count, std::mem::take(runs));
                let Some(code) = edits.code(prior) else {
                    tracked.scattered = Some(Box::new(edits));
                    end(slot);
                    break;
                };
                edits.mark(tracked.count, i as usize..i as usize + 1, code);
                tracked.scattered = Some(Box::new(edits));
            } else {
                runs.insert(at, ClaimRun { start: i, end: i + 1, prior });
            }
        }
    }
}
