use super::*;

#[derive(Default)]
pub(super) struct Watches {
    pub(super) cursor: usize,
    pub(super) phases: Option<Box<PhaseWatch>>,
    pub(super) activity: Option<Box<ActivityWatch>>,
    pub(super) offers: Option<Box<OfferWatch>>,
    pub(super) outgrown: Option<Box<OfferWatch>>,
}

#[derive(Default)]
pub(super) struct PhaseHistory {
    epoch: std::sync::Arc<()>,
    sequence: u64,
    pub(super) ids: VecDeque<Name>,
    pub(super) bytes: usize,
}

impl PhaseHistory {
    fn since(&self, marker: &PhaseMarker) -> Option<std::collections::vec_deque::Iter<'_, Name>> {
        if !std::sync::Arc::ptr_eq(&self.epoch, &marker.0) {
            return None;
        }
        let count = usize::try_from(self.sequence.checked_sub(marker.1)?).ok()?;
        Some(self.ids.range(self.ids.len().checked_sub(count)?..))
    }
}

#[derive(Default)]
pub(super) struct WatchSessions {
    pub(super) history: Option<Box<PhaseHistory>>,
    pub(super) current: u8,
    pub(super) others: BTreeMap<u8, Watches>,
    pub(super) edits: Vec<(Name, WatchEdit)>,
    pub(super) events: usize,
    pub(super) bytes: usize,
    pub(super) unread: usize,
    pub(super) phases: bool,
    pub(super) activity: bool,
    pub(super) offers: bool,
    /// The append that the last offer edits are from, and the first of them.
    pub(super) append: Option<(u64, usize)>,
}

#[derive(Clone, Copy)]
pub(super) enum WatchEdit {
    Phase(Phase, bool, u16),
    Activity,
    Offer(bool),
}

impl Watches {
    fn catch_up(&mut self, edits: &[(Name, WatchEdit)], append: Option<(u64, usize)>) {
        for (at, (id, edit)) in edits.iter().enumerate().skip(self.cursor) {
            match *edit {
                WatchEdit::Phase(phase, doubted, count) => {
                    if let Some(watch) = &mut self.phases {
                        watch.record_run(id, count, phase, doubted);
                    }
                }
                WatchEdit::Activity => {
                    if let Some(watch) = &mut self.activity {
                        watch.mark(id);
                    }
                }
                WatchEdit::Offer(added) => {
                    let append = append.filter(|(_, first)| at >= *first).map(|(end, _)| end);
                    Ledger::edit_offers(&mut self.offers, &mut self.outgrown, id, added, append);
                }
            }
        }
        self.cursor = 0;
    }

    /// Goes on in `ledger`, which has read further, or which has the lines before an append that
    /// failed: `append` is where they end, and what the watches took in from there on never was.
    pub(super) fn resume(&mut self, ledger: &Ledger, append: Option<u64>) {
        if let Some(watch) = &mut self.phases {
            watch.resume(ledger);
        }
        if let Some(activity) = &mut self.activity {
            activity.pending.clear();
            for (i, slot) in activity.slots.iter_mut().enumerate() {
                slot.pending = true;
                activity.pending.push(i);
            }
        }
        let outgrown = self.outgrown.take();
        if let Some(end) = append {
            self.offers = self.offers.take().or(outgrown.filter(|watch| watch.append == end));
            if let Some(watch) = &mut self.offers {
                watch.resume(ledger, end);
            }
        }
    }
}

impl WatchSessions {
    fn park(
        &mut self,
        phases: Option<Box<PhaseWatch>>,
        activity: Option<Box<ActivityWatch>>,
        offers: Option<Box<OfferWatch>>,
    ) {
        self.phases |= phases.is_some();
        self.activity |= activity.is_some();
        self.offers |= offers.is_some();
        let cursor = self.edits.len();
        self.others.insert(self.current, Watches { cursor, phases, activity, offers, outgrown: None });
    }

    pub(super) fn take(&mut self, slot: u8, reset: bool) -> Watches {
        let Some(mut set) = self.others.remove(&slot) else { return Watches::default() };
        if set.cursor < self.edits.len() {
            if !reset {
                set.catch_up(&self.edits, self.append);
            }
            self.unread -= 1;
            if self.unread == 0 {
                self.flush();
            }
        }
        if reset { Watches::default() } else { set }
    }

    pub(super) fn push(&mut self, id: &str, edit: WatchEdit) {
        let needed = match edit {
            WatchEdit::Phase(..) => self.phases,
            WatchEdit::Activity => self.activity,
            WatchEdit::Offer(_) => self.offers,
        };
        if !needed || self.others.is_empty() {
            return;
        }
        if self.unread == self.others.len()
            && let WatchEdit::Phase(phase, doubt, _) = edit
            && let Some((start, WatchEdit::Phase(p, d, count))) = self.edits.last_mut()
            && *p == phase
            && *d == doubt
            && start.len() == id.len()
            && let Some((a, first)) = numbered_tail(start)
            && let Some((b, n)) = numbered_tail(id)
            && a == b
            && first + u32::from(*count) == n
        {
            *count += 1;
        } else {
            self.edits.push((Name::from(id), edit));
            self.bytes += id.len();
        }
        self.events += 1;
        self.unread = self.others.len();
        if self.events >= 32768 || self.edits.len() >= 8192 || self.bytes >= 256 * 1024 {
            self.flush();
        }
    }

    pub(super) fn flush(&mut self) {
        self.phases = false;
        self.activity = false;
        self.offers = false;
        for set in self.others.values_mut() {
            set.catch_up(&self.edits, self.append);
            self.phases |= set.phases.is_some();
            self.activity |= set.activity.is_some();
            self.offers |= set.offers.is_some();
        }
        self.append = self.append.map(|(end, _)| (end, 0));
        self.edits.clear();
        self.events = 0;
        self.bytes = 0;
        self.unread = 0;
    }
}

impl Ledger {
    pub fn select_watches(&self, slot: u8, reset: bool) {
        let mut sessions = self.sessions.lock().unwrap();
        let current = sessions.current;
        if current == slot && !reset {
            return;
        }
        let mut phases = self.watch.lock().unwrap();
        let mut activity = self.activity_watch.lock().unwrap();
        let mut offers = self.offers_since.lock().unwrap();
        if current != slot && (phases.is_some() || activity.is_some() || offers.is_some()) {
            sessions.park(phases.take(), activity.take(), offers.take());
        }
        let next = sessions.take(slot, reset);
        *phases = next.phases;
        *activity = next.activity;
        *offers = next.offers;
        sessions.current = slot;
    }

    pub fn phase_marker(&self) -> PhaseMarker {
        let mut sessions = self.sessions.lock().unwrap();
        let history = sessions.history.get_or_insert_default();
        PhaseMarker(history.epoch.clone(), history.sequence)
    }

    pub fn phase_range_unchanged(
        &self,
        marker: &PhaseMarker,
        prefix: &str,
        digits: usize,
        numbers: std::iter::StepBy<std::ops::Range<u32>>,
    ) -> bool {
        self.phase_positions(marker, prefix, digits, numbers, |_| false) == Some(true)
    }

    pub fn phase_range_changes(
        &self,
        marker: &PhaseMarker,
        prefix: &str,
        digits: usize,
        numbers: std::iter::StepBy<std::ops::Range<u32>>,
    ) -> Option<Vec<usize>> {
        let mut positions = Vec::new();
        self.phase_positions(marker, prefix, digits, numbers, |i| {
            positions.push(i);
            true
        })?;
        positions.sort_unstable();
        positions.dedup();
        Some(positions)
    }

    pub fn phase_ids_since(&self, marker: &PhaseMarker) -> Option<Vec<Name>> {
        let sessions = self.sessions.lock().unwrap();
        Some(sessions.history.as_ref()?.since(marker)?.cloned().collect())
    }

    fn phase_positions(
        &self,
        marker: &PhaseMarker,
        prefix: &str,
        digits: usize,
        numbers: std::iter::StepBy<std::ops::Range<u32>>,
        visit: impl FnMut(usize) -> bool,
    ) -> Option<bool> {
        let sessions = self.sessions.lock().unwrap();
        let edits = sessions.history.as_ref()?.since(marker)?;
        if edits.len() == 0 {
            return Some(true);
        }
        let count = numbers.len();
        let range = WatchRange::numbered(prefix, digits, numbers)?;
        Some(edits.rev().filter_map(|id| range.position(id).filter(|&i| i < count)).all(visit))
    }

    pub(super) fn record_phase(&mut self, id: &str, phase: Phase, doubted: bool) {
        if let Some(watch) = self.watch.get_mut().unwrap() {
            watch.record(id, phase, doubted);
        }
        let sessions = self.sessions.get_mut().unwrap();
        if let Some(history) = &mut sessions.history {
            if std::sync::Arc::strong_count(&history.epoch) == 1 || id.len() > 32768 || history.sequence == u64::MAX {
                sessions.history = None;
            } else {
                while history.ids.len() >= 256 || history.bytes + id.len() > 32768 {
                    history.bytes -= history.ids.pop_front().unwrap().len();
                }
                history.ids.push_back(id.into());
                history.bytes += id.len();
                history.sequence += 1;
            }
        }
        sessions.push(id, WatchEdit::Phase(phase, doubted, 1));
    }
}
