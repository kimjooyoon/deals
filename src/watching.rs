use std::collections::{BTreeMap, BTreeSet};
use std::panic::{AssertUnwindSafe, catch_unwind};

use lines::Document;
use lines::dice::{Dice, rounds};

use crate::ledger::{Ledger, PhaseIds};
use crate::rules::WINDOW;
use crate::tests::sha;
use crate::weigh::heap;

type Changes<T> = BTreeMap<&'static str, Vec<T>>;

#[derive(Debug, Clone)]
pub(crate) enum By {
    Ids,
    Block,
    Numbers { digits: usize, first: u32, step: u32 },
    Sparse { digits: usize, values: Vec<u32> },
}

#[derive(Debug, Clone)]
pub(crate) struct Setup {
    prefix: String,
    ids: Vec<String>,
    repeat: usize,
    by: By,
    quiet: bool,
}

pub(crate) struct Plain {
    ids: Vec<String>,
    last: Vec<&'static str>,
    pub(crate) token: String,
}

fn label(ledger: &Ledger, id: &str) -> &'static str {
    ledger.find(id).map_or("missing", |claim| claim.phase_name())
}

impl Plain {
    fn new(ledger: &Ledger, setup: &Setup, revision: &str) -> Self {
        let block: Vec<_> = setup.ids.iter().map(|id| format!("{}{id}", setup.prefix)).collect();
        let ids = (0..setup.repeat).flat_map(|_| block.clone()).collect::<Vec<_>>();
        let mut text = revision.as_bytes().to_vec();
        for id in &ids {
            text.extend((id.len() as u64).to_le_bytes());
            text.extend(id.as_bytes());
        }
        Plain { last: ids.iter().map(|id| label(ledger, id)).collect(), token: sha(&text), ids }
    }

    fn changes(&self, ledger: &Ledger) -> Changes<usize> {
        let mut changes = Changes::new();
        for (i, id) in self.ids.iter().enumerate() {
            let now = label(ledger, id);
            if now != self.last[i] {
                changes.entry(now).or_default().push(i);
            }
        }
        changes
    }

    fn counts(&self) -> BTreeMap<&'static str, usize> {
        let mut counts = BTreeMap::new();
        self.last.iter().for_each(|label| *counts.entry(*label).or_default() += 1);
        counts
    }

    fn advance(&mut self, changes: &Changes<usize>, revision: &str) {
        for (label, positions) in changes {
            positions.iter().for_each(|&i| self.last[i] = label);
        }
        if !changes.is_empty() {
            self.token = sha(format!("{}:{revision}", self.token).as_bytes());
        }
    }
}

fn same<T: PartialEq + std::fmt::Debug>(what: &str, got: T, want: T) -> Result<(), String> {
    if got == want { Ok(()) } else { Err(format!("{what}: {got:?}, plainly {want:?}")) }
}

pub(crate) fn register(ledger: &Ledger, setup: &Setup, revision: &str) -> Result<Plain, String> {
    let plain = Plain::new(ledger, setup, revision);
    let ids: Vec<_> = setup.ids.iter().map(String::as_str).collect();
    let mut labels = Vec::new();
    let (prefix, repeat) = (&*setup.prefix, setup.repeat);
    let made = match &setup.by {
        By::Ids => {
            let (token, all) = ledger.watch_prefixed_phases(prefix, &ids.repeat(repeat), revision);
            labels = all[..ids.len()].to_vec();
            same("all labels", all, labels.repeat(repeat))?;
            Some((token, plain.counts()))
        }
        By::Block => ledger.watch_phase_block(prefix, &ids, revision, repeat, Some(&mut labels)),
        By::Numbers { digits, first, step } => {
            let numbers = (*first..first + step * ids.len() as u32).step_by(*step as usize);
            ledger.watch_numbered_phases(prefix, *digits, numbers, revision, repeat, |label| labels.push(label))
        }
        By::Sparse { digits, values } => {
            let values = values.clone();
            ledger.watch_sparse_phases(prefix, *digits, values, revision, repeat, |label| labels.push(label))
        }
    };
    same("start", made, Some((plain.token.clone(), plain.counts())))?;
    let labels: Vec<_> = labels.into_iter().map(|label| label.unwrap_or("missing")).collect();
    same("labels", &labels[..], &plain.last[..ids.len()])?;
    Ok(plain)
}

fn names(ids: PhaseIds) -> Vec<String> {
    let mut names: Vec<_> = match ids {
        PhaseIds::Names { prefix, tails } => tails.iter().map(|tail| format!("{prefix}{tail}")).collect(),
        PhaseIds::Numbers { prefix, first, step, ranks } => {
            let (start, digits) = (first.parse::<i64>().unwrap(), first.len());
            ranks.iter().map(|&rank| format!("{prefix}{:0digits$}", start + step * rank as i64)).collect()
        }
    };
    names.sort();
    names
}

fn read(ledger: &Ledger, plain: &mut Plain, how: u64, revision: &str) -> Result<bool, String> {
    let old = plain.token.clone();
    let positions = plain.changes(ledger);
    plain.advance(&positions, revision);
    let counts = plain.counts();
    let same_ids = |got: Changes<String>| {
        let unique = |all: &Vec<usize>| all.iter().map(|&i| plain.ids[i].clone()).collect::<BTreeSet<_>>();
        let want = positions.iter().map(|(label, all)| (*label, unique(all).into_iter().collect())).collect();
        same("ids", got, want)
    };
    same("wrong token", ledger.phase_counts("wrong", revision), None)?;
    let gone = "the token is gone";
    let (token, now) = match how {
        1 | 2 => {
            let delta = if how == 1 { Ledger::phase_delta } else { Ledger::distinct_phase_delta };
            let mut delta = delta(ledger, &old, revision, true).ok_or(gone)?;
            delta.expand();
            let mut want = positions.clone();
            if how == 2 {
                let mut first = BTreeMap::new();
                plain.ids.iter().enumerate().for_each(|(i, id)| _ = first.entry(id).or_insert(i));
                want.values_mut().for_each(|all| all.retain(|&i| first[&plain.ids[i]] == i));
            }
            same("positions", delta.changes, want)?;
            (delta.watch, delta.counts.unwrap())
        }
        3 => {
            let delta = ledger.phase_id_delta(&old, revision, true).ok_or(gone)?;
            same_ids(delta.changes)?;
            (delta.watch, delta.counts.unwrap())
        }
        4 => {
            let delta = ledger.packed_phase_ids(&old, revision, true).ok_or(gone)?;
            same_ids(delta.changes.into_iter().map(|(label, ids)| (label, names(ids))).collect())?;
            (delta.watch, delta.counts.unwrap())
        }
        _ => ledger.phase_counts(&old, revision).ok_or(gone)?,
    };
    same("token", &token, &plain.token)?;
    same("counts", now, counts)?;
    if !positions.is_empty() {
        same("old token", ledger.phase_counts(&old, revision), None)?;
    }
    Ok(!positions.is_empty())
}

fn follow(setup: &Setup, events: &[(u64, String)]) -> Result<[u64; 2], String> {
    let mut ledger = Ledger::default();
    for line in ["judge u3", "judge u4", "deposit u0 9000000", "deposit u1 9000000", "deposit u2 9000000"] {
        ledger.add(0, line).unwrap();
    }
    let mut plain = register(&ledger, setup, "start")?;
    let (mut parked, mut read_, mut most) = (false, 0, 0);
    for (step, (how, line)) in events.iter().enumerate() {
        let failed = |e: String| format!("after event {step}: {e}");
        let before = ledger.phase_totals().get("paid").copied().unwrap_or(0);
        _ = ledger.add(0, line);
        most = most.max(ledger.phase_totals().get("paid").copied().unwrap_or(0) - before);
        if !setup.quiet {
            let changed = !plain.changes(&ledger).is_empty();
            same("alert", ledger.phase_alerts()[0], Some(changed)).map_err(failed)?;
        }
        let revision = step.to_string();
        match how {
            0 => continue,
            7 if !parked => {
                ledger.select_watches(1, false);
                parked = true;
                continue;
            }
            _ if parked => {
                ledger.select_watches(0, false);
                parked = false;
            }
            _ => {}
        }
        if *how == 8 {
            let old = std::mem::replace(&mut plain, register(&ledger, setup, &revision).map_err(failed)?).token;
            same("replaced token", ledger.phase_counts(&old, &revision), None).map_err(failed)?;
        } else {
            read_ += u64::from(read(&ledger, &mut plain, *how, &revision).map_err(failed)?);
        }
    }
    Ok([read_, most])
}

fn shrink<T: Clone>(mut events: Vec<T>, fails: impl Fn(&[T]) -> bool) -> Vec<T> {
    let mut size = events.len().div_ceil(2);
    while size > 0 {
        let mut at = 0;
        while at < events.len() {
            let fewer = [&events[..at], &events[(at + size).min(events.len())..]].concat();
            if fails(&fewer) { events = fewer } else { at += size }
        }
        size = if size == 1 { 0 } else { size.div_ceil(2) };
    }
    events
}

pub(crate) fn shape(dice: &mut Dice, big: Option<usize>) -> (Setup, Vec<String>, usize) {
    let n = if big.is_some() { 1100 } else { [1, 2, 5, 127, 128, 129, 130, 256, 257][dice.roll(9) as usize] };
    let kind = big.unwrap_or(dice.roll(8) as usize);
    let digits = 1 + dice.roll(5) as usize;
    let (first, step) =
        ([0, 1, 7, 95, 990][dice.roll(5) as usize], if big.is_some() { 1 } else { 1 + dice.roll(3) as u32 });
    let mut by = if dice.roll(2) == 0 { By::Ids } else { By::Block };
    let mut prefix = ["", "job-", "k7", "a.10"][if big.is_some() { 1 } else { dice.roll(4) as usize }].to_string();
    let decimal = |i: u32| format!("{:0digits$}", first + step * i);
    let mut ids: Vec<String> = (0..n as u32).map(decimal).collect();
    match kind {
        0 => by = By::Numbers { digits, first, step },
        1 => ids.reverse(),
        2 => (1..n).rev().for_each(|i| ids.swap(i, dice.roll(i as u64 + 1) as usize)),
        3 => {
            let mut last = first;
            let values: Vec<_> = (0..n)
                .map(|_| {
                    last += 1 + dice.roll(3) as u32;
                    last
                })
                .collect();
            ids = values.iter().map(|value| format!("{value:0digits$}")).collect();
            by = By::Sparse { digits, values };
        }
        4 => ids = (0..n).map(|i| format!("공통-{:x}{}-값", i * 37 % 1101, ["가", "각"][i % 2])).collect(),
        5 => ids = (0..n).map(|_| decimal(dice.roll(n as u64 / 2 + 1) as u32)).collect(),
        6 => {
            let long = "0123456789".repeat(4);
            ids = (0..n).map(|i| format!("{}{}{}", &long[..i % 40], i / 40, &long[i % 40 + 1..])).collect();
        }
        _ => ids.iter_mut().for_each(|id| *id = format!("x{id}.p")),
    }
    if prefix.is_empty() && dice.roll(2) == 0 {
        prefix = "u-".into();
    }
    let mut near = BTreeSet::new();
    for id in ids.iter().step_by(ids.len().div_ceil(8)) {
        let full = format!("{prefix}{id}");
        near.extend([format!("{prefix}0{id}"), format!("{full}0"), format!("z{full}"), format!("{full}.p")]);
        near.extend(full.char_indices().last().map(|(at, _)| full[..at].to_owned()));
        near.extend(["1", "9"].map(|digit| full.replacen(|c: char| c.is_ascii_digit(), digit, 1)));
    }
    near.remove("");
    let repeat = if dice.roll(3) == 0 { 3 } else { 1 };
    let names = ids.iter().map(|id| format!("{prefix}{id}")).chain(near).collect();
    (Setup { prefix, ids, repeat, by, quiet: dice.roll(4) == 0 }, names, kind)
}

const WATCH_ROUNDS: u64 = 600;

fn watch_round(round: u64, dice: &mut Dice) -> [u64; 11] {
    let big = round.is_multiple_of(25).then_some((round / 25 % 8) as usize);
    let (mut setup, names, kind) = shape(dice, big);
    let mut events = Vec::new();
    if big.is_some() {
        setup.quiet = round % 400 < 200;
        for event in ["offer NAME u0 5 u1", "claim NAME u1"] {
            events.extend(names.iter().take(1100).map(|name| {
                let how = if setup.quiet { 0 } else { dice.roll(200) };
                (if how > 8 { 0 } else { how }, event.replace("NAME", name))
            }));
            let at = events.len() - 1100;
            events[at].0 = 7;
            events.push((1 + dice.roll(5), "day".into()));
        }
        events.push((7, "day".into()));
        events.extend((1..WINDOW).map(|_| (if setup.quiet { 0 } else { dice.roll(6) }, "day".into())));
    }
    let mut recent = vec![names[0].clone()];
    for _ in 0..100 {
        let (a, b, judge) = (dice.roll(3), dice.roll(3), 3 + dice.roll(2));
        let old = recent[recent.len() - 1 - dice.roll(recent.len().min(6) as u64) as usize].clone();
        let new = names[dice.roll(names.len() as u64) as usize].clone();
        let line = match dice.roll(16) {
            0..5 => {
                recent.push(new.clone());
                format!("offer {new} u{a} {}", 1 + dice.roll(40))
            }
            5..8 => format!("claim {old} u{b}"),
            8 => format!("cancel {old} u{a}"),
            9 => format!("accept {old} u{a}"),
            10 => format!("dispute {old} u{a}"),
            11 => format!("clear {old} u{judge}"),
            12 => format!("refute {old} u{judge}"),
            13 => format!("pay u{a} u{b} 3 {new}"),
            14 if dice.roll(4) == 0 => format!("grant u{a} 9\noffer {new} u{a} 9000009\nseason"),
            _ => "day".into(),
        };
        events.extend(line.lines().map(|line| (dice.roll(9), line.to_string())));
    }
    let play = |events: &[(u64, String)]| {
        catch_unwind(AssertUnwindSafe(|| follow(&setup, events))).unwrap_or_else(|_| Err("it panicked".into()))
    };
    let [read, most] = play(&events).unwrap_or_else(|_| {
        let least = shrink(events, |events| play(events).is_err());
        panic!("{}\n{setup:?}\n{least:#?}", play(&least).unwrap_err())
    });
    let mut counts = [0; 11];
    (counts[kind], counts[8], counts[9], counts[10]) = (1, read, u64::from(most >= 1024), u64::from(setup.quiet));
    counts
}

#[test]
#[ignore]
fn replay_watch_round() {
    lines::dice::replay("DEALS_WATCH_ROUND", WATCH_ROUNDS, watch_round);
}

#[test]
fn every_watch_agrees_with_a_plain_one_after_every_event() {
    let counts = rounds(WATCH_ROUNDS, watch_round);
    assert!(counts[..8].iter().all(|kind| *kind > 50) && counts[8] > 5000, "{counts:?}");
    assert!(counts[9] > 12 && counts[10] > 80, "{counts:?}");
}

#[test]
fn a_failing_sequence_shrinks_to_what_fails() {
    let fails = |events: &[u32]| events.contains(&7) && events.iter().filter(|n| *n % 10 == 3).count() > 1;
    let least = shrink((0..100).collect(), fails);
    assert!(least.len() == 3 && fails(&least), "{least:?}");
}

fn watched(kind: &str) -> [i64; 2] {
    let mut ledger = Ledger::default();
    ledger.add(0, "deposit p 100000000").unwrap();
    let mut ids: Vec<_> = (0..32768).map(|i| format!("j{i:05}")).collect();
    if kind != "uniform" {
        for (i, id) in ids.iter().enumerate().filter(|(i, _)| i % 4 != 0) {
            let line = if i % 4 == 3 { format!("pay p m 2 {id}") } else { format!("offer {id} p 2") };
            ledger.add(0, &line).unwrap();
            if i % 4 == 2 {
                ledger.add(0, &format!("cancel {id} p")).unwrap();
            }
        }
        ledger.settle();
    }
    if kind == "shuffled" {
        let mut dice = Dice(7);
        (1..ids.len()).rev().for_each(|i| ids.swap(i, dice.roll(i as u64 + 1) as usize));
    }
    let ids: Vec<_> = ids.iter().map(String::as_str).collect();
    let (_, [held, blocks, _]) = heap(|| drop(ledger.watch_prefixed_phases("", &ids, "start")));
    [held, blocks]
}

#[test]
fn a_watch_of_32768_mixed_states_keeps_no_more_than_it_did() {
    let [held, blocks] = watched("mixed");
    assert!(held <= 135_844 && blocks <= 265, "{held} {blocks}");
}

#[test]
#[ignore = "a measurement"]
fn watch_heap() {
    for kind in ["mixed", "uniform", "shuffled"] {
        let [held, blocks] = watched(kind);
        println!("measured watch.{kind}.held {held} bytes");
        println!("measured watch.{kind}.blocks {blocks} allocations");
    }
}
