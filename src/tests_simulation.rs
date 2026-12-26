use super::*;

const LEDGER_ROUNDS: u64 = 20_000;

fn ledger_round(round: u64, dice: &mut Dice) -> [u64; 5] {
    let [mut proved, mut paid, mut refuted, mut lapsed, mut ended] = [0; 5];
    let mut ledger = ledger();
    _ = ["judge u3", "judge u4"].map(|line| add(&mut ledger, line).unwrap());
    let (mut started, mut today) = ([0; 200], 0);
    let payers = ["u0", "u1", "u2", "u3", "u4", "u0"];
    let mut baseline = round.is_multiple_of(64).then(|| ledger.watch_activity(&payers, "start"));
    for step in 0..120 {
        let (a, b, n) = (dice.roll(5), dice.roll(5), 1 + dice.roll(60));
        let c = ledger.claims().len() as u64 + 1 - dice.roll(4).min(ledger.claims().len() as u64);
        let line = match dice.roll(if round.is_multiple_of(2) { 17 } else { 20 }) {
            0 => format!("grant u{a} {}", n * 5),
            1 => format!("deposit u{a} {}", n * 5),
            2 | 3 => format!("pay u{a} u{b} {n}"),
            4 => format!("withdraw u{a} {n}"),
            5 => format!("offer c{c} u{b} {}", 1 + n / 4),
            6 => format!("claim c{c} u{a}"),
            7 => format!("dispute c{c} u{a}"),
            8 => format!("clear c{c} u{a}"),
            9 => format!("refute c{c} u{a}"),
            10 | 11 => "day".into(),
            17 => format!("offer c{c} u{b} {} sha256-{}", 1 + n / 4, sha(format!("{c}").as_bytes())),
            18 | 19 => format!("prove c{c} u{a} {}", hex(format!("{}", c + dice.roll(3) / 2).as_bytes())),
            12 if dice.roll(4) == 0 => "season".into(),
            13 if dice.roll(4) == 0 => format!("cancel c{c} u{b}"),
            16 => format!("accept c{c} u{b}"),
            14 | 15 => {
                let rolled = [dice.roll(5), dice.roll(5), c, 1 + dice.roll(60)];
                let mut people = rolled[..2].iter().cycle();
                dice.event(&crate::EVENTS, &mut |word| match word {
                    "NAME" => format!("c{}", rolled[2]),
                    "WHO" => format!("u{}", people.next().unwrap()),
                    "N" => rolled[3].to_string(),
                    "HEX" => hex(format!("{}", rolled[2]).as_bytes()),
                    _ => format!("sha256-{}", sha(format!("{}", rolled[2]).as_bytes())),
                })
            }
            _ => "day".into(),
        };
        let in_time = today < started[c as usize] + WINDOW;
        let (places, claims) = (all(ledger.places()), ledger.claims());
        let mut totals = std::collections::BTreeMap::new();
        for c in claims.values() {
            *totals.entry(c.phase_name()).or_insert(0u64) += 1;
        }
        assert_eq!(ledger.phase_totals(), totals, "before {line}");
        let expected = places.iter().fold((0, 0), |(people, held), (place, purse)| match place {
            Place::Person(_) => (people + purse.sum(), held),
            Place::Reward(_) | Place::Bond(_) | Place::Stake(_) => (people, held + purse.sum()),
            _ => (people, held),
        });
        assert_eq!(ledger.audited_balances(), expected, "{line}");
        let refused = ledger.add(0, &line).is_err();
        if let Some((token, rows)) = &mut baseline {
            let (next, changes) = ledger.activity_changes(token, &step.to_string()).unwrap();
            assert_eq!(changes.is_empty(), next == *token);
            assert!(changes.windows(2).all(|pair| pair[0].0 < pair[1].0));
            for (i, row) in changes {
                assert_ne!(rows[i], row);
                rows[i] = row;
            }
            *token = next;
            assert_eq!(*rows, payers.map(|p| ledger.activity(p)), "{line}");
        }
        if refused {
            assert_eq!(ledger.phase_totals(), totals, "after {line}");
            assert_eq!(ledger.audited_balances(), expected);
            assert!(all(ledger.places()) == places && ledger.claims() == claims, "{line}");
            continue;
        }
        match line.split(' ').next().unwrap() {
            event @ ("claim" | "clear" | "dispute") => {
                assert!(event != "dispute" || in_time, "{line}");
                started[c as usize] = today;
            }
            "day" => {
                today += 1;
                for (id, claim) in ledger.claims() {
                    let (before, time) = (claims[&id].phase, today - started[id[1..].parse::<usize>().unwrap()]);
                    let is_over = match before {
                        Phase::Open => time >= WINDOW,
                        Phase::Disputed => time >= if claims[&id].is_doubted { WINDOW } else { JUDGE_WINDOW },
                        _ => false,
                    };
                    let wanted = match before {
                        Phase::Open => Phase::Paid,
                        _ if claims[&id].is_doubted => Phase::Refuted,
                        _ if claim.disputed_by != claim.payer => Phase::Open,
                        _ => Phase::Lapsed,
                    };
                    assert_eq!(claim.phase, if is_over { wanted } else { before }, "{id}");
                    if is_over && claim.phase == Phase::Open {
                        started[id[1..].parse::<usize>().unwrap()] = today;
                    }
                    paid += u64::from(is_over && before == Phase::Open);
                    lapsed += u64::from(claim.phase != before && claim.phase == Phase::Lapsed);
                }
            }
            "prove" => {
                let claim = &claims[&format!("c{c}")];
                assert!(line.ends_with(&format!(" {}", hex(format!("{c}").as_bytes()))), "{line}");
                assert!(claim.phase == Phase::Offered && !claim.proof.is_empty(), "{line}");
                proved += 1;
            }
            "refute" => {
                let (who, id) = (line.rsplit(' ').next().unwrap(), format!("c{c}"));
                let (before, now) = (&claims[&id], &ledger.claims()[&id]);
                let has_part =
                    |judge: &str| [&before.by, &before.payer, &before.disputed_by].iter().any(|p| **p == judge);
                let is_alone = ["u3", "u4"].iter().all(|judge| *judge == who || has_part(judge));
                let agrees = before.is_doubted && before.judged_by != who;
                assert!(now.phase == Phase::Disputed || agrees || is_alone, "{line}");
                started[c as usize] = today;
                refuted += u64::from(now.phase == Phase::Refuted);
            }
            "season" => {
                assert!(ledger.places().all(|(place, p)| place == Place::Expired || p.free == 0));
                ended += 1;
            }
            _ => {}
        }
        let sum = |part: fn(&Purse) -> u64| ledger.places().map(|(_, purse)| part(&purse)).sum::<u64>();
        assert_eq!(sum(|p| p.free), ledger.issued.free, "{line}");
        assert_eq!(sum(|p| p.earned), ledger.issued.earned, "{line}");
        assert_eq!(ledger.purse(&Place::Withdrawn).free, 0);
        if round.is_multiple_of(20) {
            let who = format!("u{a}");
            let mut expected = (0u64, 0u64, None);
            for claim in ledger.claims().values().filter(|c| c.payer == who && c.phase == Phase::Paid && c.amount > 0) {
                expected.0 += 1;
                expected.1 += claim.amount;
                expected.2 = expected.2.max(Some(claim.since));
            }
            assert_eq!(
                ledger.usage(&who),
                json!({"payer":who,"day":today,"paid_jobs":expected.0,"gross_rewards":expected.1,"last_paid_day":expected.2}),
                "{line}"
            );
            if dice.roll(4) == 0 {
                ledger.settle();
                lists_are_right(&ledger, &line);
            }
        }
        for (id, claim) in &ledger.claims() {
            let places = [Place::Reward, Place::Bond, Place::Stake].map(|place| place(id.as_str().into()));
            let held: u64 = places.iter().map(|place| ledger.purse(place).sum()).sum();
            assert!(held == 0 || [Phase::Offered, Phase::Open, Phase::Disputed].contains(&claim.phase), "{line}");
        }
    }
    assert_eq!(ask(&ledger, "audit", "")["adds_up"], true);
    [proved, paid, refuted, lapsed, ended]
}

#[test]
#[ignore]
fn replay_ledger_round() {
    lines::dice::replay("DEALS_ROUND", LEDGER_ROUNDS, ledger_round);
}

#[test]
fn no_order_of_events_makes_tokens_or_pays_early() {
    let [proved, paid, refuted, lapsed, ended] = rounds(LEDGER_ROUNDS, ledger_round);
    assert!(
        proved > 500 && paid > 500 && refuted > 300 && lapsed > 50 && ended > 500,
        "{paid} {refuted} {lapsed} {ended}"
    );
}
