use lines::dice::{Dice, rounds};
use lines::{Document, Store, Text, Value, json};

use crate::ask::TOOL;
use crate::ledger::{Ledger, Phase, Place, Purse, fee};
use crate::rules::{BOND_MULTIPLE, JUDGE_WINDOW, PROOF_BYTES, WINDOW};

fn all(places: impl Iterator<Item = (Place, Purse)>) -> Vec<(Place, Purse)> {
    places.collect()
}

pub(crate) fn ledger() -> Ledger {
    Ledger::new(Text::Memory(String::new()))
}

pub(crate) fn add(ledger: &mut Ledger, line: &str) -> Result<(), String> {
    ledger.add(0, line)?;
    ledger.settle();
    Ok(())
}

pub(crate) fn run(text: &str) -> Ledger {
    let mut ledger = ledger();
    _ = ["judge carl", "deposit dan 1000"].map(|line| add(&mut ledger, line).unwrap());
    text.lines().for_each(|line| add(&mut ledger, line.trim()).unwrap_or_else(|e| panic!("{line}: {e}")));
    ledger
}

fn refused(ledger: &Ledger, line: &str) {
    assert!(ledger.check(line).is_err(), "{line}");
}

pub(crate) fn has(ledger: &Ledger, who: &str) -> (u64, u64) {
    let purse = ledger.purse(&Place::Person(who.into()));
    (purse.free, purse.earned)
}

pub(crate) fn ask(ledger: &Ledger, name: &str, argument: &str) -> Value {
    (TOOL.questions.iter().find(|question| question.name == name).unwrap().answer)(ledger, argument).unwrap()
}

pub(crate) fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

pub(crate) fn sha(content: &[u8]) -> String {
    use sha2::Digest;
    hex(&sha2::Sha256::digest(content))
}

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

#[test]
fn free_tokens_cant_be_cashed_out() {
    let mut ledger = run("grant ann 1000\npay ann bob 1000\npay bob ann 900\npay ann bob 855");
    refused(&ledger, "withdraw ann 1");
    refused(&ledger, "withdraw bob 1");
    let days = "day\n".repeat(WINDOW as usize);
    for end in [days, "dispute c dan\nrefute c carl".into()] {
        ledger = run(&format!("grant ann 1000\ngrant bob 1000\noffer c bob 100\nclaim c ann\n{end}"));
        refused(&ledger, "withdraw ann 1");
        refused(&ledger, "withdraw bob 1");
    }
}

#[test]
fn free_tokens_cant_be_saved_from_the_end_of_the_season() {
    let ledger =
        run("grant ann 1000\ngrant bob 100\noffer c bob 100\nclaim c ann\nseason\ndispute c dan\nrefute c carl");
    assert_eq!((has(&ledger, "ann"), has(&ledger, "bob")), ((0, 0), (0, 0)));
}

#[test]
fn no_way_around_the_fee() {
    let parts = run(&format!("deposit ann 1900\n{}", "pay ann bob 19\n".repeat(100)));
    assert!(has(&parts, "bob").1 <= 1900 - fee(1900));
    refused(&parts, "pay ann bob 1");
    let days = "day\n".repeat(WINDOW as usize);
    let paid = run(&format!("deposit ann 400\ndeposit bob 100\noffer c bob 100\nclaim c ann\n{days}"));
    assert_eq!((has(&paid, "ann"), has(&paid, "bob")), ((0, 495), (0, 0)));
    let refuted = run("deposit ann 400\ndeposit bob 100\noffer c bob 100\nclaim c ann\ndispute c dan\nrefute c carl");
    assert_eq!((has(&refuted, "ann"), has(&refuted, "bob")), ((0, 0), (0, 195)));
}

#[test]
fn a_claim_takes_its_course() {
    let ledger = run("deposit ann 500\ndeposit bob 500\noffer c bob 100\nclaim c ann");
    assert_eq!((has(&ledger, "ann").1, has(&ledger, "bob").1), (500 - 100 * BOND_MULTIPLE, 400));
    for line in [
        "clear c carl",
        "refute c carl",
        "dispute c ann",
        "claim c dan",
        "cancel c bob",
        "offer c bob 5",
        "offer d bob 1",
        "offer d bob 401",
    ] {
        refused(&ledger, line);
    }
    let ledger = run("deposit ann 500\ndeposit bob 500\noffer c bob 100\nclaim c ann\ndispute c dan");
    for judge in ["ann", "bob", "dan"] {
        refused(&ledger, &format!("clear c {judge}"));
        refused(&ledger, &format!("refute c {judge}"));
    }
    let late = "day\n".repeat(WINDOW as usize - 1);
    let ledger = run(&format!(
        "deposit ann 500\ndeposit bob 500\noffer c bob 100\nclaim c ann\n{late}dispute c dan\nclear c carl"
    ));
    assert_eq!(ledger.claims()["c"].phase, Phase::Open, "its window started again");
}

#[test]
fn nobody_is_made_to_pay() {
    let mut ledger = run("deposit ann 500\ndeposit bob 500\noffer c bob 100");
    for line in ["claim c bob", "claim d ann", "cancel c ann", "dispute c dan", "refute c dan"] {
        refused(&ledger, line);
    }
    add(&mut ledger, "cancel c bob").unwrap();
    assert_eq!((has(&ledger, "ann"), has(&ledger, "bob")), ((0, 500), (0, 500)));
    refused(&ledger, "claim c ann");
}

#[test]
fn it_takes_two_judges_to_take_a_bond() {
    let one = "deposit ann 400\ndeposit eve 200\noffer c eve 100 ann\nclaim c ann\ndispute c eve\n";
    let two = format!("{one}judge jo\n");
    let end = |text: String| ["ann", "eve", "carl", "jo"].map(|who| has(&run(&text), who).1);
    let week = "day\n".repeat(WINDOW as usize);
    assert_eq!(end(format!("{one}refute c carl")), [0, 295, 5, 0], "there is nobody else to ask");
    assert_eq!(end(format!("{two}refute c carl")), [0, 0, 0, 0]);
    assert_eq!(end(format!("{two}refute c carl\nrefute c jo")), [0, 295, 5, 5]);
    assert_eq!(end(format!("{two}refute c carl\n{week}")), [0, 295, 5, 0], "nobody has anything against it");
    assert_eq!(end(format!("{two}refute c carl\nclear c jo\n{week}")), [590, 0, 0, 5]);
    let doubted = run(&format!("{two}refute c carl"));
    refused(&doubted, "refute c carl");
    refused(&doubted, "clear c carl");
    for (said, phase) in [("", "disputed"), ("refute c carl", "doubted"), ("refute c carl\nrefute c jo", "refuted")] {
        assert_eq!(ask(&run(&format!("{two}{said}")), "claim", "c")["phase"], phase);
    }
    assert!(
        crate::todo(&doubted, "jo")
            .all(|(_, why)| why.contains("before day 7") && why.ends_with("; carl found it wrong"))
    );
    assert!(crate::todo(&doubted, "carl").next().is_none());
    let cleared = run(&format!("deposit eve 100\n{two}clear c jo\ndispute c eve"));
    refused(&cleared, "clear c jo");
    assert!(cleared.check("clear c carl").is_ok());
}

#[test]
fn who_leaves_disputes_undecided_can_be_refused() {
    let start = "deposit ann 900\ndeposit eve 500\ndeposit bob 900\noffer c eve 100 ann\nclaim c ann\n";
    let offer = "offer d eve 100 ann\noffer e bob 100 ann\n";
    let lapsed = format!("{start}dispute c eve\n{}", "day\n".repeat(JUDGE_WINDOW as usize));
    for (before, is_undecided, ended) in [
        (&*format!("{start}judge jo\ndispute c eve\nrefute c jo\nrefute c carl\n"), false, (1, 0)),
        (&format!("{start}dispute c eve\nrefute c carl\n"), false, (1, 0)),
        (start, false, (0, 0)),
        (&format!("{start}dispute c eve\n"), true, (0, 0)),
        (&lapsed, true, (1, 1)),
    ] {
        let mut ledger = run(&format!("{before}{offer}"));
        assert_eq!((ledger.ended, ledger.lapsed), ended);
        assert_eq!((ledger.undecided("eve") == 1, ledger.undecided("bob")), (is_undecided, 0));
        let hint = crate::todo(&ledger, "ann").find(|(event, _)| event == "claim d ann").unwrap().1;
        assert_eq!(hint.contains("1 disputes of eve undecided: `add cancel d ann` refuses"), is_undecided, "{hint}");
        refused(&ledger, "cancel e ann");
        assert_eq!(add(&mut ledger, "cancel d ann").is_ok(), is_undecided);
        let late = run(&format!("{before}{offer}day\ncancel d eve"));
        assert_eq!(late.claims()["d"].phase, if is_undecided { Phase::Cancelled } else { Phase::Ignored });
    }
}

#[test]
fn what_a_stranger_disputes_harms_nobody_without_a_judge() {
    let start = "deposit ann 900\ndeposit eve 500\ndeposit dan 500\noffer c eve 100 ann\nclaim c ann\n";
    let days = |n: u64| "day\n".repeat(n as usize);
    let text = format!("{start}day\ndispute c dan\n");
    assert_eq!(run(&text).undecided("eve"), 0);
    let open = run(&format!("{text}{}", days(JUDGE_WINDOW)));
    let claim = &open.claims()["c"];
    assert!(claim.phase == Phase::Open && claim.stake.sum() == 0 && Ledger::due(claim) == open.day + WINDOW);
    assert_eq!((has(&open, "dan"), open.ended, open.lapsed, open.undecided("eve")), ((0, 1500), 1, 1, 0));
    refused(&open, "dispute c dan");
    refused(&open, "dispute c bob");
    let paid = run(&format!("{text}{}", days(JUDGE_WINDOW + WINDOW)));
    assert_eq!((paid.claims()["c"].phase, has(&paid, "ann")), (Phase::Paid, (0, 995)));
    let told = crate::todo(&open, "eve").next().unwrap();
    assert!(told.0 == "dispute c eve" && told.1.ends_with("; no judge answered dan, and now only eve can dispute it"));
    let mut own = open;
    add(&mut own, "dispute c eve").unwrap();
    assert_eq!(own.undecided("eve"), 1);
    let cleared = format!("{start}dispute c dan\nclear c carl\ndispute c dan\n{}", days(JUDGE_WINDOW));
    refused(&run(&cleared), "dispute c dan");
}

#[test]
fn who_pays_can_accept_whatever_others_say() {
    let start = "deposit ann 900\ndeposit eve 500\ndeposit dan 500\noffer c eve 100 ann\nclaim c ann\n";
    let disputed = run(&format!("{start}dispute c dan"));
    let told = |ledger: &Ledger, who: &str| crate::todo(ledger, who).map(|(event, _)| event).collect::<Vec<_>>();
    assert_eq!(told(&disputed, "eve"), ["accept c eve"]);
    for before in [start, &format!("{start}dispute c dan\n")] {
        let paid = run(&format!("{before}accept c eve"));
        assert_eq!(["ann", "eve", "dan"].map(|who| has(&paid, who).1), [995, 400, 1500]);
        assert_eq!((paid.claims()["c"].phase, paid.ended, paid.day), (Phase::Paid, 0, 0));
        _ = ["accept c eve", "dispute c eve", "refute c carl"].map(|line| refused(&paid, line));
        _ = ["accept c ann", "accept c dan", "accept d eve"].map(|line| refused(&run(before), line));
    }
    refused(&run(&format!("{start}judge jo\ndispute c dan\nrefute c jo")), "accept c eve");
    refused(&run(&format!("{start}dispute c eve")), "accept c eve");
    refused(&run("deposit eve 500\noffer c eve 100 ann"), "accept c eve");
}

#[test]
fn who_lacks_the_bond_sends_an_offer_back() {
    let start = "deposit ann 500\ndeposit bob 500\noffer c bob 100 ann\noffer d bob 100 ann\n";
    refused(&run(start), "cancel c ann");
    let ledger = run(&format!("{start}claim c ann\nday\nday"));
    let todo: Vec<String> = crate::todo(&ledger, "ann").map(|(event, _)| event).collect();
    assert_eq!(todo, ["cancel d ann"]);
    refused(&ledger, "cancel d dan");
    for who in ["ann", "bob"] {
        let ledger = run(&format!("{start}claim c ann\nday\nday\ncancel d {who}"));
        assert_eq!((ledger.claims()["d"].phase, has(&ledger, "bob")), (Phase::Cancelled, (0, 400)));
    }
    let proof = format!("deposit bob 9\noffer c bob 2 ann sha256-{}", "0".repeat(64));
    refused(&run(&proof), "cancel c ann");
}

#[test]
fn a_dispute_costs_the_one_who_is_wrong() {
    let disputed = "deposit ann 500\ndeposit bob 500\noffer c bob 100\nclaim c ann\ndispute c dan";
    let ledger = run(disputed);
    assert_eq!(has(&ledger, "dan"), (0, 900));
    for judge in ["eve", "ann"] {
        refused(&ledger, &format!("clear c {judge}"));
    }
    assert_eq!(has(&run(&format!("{disputed}\nrefute c carl")), "dan"), (0, 1000));
    let cleared = run(&format!("{disputed}\nclear c carl"));
    assert_eq!((has(&cleared, "dan"), has(&cleared, "ann")), ((0, 900), (0, 100 + 95)));
    let again = run(&format!("{disputed}{}", "\nclear c carl\ndispute c dan".repeat(9)));
    assert_eq!(has(&again, "dan"), (0, 0));
    refused(&run(&format!("{disputed}{}\nclear c carl", "\nclear c carl\ndispute c dan".repeat(9))), "dispute c dan");
}

#[test]
fn nothing_is_held_for_ever() {
    let disputed = "deposit ann 500\ndeposit bob 500\noffer c bob 100\nclaim c ann\ndispute c bob";
    let late = "\nday".repeat(JUDGE_WINDOW as usize);
    let last = run(&format!("{disputed}{}", &late[4..]));
    assert!(last.check("refute c carl").is_ok() && has(&last, "bob").1 == 300);
    let ledger = run(&format!("{disputed}{late}"));
    assert_eq!(["ann", "bob", "dan"].map(|who| has(&ledger, who).1), [500, 500, 1000]);
    _ = ["claim c ann", "refute c carl"].map(|line| refused(&ledger, line));
}

#[test]
fn an_offer_can_be_for_one_only() {
    let mut ledger = run("deposit ann 500\ndeposit eve 500\ndeposit bob 500\noffer c bob 100 ann");
    _ = ["claim c eve", "offer d bob 5 bob", "offer d bob 5 ann eve"].map(|line| refused(&ledger, line));
    add(&mut ledger, "claim c ann").unwrap();
}

fn ended(ledger: &Ledger, maker: &str, product: &str) -> Vec<(String, String, u64)> {
    ledger.ordered(maker, product).map(|(id, claim)| (id, format!("{:?}", claim.phase), claim.amount)).collect()
}

#[test]
fn a_product_is_known_by_what_came_of_its_orders() {
    let deal = |id: &str| format!("offer {id} bob 100 ann\nclaim {id} ann\n");
    let week = "day\n".repeat(WINDOW as usize);
    let text = format!("deposit ann 900\ndeposit bob 900\njudge carl\n{}", deal("n.p"));
    let one = |id: &str, phase: &str| (id.to_string(), phase.to_string(), 100);
    assert!(ended(&run(&text), "ann", "p").is_empty(), "the week isn't over");
    let ledger =
        run(&format!("{text}{week}{}dispute m.1.p bob\nrefute m.1.p carl\n{}{week}", deal("m.1.p"), deal("n.q")));
    assert_eq!(ended(&ledger, "ann", "p"), [one("m.1.p", "Refuted"), one("n.p", "Paid")]);
    assert_eq!(ended(&ledger, "ann", "q"), [one("n.q", "Paid")]);
    assert!(
        ended(&ledger, "ann", "n").is_empty()
            && ended(&ledger, "ann", "1.p").is_empty()
            && ended(&ledger, "bob", "p").is_empty()
    );
    assert_eq!(["p", "q", "ann"].map(|name| ledger.failed("ann", name)), [1, 0, 0]);
}

#[test]
fn everyone_signs_what_is_theirs() {
    let file = std::env::temp_dir().join(format!("deals-{}", std::process::id()));
    let (path, ours) = (file.to_str().unwrap(), file.with_extension("keys"));
    let theirs = file.with_extension("eve");
    let mut store = Store::<Ledger>::with_keys(path, ours.clone());
    assert!(store.key("bank").unwrap().1);
    for who in ["ann", "bob"] {
        let (statement, _) = store.key(who).unwrap();
        store.add(&statement).unwrap();
    }
    let mut eve = Store::<Ledger>::with_keys(path, theirs.clone());
    let (statement, _) = eve.key("eve").unwrap();
    store.add(&statement).unwrap();
    _ = ["grant ann 100", "judge bob", "pay ann eve 50"].map(|line| store.add(line).unwrap());
    for line in ["grant eve 100", "judge eve", "pay ann eve 5", "season", "day", "offer x ann 5", "withdraw ann 1"] {
        assert!(eve.add(line).unwrap_err().contains("has to sign this") || line.starts_with("withdraw"), "{line}");
    }
    eve.add("pay eve bob 20").unwrap();
    let text = std::fs::read_to_string(&file).unwrap();
    let paid = text.lines().find(|line| line.starts_with("pay ann")).unwrap();
    std::fs::write(&file, format!("{text}{paid}\n")).unwrap();
    assert!(store.read().is_err());
    std::fs::remove_file(&file).unwrap();
    _ = [ours, theirs].map(|folder| std::fs::remove_dir_all(folder).unwrap());
}

#[test]
fn wrong_lines_are_refused() {
    let ledger = run("# a comment\n\ndeposit ann 100 # another");
    for line in [
        "steal ann 5",
        "grant ann",
        "grant ann 0",
        "grant ann -1",
        "grant ann 1.5",
        "grant ann 99999999999999999999999",
        "grant a/b 5",
        "pay ann ann 5",
        "pay ann bob 101",
        "pay bob ann 5",
        "withdraw ann 101",
        "day 5",
    ] {
        refused(&ledger, line);
    }
}

#[test]
fn what_ended_unpaid_is_no_praise() {
    let bought = |season: &str| {
        let days = "day\n".repeat(WINDOW as usize);
        let events = format!("grant bob 100\ndeposit ann 500\noffer c.p bob 100\nclaim c.p ann\n{season}{days}");
        ended(&run(&events), "ann", "p").iter().map(|(.., amount)| amount).sum::<u64>()
    };
    assert_eq!((bought(""), bought("season\n")), (100, 0));
}

#[test]
fn who_lets_an_offer_wait_is_remembered() {
    let start = "deposit ann 100\ndeposit bob 100\noffer n.p ann 10 bob\noffer n.q ann 10\n";
    let at_once = run(&format!("{start}cancel n.p ann\nday\ncancel n.q ann"));
    assert!(
        ended(&at_once, "bob", "p").is_empty() && ended(&at_once, "", "q").is_empty(),
        "nobody waited for Bob, and anybody could take the other"
    );
    let waited = run(&format!("{start}day"));
    let todo: Vec<String> = crate::todo(&waited, "ann").map(|(event, _)| event).collect();
    assert_eq!(todo, ["cancel n.p ann"]);
    let cancelled = run(&format!("{start}day\ncancel n.p ann"));
    assert_eq!(has(&cancelled, "ann"), (0, 90), "only the other offer holds anything");
    assert_eq!(ended(&cancelled, "bob", "p"), [("n.p".to_string(), "Ignored".to_string(), 10)]);
    assert_eq!(cancelled.failed("bob", "p"), 1);
}

#[test]
fn what_can_be_proved_needs_no_bond_no_judge_and_no_wait() {
    let abc = "sha256-ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
    let offered = run(&format!("deposit ann 100\noffer o ann 20 bob {abc}\noffer p ann 20 {abc}"));
    for wrong in ["prove o bob 616264", "prove o bob 6162", "prove o bob 61626", "prove o bob xx", "prove o bob abc"] {
        refused(&offered, wrong);
    }
    for wrong in ["prove o eve 616263", "prove o ann 616263", "prove p ann 616263", "claim o bob", "claim p bob"] {
        refused(&offered, wrong);
    }
    refused(&offered, &format!("prove o bob {}", "61".repeat(PROOF_BYTES as usize + 1)));
    for wrong in [abc.to_uppercase(), abc[..70].into(), format!("{abc}0"), abc.replace("256", "512")] {
        refused(&offered, &format!("offer q ann 20 bob {wrong}"));
    }
    let start = format!("deposit ann 100\noffer o ann 20 bob {abc}\n");
    let paid = run(&format!("{start}prove o bob 616263"));
    assert_eq!((has(&paid, "ann"), has(&paid, "bob")), ((0, 80), (0, 19)), "at once, and Bob had nothing before");
    for wrong in ["prove o bob 616263", "cancel o ann", "dispute o ann"] {
        refused(&paid, wrong);
    }
    let judged = run("deposit ann 100\noffer o ann 20 bob");
    refused(&judged, "prove o bob 616263");
    let ended = run(&format!("grant ann 100\noffer o ann 20 bob {abc}\nseason"));
    refused(&ended, "prove o bob 616263");
}

fn program(body: &str) -> (String, String) {
    let module = wat::parse_str(format!("(module {body})")).unwrap();
    (format!("check {}", hex(&module)), format!("check-{}", sha(&module)))
}

const FACTORS: &str = r#"(memory (export "memory") 1)
    (func (export "check") (param $at i32) (param $length i32) (result i32)
        (if (i32.ne (local.get $length) (i32.const 16)) (then (return (i32.const 0))))
        (i32.and
            (i32.and
                (i64.gt_u (i64.load (local.get $at)) (i64.const 1))
                (i64.gt_u (i64.load offset=8 (local.get $at)) (i64.const 1)))
            (i32.and
                (i64.lt_u (i64.load (local.get $at)) (i64.const 1000036000099))
                (i64.eq (i64.mul (i64.load (local.get $at)) (i64.load offset=8 (local.get $at)))
                    (i64.const 1000036000099)))))"#;

#[test]
fn ranked_proof_views_keep_eligibility_ties_and_text_kinds() {
    let (check, module) = program(FACTORS);
    let words = "starts 안녕".as_bytes();
    let text = format!("check-{}", sha(words));
    let digest = format!("sha256-{}", sha(b"x"));
    let mut state = run(&format!("{check}\ncheck {}\ndeposit p 100000\ndeposit m 10000", hex(words)));
    for proof in [&module, &text, &digest, &format!("check-{}", sha(b"missing"))] {
        assert_eq!(state.has_text_rules(proof), state.rules(proof).is_some());
    }
    assert!(state.has_text_rules(&text));
    let compare = |state: &Ledger| {
        for who in ["p", "m", "other"] {
            let expected: Vec<_> = state
                .offers(who, true, u64::MAX)
                .map(|(id, c)| (id.to_string(), c.amount, c.proof.to_string()))
                .collect();
            let actual: Vec<_> =
                state.ranked_proof_offers(who).map(|(id, c)| (id.into_owned(), c.amount, c.proof.to_owned())).collect();
            assert_eq!(actual, expected);
        }
    };
    for i in 0..132 {
        let (payer, maker) = [("p", ""), ("p", " m"), ("p", " other"), ("m", "")][i % 4];
        let price = [79, 80, 81][i % 3];
        let proof = [&module, &text, &digest][i % 3];
        add(&mut state, &format!("offer job{i:03} {payer} {price}{maker} {proof}")).unwrap();
    }
    compare(&state);
    add(&mut state, "cancel job000 p").unwrap();
    add(&mut state, &format!("prove job001 m {}", hex("안녕하세요".as_bytes()))).unwrap();
    compare(&state);
}

#[test]
fn a_program_can_judge_what_nobody_knew_before() {
    let (check, name) = program(FACTORS);
    let start = format!("{check}\ndeposit ann 100\noffer o ann 20 bob {name}");
    let offered = run(&start);
    let answer = |a: u64, b: u64| hex(&[a.to_le_bytes(), b.to_le_bytes()].concat());
    for (a, b) in [(1, 1000036000099), (1000036000099, 1), (3, 7), (0, 0)] {
        refused(&offered, &format!("prove o bob {}", answer(a, b)));
    }
    refused(&offered, "prove o bob 00");
    refused(&offered, &format!("prove o eve {}", answer(1000003, 1000033)));
    let paid = run(&format!("{start}\nprove o bob {}", answer(1000003, 1000033)));
    assert_eq!((has(&paid, "ann"), has(&paid, "bob")), ((0, 80), (0, 19)));
    refused(&run("deposit ann 100"), &format!("offer o ann 20 bob {name}"));
    refused(&offered, &format!("offer q ann 20 {}", name.replace("check-", "check-0")));
}

#[test]
fn a_program_can_do_nothing_but_judge() {
    let memory = r#"(memory (export "memory") 1)"#;
    let check = |body: &str| format!(r#"(func (export "check") (param i32 i32) (result i32) {body})"#);
    let yes = check("(i32.const 1)");
    for body in [
        yes.clone(),
        memory.into(),
        format!(r#"(import "env" "clock" (func)) {memory} {yes}"#),
        format!(r#"{memory} (func (export "check") (param i64) (result i32) (i32.const 1))"#),
        format!(r#"(memory (export "memory") 5000) {yes}"#),
        format!(r#"{memory} (func $loop (loop (br 0))) (start $loop) {yes}"#),
        format!(r#"{memory} (func $trap unreachable) (start $trap) {yes}"#),
        format!(r#"{memory} (table 100000 funcref) {yes}"#),
        format!("{memory} {} {yes}", "(memory 64)".repeat(200)),
        format!("{memory} {} {yes}", "(table 1000 funcref)".repeat(200)),
        format!("{memory} {}", check("(drop (f64.add (f64.const 1) (f64.const 2))) (i32.const 1)")),
    ] {
        refused(&ledger(), &program(&body).0);
    }
    for wrong in ["check", "check 00", "check xx", "check 0061736d01000000"] {
        refused(&ledger(), wrong);
    }
    let time = std::time::Instant::now();
    for body in [
        "(loop (br 0)) (i32.const 1)",
        "unreachable",
        "(i32.const 2)",
        "(i32.const -1)",
        "(i32.load (i32.const 99999999))",
        "(drop (memory.grow (i32.const 9999))) (i32.const 0)",
        "(loop (drop (memory.grow (i32.const 1))) (br 0)) (i32.const 1)",
        "(call 0 (i32.const 0) (i32.const 0))",
        "(loop (memory.fill (i32.const 0) (i32.const 1) (i32.const 65536)) (br 0)) (i32.const 1)",
    ] {
        let (check, name) = program(&format!("{memory} {}", check(body)));
        let offered = run(&format!("{check}\ndeposit ann 100\noffer o ann 20 bob {name}"));
        refused(&offered, "prove o bob 61");
        assert_eq!(has(&offered, "bob"), (0, 0));
    }
    assert!(time.elapsed().as_secs() < 5, "{:?}", time.elapsed());
    let once = "(if (i32.load (i32.const 0)) (then (return (i32.const 0)))) (i32.store (i32.const 0) (i32.const 1)) (i32.const 1)";
    let (program, name) = program(&format!("{memory} {}", check(once)));
    run(&format!(
        "{program}\ndeposit ann 100\noffer o ann 20 bob {name}\noffer p ann 20 bob {name}\nprove o bob 61\nprove p bob 61"
    ));
}

pub(crate) const ROOT: &str = r#"(import "content" "run" (func $run (param i64) (result i64)))
    (memory (export "memory") 1)
    (func (export "check") (param $at i32) (param $length i32) (result i32)
        (local $i i32) (local $x i64) (local $root i64)
        (local.set $x (i64.const 0xcbf29ce484222325))
        (loop $next
            (local.set $x (i64.mul (i64.const 0x100000001b3)
                (i64.xor (local.get $x) (i64.load8_u (i32.add (local.get $at) (local.get $i))))))
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br_if $next (i32.lt_u (local.get $i) (local.get $length))))
        (local.set $i (i32.const 50))
        (loop $try
            (local.set $x (i64.add (i64.mul (local.get $x) (i64.const 6364136223846793005)) (i64.const 1442695040888963407)))
            (local.set $root (call $run (i64.shr_u (local.get $x) (i64.const 24))))
            (if (i64.gt_u (local.get $root) (i64.const 1048575)) (then (return (i32.const 0))))
            (if (i64.gt_u (i64.mul (local.get $root) (local.get $root)) (i64.shr_u (local.get $x) (i64.const 24)))
                (then (return (i32.const 0))))
            (local.set $root (i64.add (local.get $root) (i64.const 1)))
            (if (i64.le_u (i64.mul (local.get $root) (local.get $root)) (i64.shr_u (local.get $x) (i64.const 24)))
                (then (return (i32.const 0))))
            (local.set $i (i32.sub (local.get $i) (i32.const 1)))
            (br_if $try (local.get $i)))
        (i32.const 1))"#;

pub(crate) const RIGHT: &str = r#"(func (export "run") (param $x i64) (result i64) (local $bit i64) (local $root i64)
    (local.set $bit (i64.const 524288))
    (loop $next
        (local.set $root (i64.add (local.get $root) (local.get $bit)))
        (if (i64.gt_u (i64.mul (local.get $root) (local.get $root)) (local.get $x))
            (then (local.set $root (i64.sub (local.get $root) (local.get $bit)))))
        (local.set $bit (i64.shr_u (local.get $bit) (i64.const 1)))
        (br_if $next (i64.ne (local.get $bit) (i64.const 0))))
    (local.get $root))"#;

#[test]
fn code_is_paid_for_if_it_works() {
    let (check, name) = program(ROOT);
    let start = format!("{check}\ndeposit ann 100\noffer o ann 20 bob {name}\noffer p ann 20 bob");
    let offered = run(&start);
    let code = |body: &str| hex(&wat::parse_str(format!("(module {body})")).unwrap());
    let right = code(RIGHT);
    let run_ = |body: &str| format!(r#"(func (export "run") (param i64) (result i64) {body})"#);
    let wrongs = [
        run_("(i64.const 1000)"),
        RIGHT
            .replace("(local.get $root))\"", "")
            .replace("    (local.get $root))", "    (i64.add (local.get $root) (i64.const 1)))"),
        RIGHT.replace(
            "(br_if $next (i64.ne (local.get $bit) (i64.const 0)))",
            "(br_if $next (i64.gt_u (local.get $bit) (i64.const 1)))",
        ),
        run_("(loop (br 0)) (i64.const 1)"),
        run_("unreachable"),
        run_("(call 0 (local.get 0))"),
        format!(r#"(import "content" "run" (func (param i64) (result i64))) {}"#, run_("(local.get 0)")),
        format!(r#"(import "check" "memory" (memory 1)) {}"#, run_("(i64.load (i32.const 0))")),
        r#"(func (export "run") (param i32) (result i32) (local.get 0))"#.into(),
        r#"(func (export "walk") (param i64) (result i64) (local.get 0))"#.into(),
        format!(r#"(memory 5000) {}"#, RIGHT),
        format!("{} {}", "(memory 60)".repeat(200), RIGHT),
        format!(r#"(func $loop (loop (br 0))) (start $loop) {}"#, RIGHT),
    ];
    for wrong in &wrongs {
        assert!(!offered.attempt("o", &code(wrong)).unwrap_or(false), "{wrong}");
        refused(&offered, &format!("prove o bob {}", code(wrong)));
    }
    refused(&offered, "prove o bob 61");
    let before = all(offered.places());
    assert_eq!(offered.attempt("o", &right), Ok(true));
    assert!(all(offered.places()) == before && offered.claims()["o"].phase == Phase::Offered, "trying changes nothing");
    for wrong in ["o", "q 61", "p 61", "o xx"] {
        let (id, content) = wrong.split_once(' ').unwrap_or((wrong, ""));
        assert!(offered.attempt(id, content).is_err(), "{wrong}");
    }
    assert_eq!(has(&run(&format!("{start}\nprove o bob {right}")), "bob"), (0, 19));
    assert_eq!(offered.attempt("o", &code(&format!("(memory 1) (table 9 funcref) {RIGHT}"))), Ok(true));
}

#[test]
fn a_claim_can_bring_the_work() {
    let mut ledger = run(&format!(
        "deposit ann 100\ndeposit bob 100\noffer o ann 5 bob\noffer p ann 5 bob\noffer q ann 5 sha256-{}",
        sha(b"x")
    ));
    let (work, long) = (hex("Die Lampe".as_bytes()), hex(&[97; 4097]));
    for wrong in ["o bob xx", "o bob 61 61", "o eve 61", "q bob 61", &format!("o bob {long}")] {
        refused(&ledger, &format!("claim {wrong}"));
    }
    let error = ledger.check(&format!("prove o bob {work}")).unwrap_err();
    assert!(error.contains("people have to judge it"), "{error}");
    for line in ["claim p bob".to_string(), format!("claim o bob {work}")] {
        add(&mut ledger, &line).unwrap();
    }
    let claims = ledger.claims();
    assert!(claims["o"].content.is_some() && claims["o"].phase == Phase::Open && claims["p"].content.is_none());
    let silent: Vec<_> =
        crate::ask::todo(&ledger, "ann").filter(|(_, why)| why.ends_with("bob gave no text")).collect();
    assert!(silent.len() == 1 && silent[0].0 == "dispute p ann", "{silent:?}");
}

#[test]
fn what_is_over_is_known_for_ever() {
    let folder = std::env::temp_dir().join(format!("deals-over-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let file = folder.join("market.deals").display().to_string();
    let store = || lines::Store::<Ledger>::with_keys(&file, folder.join("keys")).with_cache(folder.join("cache"));
    let deals = |n: u32| format!("offer n.{n}.p ann 5 bob\noffer m.{n}.p eve 5 bob\ncancel n.{n}.p ann\n");
    let text: String = (0..1000).map(deals).collect();
    let lost = "judge jo\ndeposit dan 99\ndeposit cy 99\noffer y dan 5 cy\nclaim y cy\ndispute y dan\nrefute y jo\n";
    std::fs::write(
        &file,
        format!(
            "deposit ann 100\ndeposit bob 99\ndeposit eve 9000\noffer x eve 5 bob\nclaim x bob\ndispute x eve\n{lost}{text}"
        ),
    )
    .unwrap();
    let (claims, places) = {
        let mut first = store();
        let ledger = first.read().unwrap();
        (ledger.claims(), ledger.places().collect::<Vec<_>>())
    };
    let mut again = store();
    let ledger = again.read().unwrap();
    assert!(
        claims.len() == 2002
            && ledger.undecided("eve") == 1
            && ledger.lost("cy") == 1
            && ledger.claims() == claims
            && places.len() > 1000
            && ledger.places().eq(places)
            && ledger.list("offers", "").count() == 1000
    );
    assert_eq!(ledger.bought("ann").map(|(id, _)| id).next(), Some("n.999.p".into()));
    assert!(ledger.bought("eve").next().is_none());
    let called = |start: &str| ledger.called(start).count();
    assert_eq!((called("n"), called("m"), called("n.7"), called("n.7.p"), called("")), (1000, 1000, 1, 1, 0));
    refused(ledger, "offer n.5.p ann 5 bob");
    refused(ledger, "claim n.5.p bob");
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn many_offers_hide_nothing() {
    let mut ledger = Ledger::default();
    let mut put = |line: &str| add(&mut ledger, line).unwrap();
    put("deposit mal 1000");
    put("deposit ann 1000");
    (0..120).for_each(|n| put(&format!("offer a{n:03} mal 2")));
    put("offer z ann 100");
    assert!(crate::todo(&ledger, "bob").next().is_none(), "bob can't pay a bond");
    add(&mut ledger, "deposit bob 1000").unwrap();
    assert_eq!(crate::todo(&ledger, "bob").next().unwrap().0, "claim z bob");
    for (first, count) in [("offers", 121), ("balance mal", 120)] {
        let (mut question, mut seen) = (first.to_string(), Vec::new());
        loop {
            let (name, argument) = question.split_once(' ').unwrap_or((&question, ""));
            let answer = ask(&ledger, name, argument);
            let Value::Array(mut claims) = answer.get("held").cloned().unwrap_or(answer) else { panic!() };
            let more = claims.pop_if(|last| last.get("more").is_some());
            seen.extend(claims.iter().map(|claim| claim["claim"].to_string()));
            let Some(more) = more else { break };
            question = more["more"].as_str().unwrap().to_string();
        }
        seen.sort();
        seen.dedup();
        assert_eq!(seen.len(), count, "{first}");
    }
}

pub(crate) fn lists_are_right(ledger: &Ledger, line: &str) {
    let claims = ledger.claims();
    let same = |list: &str, wanted: &dyn Fn(&crate::Claim) -> bool| {
        let mut there: Vec<_> = ledger.list(list, "").map(|(_, id, _)| id).collect();
        there.sort();
        let all = claims.iter().filter(|(_, claim)| !claim.phase.is_over() && wanted(claim));
        assert!(there.iter().eq(all.map(|(id, _)| id)), "{list} after {line}");
    };
    let is = |claim: &crate::Claim, phases: &[Phase]| phases.contains(&claim.phase);
    same("offers", &|claim| is(claim, &[Phase::Offered]));
    same("disputes", &|claim| is(claim, &[Phase::Disputed]));
    same("due", &|claim| is(claim, &[Phase::Open, Phase::Disputed]));
    for who in ["u0", "u1", "u2", "u3", "u4"] {
        same(&format!("of {who}"), &|claim| {
            [&claim.by, &claim.payer, &claim.disputed_by].iter().any(|name| **name == who)
        });
        same(&format!("in {who}"), &|claim| {
            is(claim, &[Phase::Disputed])
                && [&claim.by, &claim.payer, &claim.disputed_by].iter().any(|name| **name == who)
        });
        let own = |(id, claim): (&String, &crate::Claim)| Some(crate::ask::own_todo(ledger, who, id, claim)?.0);
        let told: std::collections::HashSet<String> = crate::todo(ledger, who).map(|(event, _)| event).collect();
        let mut own = claims.iter().filter_map(own).filter(|event| ledger.check(event).is_ok());
        assert!(own.all(|event| told.contains(&event)), "{who} after {line}");
        let undecided = |claim: &&crate::Claim| {
            claim.payer == who && claim.disputed_by == who && is(claim, &[Phase::Disputed, Phase::Lapsed])
        };
        assert_eq!(ledger.undecided(who), claims.values().filter(undecided).count() as u64, "{who} after {line}");
        let lost = |claim: &&crate::Claim| claim.by == who && claim.phase == Phase::Refuted;
        assert_eq!(ledger.lost(who), claims.values().filter(lost).count() as u64, "{who} after {line}");
    }
    assert!(
        claims.values().all(|claim| claim.phase.is_over()
            || ledger.day < Ledger::due(claim)
            || is(claim, &[Phase::Offered, Phase::Funding])),
        "{line}"
    );
}

#[test]
fn offers_are_seen_by_who_can_take_them() {
    let hash = format!("sha256-{}", "0".repeat(64));
    let text =
        format!("deposit ann 1000\noffer a ann 9 bob\noffer b ann 7 {hash}\noffer c ann 8 bob {hash}\noffer d ann 6");
    let ledger = run(&text);
    let seen = |who: &str, proof| ledger.offers(who, proof, u64::MAX).map(|(id, _)| id).collect::<String>();
    assert_eq!(
        ["bob", "eve", "ann"].map(|who| (seen(who, false), seen(who, true))),
        [("ad".into(), "cb".into()), ("d".into(), "b".into()), (String::new(), String::new()),]
    );
}

#[test]
fn nothing_that_can_be_done_is_left_out() {
    let (mut dice, mut seen) = (lines::dice::Dice(5), std::collections::BTreeSet::new());
    for _ in 0..1500 {
        let mut ledger = ledger();
        _ = ["judge u3", "judge u4"].map(|line| add(&mut ledger, line).unwrap());
        for _ in 0..80 {
            let (a, b, c, n) = (dice.roll(5), dice.roll(5), dice.roll(6), 2 + dice.roll(20));
            let line = match dice.roll(12) {
                0 => format!("deposit u{a} 100"),
                1 | 2 => format!("offer c{c} u{b} {n}"),
                3 => format!("offer c{c} u{b} {n} u{a}"),
                4 | 5 => format!("claim c{c} u{a}"),
                6 => format!("dispute c{c} u{a}"),
                7 => format!("{} c{c} u{a}", ["clear", "refute", "cancel"][dice.roll(3) as usize]),
                _ => "day".into(),
            };
            _ = add(&mut ledger, &line);
        }
        for who in ["u0", "u1", "u2", "u3", "u4"] {
            let said: Vec<String> = crate::todo(&ledger, who).map(|(event, _)| event).collect();
            for (id, claim) in ledger.claims() {
                let (is_payer, waited) = (claim.payer == who, ledger.day - claim.since);
                let is_late = waited >= if claim.by.is_empty() { WINDOW } else { 1 };
                for (event, is_wanted) in [
                    (format!("claim {id} {who}"), true),
                    (format!("clear {id} {who}"), true),
                    (format!("refute {id} {who}"), true),
                    (format!("dispute {id} {who}"), is_payer),
                    (
                        format!("cancel {id} {who}"),
                        is_payer && is_late || claim.by == who && ledger.check(&format!("claim {id} {who}")).is_err(),
                    ),
                ] {
                    let can = ledger.check(&event).is_ok();
                    assert_eq!(said.contains(&event), can && is_wanted, "{event} for {who}: {claim:?}");
                    if can && is_wanted {
                        seen.insert(event.split(' ').next().unwrap().to_string());
                    }
                }
            }
        }
    }
    assert_eq!(seen.len(), 5, "{seen:?}");
}

#[test]
fn rules_in_words_judge_text() {
    let add = |rules: &str| format!("check {}", hex(rules.as_bytes()));
    let text = "# Report\nRevenue: 5 million\nCosts: 3\n";
    for (rules, is_right) in [
        ("has Revenue", true),
        ("has revenue", false),
        ("lacks Profit; starts # Report; ends 3", true),
        ("lacks Costs", false),
        ("starts Report", false),
        ("ends million", false),
        ("bytes = 37", true),
        ("bytes <= 36", false),
        ("bytes<=37; words >=7;lines= 3", true),
        ("has=Costs", false),
        ("words >= 7; words <= 7", true),
        ("lines = 3", true),
        ("lines >= 4", false),
        ("each words <= 3", true),
        ("each words >= 3", false),
        ("each lacks ;has Costs", false),
        ("each bytes >= 8; has Costs", true),
        ("has Costs; has Profit; has Revenue", false),
    ] {
        let ledger = run("");
        match ledger.check(&add(rules)) {
            Ok(()) => {
                let name = format!("check-{}", sha(rules.as_bytes()));
                let ledger = run(&format!("{}\ndeposit ann 100\noffer o ann 20 {name}", add(rules)));
                assert_eq!(ledger.attempt("o", &hex(text.as_bytes())), Ok(is_right), "{rules}");
                assert_eq!(ledger.check(&format!("prove o bob {}", hex(text.as_bytes()))).is_ok(), is_right);
                assert_eq!(ask(&ledger, "rules", &name), rules);
                if is_right {
                    let mut paid = ledger;
                    assert!(paid.content("o").is_err());
                    paid.add(0, &format!("prove o bob {}", hex(text.as_bytes()))).unwrap();
                    assert_eq!(paid.claims()["o"].content, Some(0));
                    continue;
                }
                assert!(ledger.attempt("o", "ff").is_ok_and(|right| !right), "no text");
            }
            Err(error) => assert!(error.contains("isn't a rule") && !is_right, "{rules}: {error}"),
        }
    }
    let content = "비\r\nRain";
    for kind in ["bytes", "words", "lines", "each bytes", "each words", "each lines"] {
        for n in ["4096", "4294967295", "4294967296", "0004294967296", "18446744073709551615"] {
            for op in ["<=", ">=", "="] {
                let rule = format!("{kind} {op} {n}");
                assert_eq!(crate::rule::check(&rule), Ok(()), "{rule}");
                assert_eq!(crate::rule::accept(&rule, content), Ok(op == "<="), "{rule}");
            }
        }
        for invalid in ["<= 18446744073709551616", ">= -1", "== 9"] {
            let rule = format!("{kind} {invalid}");
            assert!(crate::rule::check(&rule).is_err(), "{rule}");
            assert!(crate::rule::accept(&rule, content).is_err(), "{rule}");
        }
    }
    let rule = "bytes <= 4294967296";
    let mut replay = ledger();
    for event in [
        add(rule),
        "deposit ann 100".into(),
        format!("offer o ann 10 check-{}", sha(rule.as_bytes())),
        format!("prove o bob {}", hex(content.as_bytes())),
    ] {
        replay.add(0, &event).unwrap();
        replay.settle();
    }
    assert_eq!(has(&replay, "ann"), (0, 90));
    assert_eq!(has(&replay, "bob"), (0, 9));
    let audit = ask(&replay, "audit", "");
    assert_eq!(audit["issued"], 100);
    assert_eq!(audit["places"]["fees"], 1);
    assert_eq!(audit["adds_up"], true);
    for wrong in [
        "",
        ";",
        "has",
        "has ",
        "has a;",
        "good work",
        "words > 3",
        "words >= many",
        "words >=",
        "each",
        "each good",
        "each each has a",
        "has a\nadd pay bob mal 100",
        "has a\radd pay bob mal 100",
        "has a\u{2028}add",
        "has \u{1b}[2J",
    ] {
        refused(&ledger(), &add(wrong));
    }
}

#[test]
fn answers_leave_out_what_is_not_there() {
    let ledger = run("deposit ann 50\noffer a ann 20\nday");
    let balance = ask(&ledger, "balance", "ann");
    assert_eq!((&balance["has"], &balance["can_withdraw"], &balance["today"]), (&json!(30), &json!(null), &json!(1)));
    let held = &balance["held"][0];
    assert_eq!((&held["reward"], &held["bond"], &held["today"]), (&json!(20), &json!(null), &json!(null)));
    assert_eq!(ask(&ledger, "claim", "a")["today"], 1);
    let ledger = run("deposit ann 50\ngrant ann 5\noffer a ann 8\ngrant ann 2");
    let balance = ask(&ledger, "balance", "ann");
    assert_eq!((&balance["has"], &balance["can_withdraw"]), (&json!(49), &json!(47)));
    assert_eq!(ask(&ledger, "claim", "a")["reward"], json!({"free": 5, "earned": 3}));
}

#[test]
fn nothing_to_see_is_never_paid() {
    for nothing in ["", " ", "\n\t", "\0", "\u{200b}", "\u{feff} \u{ad}", "\u{3164}\u{2800}"] {
        assert_eq!(crate::rule::accept("words <= 20; lacks x", nothing), Ok(false), "{nothing:?}");
    }
    for something in ["#", "비", "\u{1f327}\u{fe0f}", "\u{200b}a"] {
        assert_eq!(crate::rule::accept("words <= 20", something), Ok(true), "{something:?}");
    }
}

#[test]
fn rules_are_fast() {
    let most = PROOF_BYTES as usize;
    let time = std::time::Instant::now();
    for rules in
        ["has aaab;".repeat(most / 9), "each has a;".repeat(most / 11), format!("has {}b;", "a".repeat(most / 2))]
    {
        let rules = rules.trim_end_matches(';');
        for content in ["a".repeat(most), "a\n".repeat(most / 2)] {
            crate::check::accepts(rules.as_bytes(), content.as_bytes()).unwrap();
        }
    }
    assert!(time.elapsed().as_secs() < 5, "{:?}", time.elapsed());
}

#[test]
fn an_offer_ends_with_the_tokens_that_it_promised() {
    let abc = format!("sha256-{}", sha(b"abc"));
    let start = format!(
        "grant mal 900\ndeposit mal 10\ndeposit ann 100\ndeposit bob 4000\noffer all mal 800\noffer part mal 105 {abc}\n\
         offer ann.own ann 30"
    );
    let before = run(&start);
    let told =
        |ledger: &Ledger| crate::todo(ledger, "bob").map(|(event, why)| format!("{event}: {why}")).collect::<Vec<_>>();
    assert_eq!(
        told(&before),
        [
            "claim all bob: if it is done: pays 760 (760 of it ends if the season does) net, needs a bond of 3200",
            "claim ann.own bob: if it is done: pays 28 net, needs a bond of 120",
        ]
    );
    let after = run(&format!("{start}\nseason # the first one"));
    assert_eq!(told(&after), ["claim ann.own bob: if it is done: pays 28 net, needs a bond of 120"]);
    for id in ["all", "part"] {
        assert_eq!(after.claims()[id].phase, Phase::Cancelled);
    }
    refused(&after, "claim all bob");
    refused(&after, "prove part bob 616263");
    assert_eq!((has(&after, "mal"), has(&after, "ann")), ((0, 10), (0, 70)), "what is left goes back");
    let claimed = run(&format!("{start}\nclaim all bob\nseason"));
    assert_eq!(claimed.claims()["all"].phase, Phase::Open);
}

#[test]
fn a_judge_is_paid_the_same_whoever_is_right() {
    let people = ["mal", "bob", "eve"].map(|who| format!("deposit {who} 10000\n")).concat();
    for reward in [2, 19, 20, 21, 500] {
        let start = format!("{people}judge judy\noffer w mal {reward} bob\nclaim w bob\ndispute w eve\n");
        let right = run(&format!("{start}clear w judy\n{}", "day\n".repeat(WINDOW as usize)));
        let wrong = run(&format!("{start}refute w judy\n{}", "day\n".repeat(WINDOW as usize)));
        let sum = |ledger: &Ledger, who: &str| has(ledger, who).1;
        assert_eq!((sum(&right, "judy"), sum(&wrong, "judy")), (fee(reward), fee(reward)));
        assert_eq!(
            (sum(&right, "eve"), sum(&wrong, "bob")),
            (10000 - reward, 10000 - crate::bond(reward)),
            "the losers"
        );
        assert_eq!(
            (sum(&right, "bob"), sum(&wrong, "eve")),
            (10000 + 2 * (reward - fee(reward)), 10000),
            "the winners"
        );
    }
    let ended = run(
        "grant eve 100\ndeposit mal 20\ndeposit bob 80\njudge judy\noffer w mal 20\nclaim w bob\ndispute w eve\nseason\nclear w judy",
    );
    assert_eq!((has(&ended, "judy"), has(&ended, "bob")), ((0, 0), (0, 0)));
}

#[test]
fn who_could_work_for_nothing_is_told() {
    let start = "deposit mal 100\ndeposit bob 500\noffer w mal 20\n";
    let told = |more: &str| {
        let mut ledger = ledger();
        format!("{start}{more}").lines().for_each(|line| add(&mut ledger, line).unwrap());
        crate::todo(&ledger, "bob").next().unwrap().1
    };
    for (more, is_told) in [("", true), ("judge bob\njudge mal", true), ("judge bob\njudge judy", false)] {
        assert_eq!(told(more).contains("nobody could judge"), is_told, "{more}");
    }
}

#[test]
fn what_has_a_name_happens_once() {
    let mut ledger = run("deposit ann 100 in-1\npay ann bob 40 rent\nwithdraw bob 10 out-1");
    for (line, why) in [
        ("deposit ann 100 in-1", "in-1 is done already, on day 0"),
        ("pay ann bob 40 rent", "rent is done already, on day 0"),
        ("withdraw bob 10 out-1", "out-1 is done already, on day 0"),
        ("pay ann bob 41 rent", "rent is something else: nothing was done, so take another name"),
        ("pay ann eve 40 rent", "rent is something else: nothing was done, so take another name"),
        ("pay bob ann 5 in-1", "in-1 is something else: nothing was done, so take another name"),
    ] {
        assert_eq!(ledger.check(line).unwrap_err(), why, "{line}");
    }
    let claim = |id| ask(&ledger, "claim", id);
    assert_eq!((claim("rent")["amount"].clone(), claim("rent")["phase"].clone()), (40.into(), "given".into()));
    refused(&ledger, "offer rent ann 5");
    refused(&ledger, "claim rent bob");
    refused(&ledger, "dispute rent ann");
    add(&mut ledger, "offer work ann 5").unwrap();
    refused(&ledger, "pay ann bob 5 work");
    _ = ["pay ann bob 10", "pay ann bob 10"].map(|line| add(&mut ledger, line).unwrap());
    assert_eq!((has(&ledger, "ann"), has(&ledger, "bob")), ((0, 35), (0, 46)));
    assert!(ended(&ledger, "bob", "").is_empty(), "it says nothing about any work");
}

#[test]
fn a_new_name_can_look_like_another() {
    let people = ["bob", "charlie", "u1", "u21", "ann", "worker-a"].map(|who| format!("deposit {who} 100\n")).concat();
    let ledger = run(&format!("{people}judge judy"));
    for (new, other) in [
        ("bbo", "bob"),
        ("b0b", "bob"),
        ("BOB", "bob"),
        ("charly", ""),
        ("charli", "charlie"),
        ("charliie", "charlie"),
        ("charlle", "charlie"),
        ("jduy", "judy"),
        ("u2", ""),
        ("rob", ""),
        ("anna", ""),
        ("", ""),
        ("harlie", "charlie"),
        ("xharlie", "charlie"),
        ("charliex", "charlie"),
        ("charlei", "charlie"),
        ("char1ie", "charlie"),
        ("charlie1", ""),
        ("u12", ""),
        ("1u", "u1"),
        ("worker-b", ""),
        ("workera", "worker-a"),
        ("Bob", "bob"),
        ("judy", ""),
        ("bob", ""),
        ("u", ""),
    ] {
        assert_eq!(ledger.knows(new), ["judy", "bob"].contains(&new));
        assert_eq!(ledger.like(new).unwrap_or_default(), other, "{new}");
    }
    assert_eq!(ledger.like(&format!("{}bbo", "x".repeat(1_000_000))), None, "that would take for ever");
}

fn settlement_input(n: usize, event: &str, short: usize) -> String {
    let mut text = format!("deposit ann {}\ndeposit bob {}\n", 10 * n, 40 * n);
    if short != 0 {
        text += &format!("grant ann {}\n", short * 10);
    }
    for i in 0..n {
        text += &format!("offer c{i} ann 10 bob\n");
        if event == "day" {
            text += &format!("claim c{i} bob\n");
        }
    }
    if event == "day" {
        text += &"day\n".repeat(WINDOW as usize - 1);
    }
    text
}

#[test]
fn a_failed_archive_never_commits_part_of_an_event() {
    use crate::ledger::FAIL_ARCHIVE;
    let folder = std::env::temp_dir().join(format!("deals-archive-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let file = folder.join("market.deals").display().to_string();
    let open = || Store::<Ledger>::with_keys(&file, folder.join("keys")).with_cache(folder.join("cache"));
    let same = |left: &Ledger, right: &Ledger| {
        assert_eq!(left.day, right.day);
        assert_eq!(left.claims(), right.claims());
        assert_eq!(all(left.places()), all(right.places()));
        for list in ["due", "offers"] {
            assert!(left.list(list, "").eq(right.list(list, "")));
        }
        assert_eq!(ask(left, "audit", "")["adds_up"], true);
        for l in [left, right] {
            let sum = l
                .places()
                .fold(Purse::default(), |p, (_, q)| Purse { free: p.free + q.free, earned: p.earned + q.earned });
            assert_eq!(sum, l.issued);
        }
    };
    for (event, short, ends) in [("day", 0, 6), ("season", 6, 6), ("season", 3, 3), ("cancel c0 ann", 0, 1)] {
        let text = settlement_input(6, event, short);
        let replay = |s: &str| {
            let mut l = ledger();
            for line in s.lines() {
                l.add(0, line).unwrap();
            }
            l.settle();
            l
        };
        let before = replay(&text);
        let after = replay(&format!("{text}{event}\n"));
        for at in 1..=ends {
            std::fs::write(&file, &text).unwrap();
            let mut store = open();
            same(store.read().unwrap(), &before);
            FAIL_ARCHIVE.set(at);
            assert!(store.add(&format!("deposit ann 1\n{event}\nday")).unwrap_err().ends_with("; nothing was added"));
            same(store.read().unwrap(), &before);
            FAIL_ARCHIVE.set(at);
            assert!(store.add(event).unwrap_err().contains("injected archive error"));
            assert_eq!(std::fs::read_to_string(&file).unwrap(), text);
            same(store.read().unwrap(), &before);
            same(open().read().unwrap(), &before);
            store.add(event).unwrap();
            same(store.read().unwrap(), &after);
            same(open().read().unwrap(), &after);
            if event != "cancel c0 ann" {
                let left = after.list("due", "").count() + after.list("offers", "").count();
                assert_eq!(left, if event == "day" { 0 } else { 6 - ends });
                store.add(event).unwrap();
                let again = open();
                assert!(all({ again }.read().unwrap().places()).iter().eq(&all(after.places())), "paid once");
            }
            let mut direct = replay(&text);
            FAIL_ARCHIVE.set(at);
            assert_eq!(add(&mut direct, event).unwrap_err(), "injected archive error");
            direct.settle();
            same(&direct, &before);
            add(&mut direct, event).unwrap();
            same(&direct, &after);
        }
    }
    std::fs::remove_dir_all(folder).unwrap();
}

pub(crate) fn saved(ledger: &mut Ledger) -> (Vec<u64>, Vec<u8>) {
    ledger.settle();
    written(ledger.parts())
}

pub(crate) fn written(parts: Vec<&mut dyn lines::Part>) -> (Vec<u64>, Vec<u8>) {
    let name = format!("deals-saved-{}-{:?}", std::process::id(), std::thread::current().id());
    let path = std::env::temp_dir().join(name);
    let mut file = std::fs::File::options().read(true).write(true).create_new(true).open(&path).unwrap();
    std::fs::remove_file(path).unwrap();
    let mut at = 0;
    let ends = parts.into_iter().map(|part| {
        at = part.save(&file, at, false).unwrap();
        at
    });
    let (ends, mut bytes) = (ends.collect(), Vec::new());
    std::io::Read::read_to_end(&mut file, &mut bytes).unwrap();
    (ends, bytes)
}

pub(crate) fn fail_everywhere(ledger: &mut Ledger, line: &str, step: usize, look: bool) -> u64 {
    use crate::ledger::FAIL_ARCHIVE;
    let before = look.then(|| saved(ledger));
    for failures in 0.. {
        FAIL_ARCHIVE.set(1 + failures * step);
        let result = ledger.add(0, line);
        if FAIL_ARCHIVE.replace(0) != 0 {
            result.unwrap();
            return failures as u64;
        }
        assert_eq!(result.unwrap_err(), "injected archive error");
        assert!(before.as_ref().is_none_or(|before| *before == saved(ledger)), "{line} {failures}");
    }
    unreachable!()
}

#[test]
fn a_batch_that_fails_anywhere_leaves_the_saved_bytes_and_can_be_retried() {
    for (n, event, short, step) in
        [(6, "day", 0, 1), (6, "season", 6, 1), (6, "season", 3, 1), (1100, "day", 0, 73), (1100, "season", 1100, 73)]
    {
        let text = settlement_input(n, event, short);
        let (mut tried, mut plain) = (run(&text), run(&text));
        let ends = if event == "day" { n } else { short };
        assert_eq!(fail_everywhere(&mut tried, event, step, true), ends.div_ceil(step) as u64);
        saved(&mut plain);
        plain.add(0, event).unwrap();
        assert!(saved(&mut tried) == saved(&mut plain), "{event} {n}");
    }
}

#[test]
fn no_order_of_events_lets_a_failed_batch_leave_a_trace() {
    let [days, seasons, several] = rounds(100, |round, dice| {
        let [mut days, mut seasons, mut several] = [0; 3];
        let (mut tried, mut plain) = (ledger(), ledger());
        let look = round.is_multiple_of(2);
        for step in 0..150 {
            let (a, b, c) = (dice.roll(4), dice.roll(4), step - dice.roll(12).min(step));
            let line = match (step, dice.roll(18)) {
                (0 | 1, _) => format!("judge u{}", step + 3),
                (2..6, _) => format!("deposit u{} 5000", step - 2),
                (_, 0) => format!("grant u{a} {}", 1 + dice.roll(90)),
                (_, 1..6) => format!("offer c{step} u{a} {}", 1 + dice.roll(40)),
                (_, 6..12) => format!("claim c{c} u{b}"),
                (_, 12) => format!("dispute c{c} u{a}"),
                (_, 13) => format!("refute c{c} u{}", 3 + a % 2),
                (_, 14) => format!("clear c{c} u{}", 3 + a % 2),
                (_, 15) => "season".into(),
                _ => "day".into(),
            };
            if line == "day" || line == "season" {
                let failures = fail_everywhere(&mut tried, &line, 1, look);
                *if line == "day" { &mut days } else { &mut seasons } += failures;
                several += u64::from(failures > 1);
                if look {
                    saved(&mut plain);
                }
                plain.add(0, &line).unwrap();
                assert!(saved(&mut tried) == saved(&mut plain), "{step} {line}");
            } else {
                assert_eq!(tried.add(0, &line), plain.add(0, &line), "{line}");
            }
        }
        [days, seasons, several]
    });
    assert!(days > 200 && seasons > 50 && several > 50, "{days} {seasons} {several}");
}

#[test]
#[ignore = "a measurement"]
fn settling() {
    let cases = ["day.1", "day.1000", "day.10000", "season.0", "season.50", "season.100"].map(String::from);
    crate::weigh::alone("tests::settling", &cases, |case| {
        use crate::ledger::FAIL_ARCHIVE;
        use crate::weigh::{cost, peak};
        let (event, size) = case.split_once('.').unwrap();
        let size: usize = size.parse().unwrap();
        let (n, short, ends) = if event == "day" { (size, 0, size) } else { (10_000, size * 100, size * 100) };
        let text = settlement_input(n, event, short);
        let mut ledger = run(&text);
        let before = peak();
        let mut row = Vec::new();
        cost(&mut row, ["settle", "settle.work"], || add(&mut ledger, event).unwrap());
        row.extend([("rss", peak(), "MB"), ("rss.added", peak() - before, "MB")]);
        if ends > 0 {
            let mut failed = run(&text);
            let mut fail = |ledger: &mut Ledger, names| {
                FAIL_ARCHIVE.set(ends);
                cost(&mut row, names, || assert!(ledger.add(0, event).is_err()));
            };
            fail(&mut failed, ["fail", "fail.work"]);
            // The first one also fetches code that nothing ran before.
            (0..20_000).step_by(ends).for_each(|_| {
                FAIL_ARCHIVE.set(ends);
                failed.add(0, event).unwrap_err();
            });
            fail(&mut failed, ["fail.again", "fail.again.work"]);
            cost(&mut row, ["retry", "retry.work"], || add(&mut failed, event).unwrap());
            assert_eq!(saved(&mut failed), saved(&mut ledger));
            let folder = std::env::temp_dir().join(format!("deals-settling-{}", std::process::id()));
            std::fs::create_dir(&folder).unwrap();
            let file = folder.join("market.deals").display().to_string();
            std::fs::write(&file, &text).unwrap();
            let mut store = Store::<Ledger>::with_keys(&file, folder.join("keys"));
            store.read().unwrap();
            FAIL_ARCHIVE.set(ends);
            store.add(event).unwrap_err();
            let mut fresh = Store::<Ledger>::with_keys(&file, folder.join("keys"));
            cost(&mut row, ["reopen", "reopen.work"], || _ = fresh.add(event).unwrap());
            std::fs::remove_dir_all(folder).unwrap();
        }
        row
    });
}

#[test]
fn a_season_only_expires_new_grants_and_returns_the_earned_part_once() {
    let mut l = run("deposit ann 100\noffer saved ann 10 bob\nseason\ngrant ann 4\noffer mixed ann 10 bob");
    crate::ledger::FAIL_ARCHIVE.set(1);
    assert!(add(&mut l, "season").is_err());
    assert_eq!(has(&l, "ann"), (0, 84));
    assert_eq!(l.expired.free, 0);
    for _ in 0..2 {
        add(&mut l, "season").unwrap();
        assert_eq!(l.expired.free, 4);
        assert_eq!(has(&l, "ann"), (0, 90));
        assert_eq!(l.find("mixed").unwrap().phase, Phase::Cancelled);
        assert_eq!(l.find("saved").unwrap().phase, Phase::Offered);
        assert_eq!(l.list("offers", "").count(), 1);
    }
    add(&mut l, "grant bob 12").unwrap();
    add(&mut l, "season").unwrap();
    assert_eq!(l.expired.free, 16);
    assert_eq!(has(&l, "bob"), (0, 0));
    assert_eq!(ask(&l, "audit", "")["adds_up"], true);
}

#[test]
fn usage_follows_other_writers_many_payers_and_replacement() {
    let folder = std::env::temp_dir().join(format!("deals-usage-{}", std::process::id()));
    std::fs::create_dir(&folder).unwrap();
    let path = folder.join("market.deals");
    let open =
        || Store::<Ledger>::with_keys(path.to_str().unwrap(), folder.join("keys")).with_cache(folder.join("cache"));
    let proof = sha(b"a");
    let work = |id: &str, payer: &str| format!("offer {id} {payer} 10 sha256-{proof}\nprove {id} bob 61\n");
    let mut writer = open();
    let mut reader = open();
    writer.add("deposit ann 100\npay ann bob 5 transfer").unwrap();
    assert_eq!(reader.read().unwrap().usage("ann")["paid_jobs"], 0);
    writer.add(&work("a", "ann")).unwrap();
    let l = reader.read().unwrap();
    assert_eq!(l.usage("ann")["gross_rewards"], 10);
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| assert_eq!(l.usage("ann")["paid_jobs"], 1));
        }
    });
    assert!(reader.add(&format!("{}withdraw ann 500", work("b", "ann"))).is_err());
    assert_eq!(reader.read().unwrap().usage("ann")["paid_jobs"], 1);
    writer.add(&format!("day\n{}", work("b", "ann"))).unwrap();
    assert_eq!(reader.read().unwrap().usage("ann")["last_paid_day"], 1);
    let many: String =
        (0..300).map(|i| format!("deposit u{i} 10\n{}", work(&format!("task{i}"), &format!("u{i}")))).collect();
    writer.add(&many).unwrap();
    let l = reader.read().unwrap();
    for i in (0..300).chain((0..300).rev()) {
        assert_eq!(l.usage(&format!("u{i}"))["gross_rewards"], 10);
    }
    assert_eq!(l.usage("ann")["paid_jobs"], 2);
    drop(writer);
    assert_eq!(open().read().unwrap().usage("ann"), l.usage("ann"));
    std::fs::write(&path, "deposit ann 100\n").unwrap();
    assert_eq!(
        reader.read().unwrap().usage("ann"),
        json!({"payer":"ann","day":0,"paid_jobs":0,"gross_rewards":0,"last_paid_day":null})
    );
    drop(reader);
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn work_matches_a_full_scan_as_funds_and_claims_change() {
    let proof = format!("sha256-{}", sha(b"a"));
    let mut ledger = run("deposit ann 50000\ndeposit bob 1000\ndeposit eve 100");
    for i in 0..300 {
        let maker = ["", " bob", " eve"][i % 3];
        let rule = if i % 2 == 0 { format!(" {proof}") } else { String::new() };
        add(&mut ledger, &format!("offer job{i} ann {}{maker}{rule}", 2 + i % 7)).unwrap();
    }
    for line in [
        "offer self bob 12",
        "withdraw bob 976",
        "claim job1 bob",
        "prove job4 bob 61",
        "cancel job10 ann",
        "deposit bob 32",
        "day",
    ] {
        add(&mut ledger, line).unwrap();
        let claims = ledger.claims();
        for who in ["bob", "eve", "ann", "new"] {
            let mut expected = claims
                .iter()
                .filter(|(id, c)| {
                    if c.proof.is_empty() {
                        ledger.check(&format!("claim {id} {who}")).is_ok()
                    } else {
                        ledger.check(&format!("prove {id} {who} 61")).is_ok()
                    }
                })
                .collect::<Vec<_>>();
            expected.sort_by_key(|(_, c)| (std::cmp::Reverse(c.amount), c.proof.is_empty(), c.by.is_empty()));
            let actual = ledger.work(who).map(|(id, _)| id.to_string()).collect::<Vec<_>>();
            assert!(actual.iter().eq(expected.iter().map(|(id, _)| *id)), "{who} after {line}");
        }
    }
}

#[test]
fn assigned_jobs_keep_their_combined_cursor_and_public_price_cutoff() {
    let proof = format!("sha256-{}", sha(b"a"));
    let ledger = run(&format!(
        "deposit ann 200\noffer a ann 10 bob\noffer b ann 10 bob {proof}\noffer c ann 9 bob\noffer d ann 8 bob {proof}\noffer e ann 7"
    ));
    let all = ledger.list("for bob", "").collect::<Vec<_>>();
    assert_eq!(all.iter().map(|(_, id, _)| id.as_str()).collect::<String>(), "abcd");
    for (i, (cursor, ..)) in all.iter().enumerate() {
        let rest = ledger.list("for bob", cursor).map(|(_, id, _)| id).collect::<String>();
        assert_eq!(rest, &"abcd"[i..]);
    }
    assert_eq!(ledger.offers("bob", false, 0).map(|(id, _)| id).collect::<String>(), "ac");
    assert_eq!(ledger.work("bob").map(|(id, _)| id).collect::<String>(), "bd");
    assert_eq!(
        crate::todo(&ledger, "bob").map(|(event, _)| event).collect::<Vec<_>>(),
        ["cancel a bob", "cancel c bob"]
    );
}

#[test]
fn initial_lists_match_incremental_updates_across_settlement() {
    let proof = format!("sha256-{}", sha(b"a"));
    for count in [1023, 1024, 1025] {
        let (mut batch, mut each) = (ledger(), ledger());
        let mut put = |line: &str| {
            batch.add(0, line).unwrap();
            add(&mut each, line).unwrap();
        };
        put("deposit payer 100000");
        put("deposit bob 1000");
        for i in 0..count {
            let maker = if i % 3 == 0 { "" } else { " bob" };
            let rule = if i % 2 == 0 { format!(" {proof}") } else { String::new() };
            put(&format!("offer j{i} payer {}{maker}{rule}", 10 + i % 7));
        }
        let duplicate = "offer j1 payer 99";
        assert!(batch.add(0, duplicate).unwrap_err().contains("already"));
        batch.parts();
        assert!(batch.add(0, duplicate).unwrap_err().contains("already"));
        batch.add(0, "offer z payer 20").unwrap();
        add(&mut each, "offer z payer 20").unwrap();
        batch.parts();
        assert_eq!(batch.claims(), each.claims());
        assert_eq!(has(&batch, "payer"), has(&each, "payer"));
        batch.settle();
        for line in [
            "cancel j1 payer",
            "prove j2 bob 61",
            "claim j3 bob 61",
            "day",
            "day",
            "day",
            "day",
            "day",
            "day",
            "day",
            "offer j1b payer 11",
        ] {
            add(&mut batch, line).unwrap();
            add(&mut each, line).unwrap();
            for name in ["offers", "for bob", "of payer", "work", "proof", "due", "mine payer"] {
                assert!(batch.list(name, "").eq(each.list(name, "")), "{count} {line} {name}");
            }
            assert!(batch.work("bob").eq(each.work("bob")));
        }
        assert_eq!(batch.claims(), each.claims());
        assert_eq!(batch.find("j3").unwrap().phase, Phase::Paid);
        assert_eq!(has(&batch, "bob"), has(&each, "bob"));
    }
}

#[test]
fn draft_discovery_agrees_with_attempts_and_skips_programs() {
    let rules = "starts hello; has 보고서; words >= 2".as_bytes();
    let module = wat::parse_str(
        r#"(module (memory (export "memory") 1)
        (func (export "check") (param i32 i32) (result i32) (i32.const 1)))"#,
    )
    .unwrap();
    let text = "hello 보고서";
    let check = format!("check-{}", sha(rules));
    let hash = format!("sha256-{}", sha(text.as_bytes()));
    let program = format!("check-{}", sha(&module));
    let l = run(&format!(
        "deposit p 200\ncheck {}\ncheck {}\noffer z p 9 {hash}\noffer b p 9 who {check}\noffer a p 9 {check}\noffer top p 10 who {program}\noffer other p 50 else {hash}\noffer judged p 50",
        hex(rules),
        hex(&module)
    ));
    let texts = ["hello", "hello 보고서", "hello 보고서 추가", text];
    let pick = l.draft_parts("hello ", &["nothing", "보고", "보고"], "서").unwrap();
    assert_eq!(pick(&check), Some(1));
    assert_eq!(pick(&program), None);
    assert_eq!(l.draft_parts("hello ", &[], "보고서").unwrap()(&check), None);
    let prefix = "a".repeat(PROOF_BYTES as usize - 4);
    assert!(l.draft_parts(&prefix, &["한"], "!").is_ok());
    assert_eq!(l.draft_parts(&prefix, &["한", "한!"], "!").err().unwrap().0, 1);
    let first = l.draft_parts("", &texts, "").unwrap();
    assert_eq!(first(&check), Some(1));
    assert_eq!(first(&program), None);
    assert_eq!(first(&hash), None);
    assert_eq!(first("check-missing"), None);
    assert_eq!(l.draft_parts("", &[], "").unwrap()(&check), None);
    for start in 0..texts.len() {
        let slice = &texts[start..];
        let expected = slice.iter().position(|t| l.draft(t).unwrap()(&check) == Some(true));
        assert_eq!(l.draft_parts("", slice, "").unwrap()(&check), expected);
    }
    let long = "가".repeat(PROOF_BYTES as usize / 3 + 1);
    assert_eq!(l.draft_parts("", &[text, &long], "").err(), Some((1, l.draft(&long).err().unwrap())));
    let jobs = l.proof_views("who", "").collect::<Vec<_>>();
    assert_eq!(jobs.iter().map(|(_, id, _)| id.as_str()).collect::<Vec<_>>(), ["top", "a", "b", "z"]);
    for (n, (place, ..)) in jobs.iter().enumerate() {
        assert!(l.proof_views("who", place).eq(jobs[n..].iter().cloned()));
    }
    for content in [text, "hello", "hello 보고서 추가", "\n", "한글"] {
        let mut accepts = l.draft(content).unwrap();
        assert_eq!(accepts(&program), None);
        assert!(l.attempt("top", &hex(content.as_bytes())).unwrap());
        for (_, id, c) in &jobs[1..] {
            let expected = Some(l.attempt(id, &hex(content.as_bytes())).unwrap());
            assert_eq!(accepts(c.proof), expected);
            assert_eq!(accepts(&program), None);
            assert_eq!(accepts(c.proof), expected);
        }
    }
    assert!(l.draft(&"a".repeat(PROOF_BYTES as usize)).is_ok());
    assert!(l.draft(&"a".repeat(PROOF_BYTES as usize + 1)).is_err());
}

#[test]
fn payout_remembers_the_reward_split_even_after_spending_and_expiry() {
    let hash = sha(b"x");
    for gross in [2u64, 3, 19, 20, 21, 99, 100, 101] {
        for free in 0..=gross {
            let mut l = ledger();
            if free > 0 {
                add(&mut l, &format!("grant p {free}")).unwrap();
            }
            if free < gross {
                add(&mut l, &format!("deposit p {}", gross - free)).unwrap();
            }
            add(&mut l, &format!("offer job p {gross} sha256-{hash}")).unwrap();
            assert_eq!(l.find("job").unwrap().payout(), None);
            add(&mut l, "prove job maker 78").unwrap();
            let got = l.find("job").unwrap();
            let paid = got.payout().unwrap();
            assert_eq!(paid.free, free.saturating_sub(fee(gross)));
            assert_eq!(paid.sum(), gross - fee(gross));
            assert_eq!(paid, l.purse(&Place::Person("maker".into())));
            assert_eq!(got.reward, Purse::default());
            if paid.earned > 0 {
                add(&mut l, &format!("withdraw maker {}", paid.earned)).unwrap();
            }
            add(&mut l, "season").unwrap();
            assert_eq!(has(&l, "maker"), (0, 0));
            assert_eq!(l.bought("p").next().unwrap().1.payout(), Some(paid));
        }
    }
}

#[test]
fn paid_work_excludes_bonds_transfers_and_rewards_expired_before_settlement() {
    let base = "grant p 8\ndeposit p 50\ndeposit maker 100\noffer job p 21\nclaim job maker";
    for end in ["accept job p", "day\nday\nday\nday\nday\nday\nday"] {
        for (before, expected) in [("", Purse { free: 6, earned: 13 }), ("season\n", Purse { free: 0, earned: 12 })] {
            let l = run(&format!("{base}\n{before}{end}"));
            let c = l.find("job").unwrap();
            assert_eq!(c.payout(), Some(expected));
            assert_eq!(has(&l, "maker"), (expected.free, 100 + expected.earned));
        }
    }
    let l = run(
        "grant p 10\ndeposit maker 100\noffer job p 10\nclaim job maker\nseason\naccept job p\npay maker p 10 gift",
    );
    assert_eq!(l.find("job").unwrap().payout(), Some(Purse::default()));
    assert_eq!(l.find("gift").unwrap().payout(), None);
}

#[test]
fn largest_offer_fits_a_receipt() {
    let mut l = ledger();
    let hash = sha(b"x");
    add(&mut l, "grant p 1000000000").unwrap();
    assert!(add(&mut l, &format!("offer big p 1000000001 sha256-{hash}")).is_err());
    add(&mut l, &format!("offer job p 1000000000 sha256-{hash}")).unwrap();
    add(&mut l, "prove job maker 78").unwrap();
    let paid = l.find("job").unwrap().payout().unwrap();
    assert_eq!(paid, Purse { free: 1_000_000_000 - fee(1_000_000_000), earned: 0 });
    assert_eq!(paid, l.purse(&Place::Person("maker".into())));
}

#[test]
fn rebuilding_lists_keeps_deadlines_live_before_and_after_a_snapshot() {
    let (mut batch, mut each) = (ledger(), ledger());
    let put = |a: &mut Ledger, b: &mut Ledger, line: &str| {
        a.add(0, line).unwrap();
        add(b, line).unwrap();
    };
    for line in ["deposit payer 50000", "deposit bob 5000", "deposit dan 5000"] {
        put(&mut batch, &mut each, line);
    }
    for n in 0..1100 {
        put(&mut batch, &mut each, &format!("offer j{n} payer 10"));
    }
    for line in ["claim j0 bob", "claim j1 bob", "dispute j1 dan", "cancel j2 payer"] {
        put(&mut batch, &mut each, line);
    }
    drop(batch.parts());
    for _ in 0..WINDOW {
        put(&mut batch, &mut each, "day");
    }
    assert_eq!(batch.find("j0").unwrap().phase, Phase::Paid);
    put(&mut batch, &mut each, "claim j3 bob");
    put(&mut batch, &mut each, "dispute j3 payer");
    put(&mut batch, &mut each, "claim j4 bob");
    for day in 0..=JUDGE_WINDOW {
        if day > 0 {
            put(&mut batch, &mut each, "day");
        }
        batch.settle();
        if day == 0 {
            drop(batch.parts());
        }
        for name in ["due", "of bob", "of payer", "mine payer", "in payer", "in dan", "disputes", "offers", "work"] {
            assert!(batch.list(name, "").eq(each.list(name, "")), "{day} {name}");
        }
        assert_eq!(batch.claims(), each.claims());
        assert_eq!(all(batch.places()), all(each.places()));
    }
}

#[test]
fn usage_survives_snapshot_boundaries_and_counts_only_final_rewards() {
    let folder = std::env::temp_dir().join(format!("payer-snapshot-{}", std::process::id()));
    std::fs::create_dir(&folder).unwrap();
    let path = folder.join("market.deals");
    let open =
        || Store::<Ledger>::with_keys(path.to_str().unwrap(), folder.join("keys")).with_cache(folder.join("cache"));
    let proof = sha(b"a");
    let mut data = String::from("deposit bob 10000\ndeposit ann 1000000\npay ann bob 10 gift\n");
    for i in 0..4200 {
        data += &format!("offer j{i} ann 10 sha256-{proof}\nprove j{i} bob 61\n");
    }
    data += "offer pending ann 50\nclaim pending bob\noffer cancelled ann 50\ncancel cancelled ann\n";
    data += "grant eve 30\noffer expired eve 30\nclaim expired bob\nseason\naccept expired eve\n";
    std::fs::write(&path, &data).unwrap();
    let verify = |day, jobs, gross, last| {
        let mut reader = open();
        let ledger = reader.read().unwrap();
        assert_eq!(
            ledger.usage("ann"),
            json!({"payer":"ann","day":day,"paid_jobs":jobs,"gross_rewards":gross,"last_paid_day":last})
        );
        assert_eq!(ledger.paid_source("bob", &format!("sha256-{proof}")).as_deref(), Some("j4199"));
        assert!(ledger.paid_source("bob", "").is_none());
        assert_eq!(ledger.committed("ann"), 42200);
        assert_eq!(ledger.committed("eve"), 60);
        assert_eq!(ledger.committed("bob"), 0);
        assert_eq!(ledger.usage("eve")["last_paid_day"], json!(null));
        assert_eq!(ledger.usage("eve")["paid_jobs"], 0);
        let paid = ledger.bought("ann").filter(|(_, c)| c.phase == Phase::Paid && c.amount > 0);
        assert_eq!(paid.map(|(_, c)| c.amount).sum::<u64>(), gross);
    };
    verify(0, 4200, 42000, 0);
    assert!(
        std::fs::read_dir(folder.join("cache"))
            .unwrap()
            .flatten()
            .any(|f| f.path().extension().is_some_and(|e| e == "lines"))
    );
    verify(0, 4200, 42000, 0);
    open().add(&"day\n".repeat(WINDOW as usize)).unwrap();
    verify(WINDOW, 4201, 42050, WINDOW);
    std::fs::remove_dir_all(folder.join("cache")).unwrap();
    verify(WINDOW, 4201, 42050, WINDOW);
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn a_second_archive_entry_neither_loses_nor_repeats_the_first_payment() {
    let proof = sha(b"a");
    for second in ["pay ann bob 10 gift", "offer cancelme ann 10\ncancel cancelme ann", "withdraw ann 10 out"] {
        let mut l = run(&format!("deposit ann 100\noffer first ann 10 sha256-{proof}\nprove first bob 61"));
        drop(l.parts());
        assert_eq!(l.usage("ann")["paid_jobs"], 1);
        add(&mut l, "day").unwrap();
        for line in second.lines() {
            add(&mut l, line).unwrap();
        }
        drop(l.parts());
        assert_eq!(l.usage("ann"), json!({"payer":"ann","day":1,"paid_jobs":1,"gross_rewards":10,"last_paid_day":0}));
        add(&mut l, &format!("offer later ann 12 sha256-{proof}")).unwrap();
        add(&mut l, "prove later bob 61").unwrap();
        assert_eq!(l.usage("ann"), json!({"payer":"ann","day":1,"paid_jobs":2,"gross_rewards":22,"last_paid_day":1}));
    }
}

#[test]
fn payment_after_non_work_entries_starts_a_total_even_after_repacking() {
    let mut l = ledger();
    let proof = sha(b"a");
    for line in
        ["deposit ann 100 seed", "pay ann bob 10 gift", "withdraw ann 10 out", "offer no ann 10", "cancel no ann"]
    {
        add(&mut l, line).unwrap();
        drop(l.parts());
        assert_eq!(l.usage("ann")["paid_jobs"], 0);
    }
    for (i, total) in [12, 24].into_iter().enumerate() {
        add(&mut l, "day").unwrap();
        add(&mut l, &format!("offer j{i} ann 12 sha256-{proof}")).unwrap();
        add(&mut l, &format!("prove j{i} bob 61")).unwrap();
        drop(l.parts());
        add(&mut l, &format!("pay ann bob 5 gift{i}")).unwrap();
        assert_eq!(
            l.usage("ann"),
            json!({"payer":"ann","day":i+1,"paid_jobs":i+1,"gross_rewards":total,"last_paid_day":i+1})
        );
    }
    assert_eq!(has(&l, "ann"), (0, 46));
    assert_eq!(l.bought("ann").count(), 7);
    assert_eq!(ask(&l, "audit", "")["adds_up"], true);
}

#[test]
fn transfers_and_proofs_share_a_prefix_without_sharing_payment_status() {
    let mut l = ledger();
    let proof = sha(b"a");
    for line in ["deposit ann 100", "pay ann bob 10 ann", "pay bob ann 3 anna"] {
        add(&mut l, line).unwrap();
    }
    drop(l.parts());
    assert!(l.called("ann").map(|(id, _)| id).eq(["ann"]));
    add(&mut l, &format!("offer ann.task ann 11 sha256-{proof}")).unwrap();
    add(&mut l, "prove ann.task bob 61").unwrap();
    add(&mut l, "pay ann bob 5 ann.task.second").unwrap();
    drop(l.parts());
    assert!(l.called("ann").map(|(id, _)| id).eq(["ann.task.second", "ann.task", "ann"]));
    assert!(l.called("ann.task").map(|(id, _)| id).eq(["ann.task.second", "ann.task"]));
    assert_eq!(l.usage("ann")["gross_rewards"], 11);
    assert_eq!(l.usage("bob")["paid_jobs"], 0);
    refused(&l, "offer ann ann 5");
}

#[test]
fn payer_order_covers_the_same_candidates_and_avoids_sparse_scans() {
    let proof = format!("sha256-{}", sha(b"x"));
    let mut l = ledger();
    assert!(!l.demand_views("maker").0);
    for i in 0..80 {
        let name = format!("p{i}");
        add(&mut l, &format!("deposit {name} 100")).unwrap();
        add(&mut l, &format!("offer a{i} {name} 10 {proof}")).unwrap();
        add(&mut l, &format!("offer b{i} {name} 20 maker {proof}")).unwrap();
        if i % 5 == 0 {
            add(&mut l, &format!("cancel a{i} {name}")).unwrap();
        }
    }
    for line in [
        "deposit maker 500".to_string(),
        format!("offer self maker 5 {proof}"),
        format!("offer other maker 5 rival {proof}"),
        "offer judged maker 10".to_string(),
        "claim judged p1".to_string(),
    ] {
        add(&mut l, &line).unwrap();
    }
    let (indexed, jobs) = l.demand_views("maker");
    assert!(indexed);
    let mut actual = jobs.collect::<Vec<_>>();
    assert!(actual.windows(2).all(|w| w[0].payer <= w[1].payer));
    let mut expected = l.proof_views("maker", "").map(|(_, _, claim)| claim).collect::<Vec<_>>();
    for claims in [&mut actual, &mut expected] {
        claims.sort_by_key(|c| (c.payer, c.amount));
    }
    assert_eq!(actual, expected);
    assert!(!l.demand_views("rival").0);
    assert!(!l.demand_views("stranger").0);
}

#[test]
fn small_proof_sets_do_not_need_the_payer_index() {
    let mut l = ledger();
    let proof = format!("sha256-{}", sha(b"content"));
    for i in 0..128 {
        let audience = if i % 2 == 0 { " maker" } else { "" };
        add(&mut l, &format!("deposit p{i} 10")).unwrap();
        add(&mut l, &format!("offer j{i} p{i} 10{audience} {proof}")).unwrap();
        if i == 126 {
            assert!(!l.demand_views("maker").0);
        }
    }
    let (indexed, jobs) = l.demand_views("maker");
    assert!(indexed);
    assert_eq!(jobs.count(), 128);
    assert!(!l.demand_views("other").0);
    add(&mut l, "cancel j0 p0").unwrap();
    assert!(!l.demand_views("maker").0);
    assert_eq!(l.proof_views("maker", "").count(), 127);
}

#[test]
fn reuse_requires_a_paid_proof_by_the_same_maker_and_preserves_the_first_offset() {
    let proof = format!("sha256-{}", sha(b"x"));
    let other = format!("sha256-{}", sha(b"y"));
    let mut l = run(&format!(
        "deposit buyer 500\ndeposit maker 50\noffer a buyer 10 {proof}\noffer b buyer 21 maker {proof}\noffer c buyer 11 {proof}\noffer diff buyer 10 {other}\noffer mine maker 5 {proof}\noffer restricted buyer 5 another {proof}\noffer judged buyer 10\noffer cancelled buyer 15 {proof}\ncancel cancelled buyer"
    ));
    refused(&l, "reuse b maker a");
    l.add(123, "prove a maker 78").unwrap();
    l.settle();
    let before = l.claims();
    for line in [
        "reuse b maker missing",
        "reuse b maker b",
        "reuse b maker cancelled",
        "reuse c another a",
        "reuse b another a",
        "reuse diff maker a",
        "reuse mine maker a",
        "reuse restricted maker a",
        "reuse judged maker a",
        "reuse cancelled maker a",
        "reuse a maker a",
    ] {
        assert!(l.add(456, line).is_err(), "{line}");
    }
    assert_eq!(l.claims(), before);
    l.add(456, "reuse b maker a").unwrap();
    l.add(789, "reuse c maker b").unwrap();
    l.settle();
    for id in ["a", "b", "c"] {
        let c = l.find(id).unwrap();
        assert_eq!(c.phase, Phase::Paid);
        assert_eq!(c.content, Some(123));
    }
    refused(&l, "reuse c maker a");
    assert_eq!(has(&l, "maker"), (0, 50 - 5 + 9 + 19 + 10));
    assert_eq!(l.usage("buyer")["paid_jobs"], 3);
}

#[test]
fn original_sources_follow_the_maker_and_proof_not_later_references() {
    let proof = format!("check-{}", sha(b"has x"));
    let mut l = run(&format!(
        "check 6861732078\ndeposit p 200\noffer a p 10 {proof}\noffer b p 10 {proof}\noffer c p 10 {proof}\noffer d p 10 {proof}"
    ));
    refused(&l, "prove a maker 79");
    assert!(l.paid_source("maker", &proof).is_none());
    add(&mut l, "prove a maker 78").unwrap();
    add(&mut l, "prove b other 7879").unwrap();
    add(&mut l, "prove c maker 7978").unwrap();
    add(&mut l, "reuse d maker a").unwrap();
    assert_eq!(l.paid_source("maker", &proof).as_deref(), Some("c"));
    assert_eq!(l.paid_source("other", &proof).as_deref(), Some("b"));
    assert!(l.paid_source("p", &proof).is_none());
    assert!(l.paid_source("maker", "check-unknown").is_none());
}

#[test]
fn source_rows_survive_growth_replacement_and_replay() {
    let folder = std::env::temp_dir().join(format!("source-rows-{}", std::process::id()));
    std::fs::create_dir(&folder).unwrap();
    let path = folder.join("market.deals");
    let cache = folder.join("cache");
    let open = || Store::<Ledger>::with_keys(path.to_str().unwrap(), folder.join("keys")).with_cache(cache.clone());
    let proof = |i: usize| format!("sha256-{}", sha(&(i as u64).to_le_bytes()));
    let orders = |range: std::ops::Range<usize>| {
        let mut data = String::new();
        for i in range {
            let hex = hex(&(i as u64).to_le_bytes());
            data += &format!("offer j{i} p 10 {}\nprove j{i} maker {hex}\n", proof(i));
        }
        data
    };
    std::fs::write(&path, format!("deposit p 100000\n{}", orders(0..4200))).unwrap();
    assert_eq!(open().read().unwrap().paid_source("maker", &proof(0)).as_deref(), Some("j0"));
    let update = format!("offer latest p 10 {}\nprove latest maker 0000000000000000\n", proof(0));
    open().add(&(update + &orders(4200..8500))).unwrap();
    for rebuild in [false, true] {
        if rebuild {
            std::fs::remove_dir_all(&cache).unwrap();
        }
        let mut reader = open();
        let l = reader.read().unwrap();
        assert_eq!(l.paid_source("maker", &proof(0)).as_deref(), Some("latest"));
        for i in 1..8500 {
            assert_eq!(l.paid_source("maker", &proof(i)).unwrap(), format!("j{i}"));
        }
        assert!(l.paid_source("other", &proof(0)).is_none());
        assert!(l.paid_source("maker", &proof(8500)).is_none());
    }
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn delivery_digits_accept_exactly_hex_pairs_up_to_the_limit() {
    use crate::check::bytes;
    for a in 0..=127u8 {
        for b in 0..=127u8 {
            let pair = [a, b];
            let text = std::str::from_utf8(&pair).unwrap();
            if a.is_ascii_hexdigit() && b.is_ascii_hexdigit() {
                assert_eq!(bytes(text).unwrap(), [u8::from_str_radix(text, 16).unwrap()]);
            } else {
                assert!(bytes(text).is_err());
            }
        }
    }
    for bad in ["0", "aaa", "é", "🙂", "Ａ0", "00fg", "F\n"] {
        assert!(bytes(bad).is_err());
    }
    assert!(bytes("").unwrap().is_empty());
    let max = "aF".repeat(PROOF_BYTES as usize);
    assert_eq!(bytes(&max).unwrap(), vec![0xaf; PROOF_BYTES as usize]);
    assert!(bytes(&(max + "00")).is_err());
}

#[test]
fn dense_payments_match_replay_across_the_cutoff_and_preserve_other_claims() {
    use crate::ledger::FAIL_ARCHIVE;
    for (n, disputed) in [(1023, false), (1024, false), (1025, false), (1025, true)] {
        let mut text = settlement_input(n, "day", 0);
        text += "deposit ann 100000\ndeposit bob 100000\ndeposit dan 100000\noffer c10x ann 10 bob\nclaim c10x bob\noffer c0.p ann 10\noffer z ann 10\n";
        if disputed {
            text += "dispute c0 dan\n";
        }
        let replay = |text: &str| {
            let mut l = ledger();
            for line in text.lines() {
                l.add(0, line).unwrap();
            }
            l
        };
        let mut indexed = replay(&text);
        indexed.settle();
        drop(indexed.parts());
        let before = indexed.claims();
        FAIL_ARCHIVE.set(n - usize::from(disputed));
        assert!(indexed.add(0, "day").unwrap_err().contains("injected archive error"));
        assert_eq!(indexed.claims(), before);
        assert_eq!(indexed.day, WINDOW - 1);
        add(&mut indexed, "day").unwrap();
        let mut reference = replay(&text);
        drop(reference.parts());
        FAIL_ARCHIVE.set(n - usize::from(disputed));
        assert!(reference.add(0, "day").unwrap_err().contains("injected archive error"));
        assert_eq!(reference.day, WINDOW - 1);
        assert_eq!(reference.claims(), before);
        reference.add(0, "day").unwrap();
        assert!(indexed.list("due", "").eq(reference.list("due", "")));
        reference.settle();
        assert_eq!(indexed.claims(), reference.claims());
        assert_eq!(all(indexed.places()), all(reference.places()));
        assert_eq!(ask(&indexed, "audit", ""), ask(&reference, "audit", ""));
        for list in ["due", "offers", "work", "of bob", "of ann", "mine ann", "disputes", "in dan"] {
            assert!(indexed.list(list, "").eq(reference.list(list, "")), "{list} {n}");
        }
        assert_eq!(indexed.find("c10x").unwrap().phase, Phase::Open);
        assert_eq!(indexed.find("c0.p").unwrap().phase, Phase::Offered);
    }
}

#[test]
fn phase_watch_coalesces_transitions_and_preserves_duplicate_positions() {
    let mut l = run("deposit ann 1000\ndeposit bob 1000\noffer a ann 10 bob\nclaim a bob");
    let (token, phases) = l.watch_prefixed_phases("", &["b", "a", "b", "ab", "a"], "initial");
    assert_eq!(phases, [None, Some("open"), None, None, Some("open")]);
    for line in ["dispute a dan", "clear a carl", "offer b ann 10", "claim b bob", "pay ann bob 10 other"] {
        add(&mut l, line).unwrap();
    }
    assert!(l.phase_changes("wrong", "second").is_none());
    let (next, changes) = l.phase_changes(&token, "second").unwrap();
    assert_eq!(json!(changes), json!({"open":[0,2]}));
    assert_ne!(token, next);
    assert!(l.phase_changes(&token, "second").is_none());
    assert_eq!(l.phase_changes(&next, "second").unwrap(), (next.clone(), Default::default()));
    for _ in 0..WINDOW {
        add(&mut l, "day").unwrap();
    }
    let (last, changes) = l.phase_changes(&next, "third").unwrap();
    assert_eq!(json!(changes), json!({"paid":[0,1,2,4]}));
    l.watch_prefixed_phases("", &["b"], "third");
    assert!(l.phase_changes(&last, "third").is_none());
}

#[test]
fn phase_watch_survives_failed_bulk_settlement_without_partial_updates() {
    let mut l = run(&settlement_input(1024, "day", 0));
    let (token, _) = l.watch_prefixed_phases("", &["c1023", "c0", "unknown"], "before");
    crate::ledger::FAIL_ARCHIVE.set(1024);
    assert!(l.add(0, "day").is_err());
    assert!(l.phase_changes(&token, "before").unwrap().1.is_empty());
    add(&mut l, "day").unwrap();
    assert_eq!(json!(l.phase_changes(&token, "after").unwrap().1), json!({"paid":[0,1]}));
}

#[test]
fn dense_deadlines_match_sparse_lookups_with_disputes_and_mixed_balances() {
    use crate::ledger::FAIL_ARCHIVE;
    let mut text = String::from(
        "grant payer 103\ndeposit payer 50000\ngrant maker 77\ndeposit maker 100000\ndeposit rival 1000\n",
    );
    for (id, who) in [("self", "payer"), ("outside", "rival")] {
        text += &format!("offer {id} payer 21 maker\nclaim {id} maker\ndispute {id} {who}\n");
    }
    text += &"day\n".repeat((JUDGE_WINDOW - WINDOW) as usize);
    for i in 0..1024 {
        text += &format!("offer task.{i} payer 21 maker\nclaim task.{i} maker\n");
    }
    text += &"day\n".repeat(WINDOW as usize - 1);
    let mut dense = run(&text);
    text += "deposit other 50000\n";
    for i in 0..1100 {
        text += &format!("offer waiting{i} other 10\n");
    }
    let mut sparse = run(&text);
    for l in [&mut dense, &mut sparse] {
        drop(l.parts());
        let before = all(l.places());
        FAIL_ARCHIVE.set(1025);
        assert!(l.add(0, "day").unwrap_err().contains("injected archive error"));
        assert_eq!(all(l.places()), before);
        assert_eq!(l.day, JUDGE_WINDOW - 1);
        add(l, "day").unwrap();
        assert_eq!(l.find("self").unwrap().phase, Phase::Lapsed);
        assert_eq!(l.find("outside").unwrap().phase, Phase::Open);
        assert_eq!(l.list("due", "").count(), 1);
        assert_eq!(ask(l, "audit", "")["adds_up"], true);
    }
    for who in ["maker", "payer", "rival"] {
        assert_eq!(has(&dense, who), has(&sparse, who));
    }
    assert_eq!(dense.fees, sparse.fees);
    assert_eq!(dense.usage("payer"), sparse.usage("payer"));
    for i in 0..1024 {
        let id = format!("task.{i}");
        assert_eq!(dense.find(&id), sparse.find(&id));
        assert_eq!(dense.find(&id).unwrap().phase, Phase::Paid);
    }
}

#[test]
fn a_fully_paid_batch_releases_mixed_bonds_once_and_accepts_new_work() {
    use crate::ledger::FAIL_ARCHIVE;
    let n = 1024;
    let reward = 21;
    let bond = reward * BOND_MULTIPLE;
    let mut l = run(&format!("grant p 8\ndeposit p {}\ngrant m 19\ndeposit m {}", n * reward - 8, n * bond - 19));
    for i in 0..n {
        add(&mut l, &format!("offer job{i} p {reward} m")).unwrap();
        add(&mut l, &format!("claim job{i} m")).unwrap();
    }
    for _ in 1..WINDOW {
        add(&mut l, "day").unwrap();
    }
    drop(l.parts());
    FAIL_ARCHIVE.set(n as usize);
    assert!(l.add(0, "day").is_err());
    assert_eq!(l.list("due", "").count(), n as usize);
    assert_eq!(has(&l, "m"), (0, 0));
    assert_eq!(l.fees, Purse::default());
    add(&mut l, "day").unwrap();
    let free = 19 + 8 - fee(reward);
    let maker = (free, n * (reward + bond - fee(reward)) - free);
    assert_eq!(has(&l, "m"), maker);
    assert_eq!(l.fees, Purse { free: fee(reward), earned: (n - 1) * fee(reward) });
    assert_eq!(l.find("job0").unwrap().payout(), Some(Purse { free: 8 - fee(reward), earned: 13 }));
    for list in ["due", "of p", "of m", "mine p", "offers"] {
        assert_eq!(l.list(list, "").count(), 0);
    }
    drop(l.parts());
    add(&mut l, "day").unwrap();
    assert_eq!(has(&l, "m"), maker);
    for line in ["deposit p 21", "offer again p 21 m", "claim again m"] {
        add(&mut l, line).unwrap();
    }
    assert_eq!(l.list("due", "").next().unwrap().1, "again");
    assert_eq!(ask(&l, "audit", "")["adds_up"], true);
}

#[test]
fn staged_payments_keep_full_receipts_and_dont_count_expired_rewards() {
    use crate::ledger::FAIL_ARCHIVE;
    let mut l = run(
        "grant p 10\ndeposit p 100\ndeposit m 500\noffer old.a p 10 m\nclaim old.a m 61\nseason\noffer new.b p 21 m\nclaim new.b m 62\ndispute new.b dan\nclear new.b carl",
    );
    let (watch, _) = l.watch_prefixed_phases("", &["old.a", "new.b", "old.a"], "before");
    for _ in 1..WINDOW {
        add(&mut l, "day").unwrap();
    }
    let before = all(l.places());
    FAIL_ARCHIVE.set(2);
    assert!(l.add(0, "day").unwrap_err().contains("injected archive error"));
    assert_eq!(before, all(l.places()));
    assert_eq!(l.phase_changes(&watch, "failed").unwrap().1.len(), 0);
    assert_eq!(l.usage("p")["paid_jobs"], 0);
    add(&mut l, "day").unwrap();
    assert_eq!(l.phase_changes(&watch, "after").unwrap().1["paid"], [0, 1, 2]);
    drop(l.parts());
    let receipt = l.find("new.b").unwrap();
    assert_eq!(receipt.judged_by, "carl");
    assert_eq!(receipt.disputed_by, "dan");
    assert_eq!(receipt.content, Some(0));
    assert_eq!(receipt.payout(), Some(Purse { free: 0, earned: 21 - fee(21) }));
    assert_eq!(l.find("old.a").unwrap().payout(), Some(Purse::default()));
    assert_eq!(l.usage("p"), json!({"payer":"p","day":WINDOW,"paid_jobs":1,"gross_rewards":21,"last_paid_day":WINDOW}));
    assert_eq!(ask(&l, "audit", "")["adds_up"], true);
}

#[test]
fn appends_over_settled_offers_preserve_old_deadlines_and_proof_orders() {
    for pack in [false, true] {
        let (mut batch, mut each) = (ledger(), ledger());
        for line in [
            "deposit p 100000",
            "deposit m 10000",
            "deposit d 10000",
            "offer old p 20",
            "claim old m",
            "offer drop p 10",
            "offer keep p 10",
            "offer prior p 10",
            "claim prior m",
            "dispute prior d",
        ] {
            add(&mut batch, line).unwrap();
            add(&mut each, line).unwrap();
        }
        drop(batch.parts());
        let put = |a: &mut Ledger, b: &mut Ledger, line: &str| {
            a.add(0, line).unwrap();
            add(b, line).unwrap();
        };
        let proof = sha(b"x");
        for i in 0..2048 {
            let suffix = match i % 3 {
                0 => format!(" sha256-{proof}"),
                1 => format!(" m sha256-{proof}"),
                _ => String::new(),
            };
            put(&mut batch, &mut each, &format!("offer job{i} p 10{suffix}"));
        }
        if pack {
            drop(batch.parts());
        }
        for line in [
            "cancel drop p",
            "prove job0 m 78",
            "reuse job1 m job0",
            "claim job2 m",
            "dispute job2 d",
            "offer late p 10 m",
        ] {
            put(&mut batch, &mut each, line);
        }
        for _ in 0..WINDOW {
            put(&mut batch, &mut each, "day");
        }
        batch.settle();
        for list in
            ["of p", "of m", "mine p", "offers", "proof", "verify m", "work", "for m", "disputes", "in d", "due"]
        {
            assert!(batch.list(list, "").eq(each.list(list, "")), "{pack} {list}");
        }
        assert_eq!(batch.claims(), each.claims());
        assert_eq!(all(batch.places()), all(each.places()));
        assert_eq!(batch.find("old").unwrap().phase, Phase::Paid);
    }
}

#[test]
fn bulk_payment_removes_only_matching_compressed_ids() {
    let prefix = "shared-deadline-market-";
    let mut l = ledger();
    for line in settlement_input(1024, "day", 0).replace(" c", &format!(" {prefix}")).lines() {
        l.add(0, line).unwrap();
    }
    l.settle();
    drop(l.parts());
    for line in ["deposit ann 1000", "offer a ann 10", "offer z ann 10", &format!("offer {prefix}keep ann 10"), "day"] {
        add(&mut l, line).unwrap();
    }
    let ids: Vec<_> = l.list("offers", "").map(|(_, id, _)| id.to_string()).collect();
    assert_eq!(ids, ["a", &format!("{prefix}keep"), "z"]);
    assert_eq!(l.list("of ann", "").count(), 3);
    assert_eq!(l.list("due", "").count(), 0);
    assert_eq!(l.find(&format!("{prefix}0")).unwrap().phase, Phase::Paid);
}

#[test]
fn grouped_proofs_follow_shared_ids_and_new_outliers() {
    let mut l = ledger();
    let proof = format!("sha256-{}", crate::hash(b"x"));
    for i in 0..256 {
        l.add(0, &format!("deposit payer{i} 10000")).unwrap();
    }
    for i in 0..1024 {
        l.add(0, &format!("offer market-2026-shared-{i} payer{} 10 {proof}", i % 256)).unwrap();
    }
    l.settle();
    drop(l.parts());
    for id in ["alpha", "zulu"] {
        add(&mut l, &format!("offer {id} payer0 10 maker {proof}")).unwrap();
    }
    let (indexed, jobs) = l.demand_views("maker");
    assert!(indexed);
    let mut grouped = jobs.collect::<Vec<_>>();
    let mut ranked = l.proof_views("maker", "").map(|(_, _, c)| c).collect::<Vec<_>>();
    assert_eq!(ranked.len(), 1026);
    for rows in [&mut grouped, &mut ranked] {
        rows.sort_by(|a, b| (&a.payer, &a.by).cmp(&(&b.payer, &b.by)));
    }
    assert_eq!(grouped, ranked);
}

#[test]
fn multi_project_settlement_keeps_interleaved_survivors() {
    let mut batch = ledger();
    let mut plain = ledger();
    for l in [&mut batch, &mut plain] {
        l.add(0, "deposit p 1000000").unwrap();
        l.add(0, "deposit m 1000000").unwrap();
    }
    for i in 0..1024 {
        let id = format!("project-{:03}-공동주문-{i:04}", i % 64);
        for line in [format!("offer {id} p 10 m"), format!("claim {id} m")] {
            batch.add(0, &line).unwrap();
            add(&mut plain, &line).unwrap();
        }
    }
    batch.settle();
    drop(batch.parts());
    drop(plain.parts());
    for i in 0..64 {
        for id in [format!("project-{i:03}-공동주문-keep"), format!("project-{i:03}-힣")] {
            let line = format!("offer {id} p 10");
            add(&mut batch, &line).unwrap();
            add(&mut plain, &line).unwrap();
        }
    }
    for _ in 0..WINDOW {
        add(&mut batch, "day").unwrap();
        add(&mut plain, "day").unwrap();
    }
    assert_eq!(batch.list("offers", "").count(), 128);
    assert_eq!(batch.list("due", "").count(), 0);
    for list in ["of p", "mine p", "offers", "work"] {
        assert!(batch.list(list, "").eq(plain.list(list, "")));
    }
    assert_eq!(all(batch.places()), all(plain.places()));
    assert_eq!(ask(&batch, "audit", ""), ask(&plain, "audit", ""));
}

#[test]
fn ranked_deadlines_keep_survivors_and_release_all_paid_ids() {
    for extra in [0, 1, 1100] {
        let mut batch = ledger();
        let mut plain = ledger();
        for l in [&mut batch, &mut plain] {
            l.add(0, "deposit p 1000000").unwrap();
            l.add(0, "deposit m 1000000").unwrap();
        }
        for i in 0..1024 + extra {
            let id = format!("{i:06}-payment-with-long-id");
            let event = format!("offer {id} p 10 m");
            batch.add(0, &event).unwrap();
            add(&mut plain, &event).unwrap();
            if i < 1024 {
                let event = format!("claim {id} m");
                batch.add(0, &event).unwrap();
                add(&mut plain, &event).unwrap();
            }
        }
        batch.settle();
        drop(batch.parts());
        for _ in 0..WINDOW {
            add(&mut batch, "day").unwrap();
            add(&mut plain, "day").unwrap();
        }
        for l in [&mut batch, &mut plain] {
            add(l, "offer after p 10").unwrap();
        }
        assert_eq!(batch.list("offers", "").count(), extra + 1);
        for name in ["of p", "due", "of m", "mine p", "for m", "offers", "work"] {
            assert!(batch.list(name, "").eq(plain.list(name, "")), "{name} {extra}");
        }
        assert_eq!(all(batch.places()), all(plain.places()));
        assert_eq!(ask(&batch, "audit", ""), ask(&plain, "audit", ""));
    }
}

#[test]
fn offer_changes_match_set_differences_through_settlement_and_season() {
    let mut l =
        run("grant eve 50\noffer free eve 20\ndeposit p 5000\ndeposit m 5000\noffer old p 10\noffer assigned p 10 m");
    let proof = crate::hash(b"x");
    add(&mut l, &format!("offer original p 10 sha256-{proof}")).unwrap();
    let ids = |l: &Ledger| l.list("offers", "").map(|(_, id, _)| id).collect::<std::collections::BTreeSet<_>>();
    let mut prior = ids(&l);
    assert!(l.offer_changes(Some("missing"), "a").is_none());
    l.offer_changes(None, "a").unwrap();
    for batch in [
        format!(
            "offer transient p 10\ncancel transient p\nclaim old m\noffer keep p 20\nprove original m 78\noffer copy p 10 sha256-{proof}"
        ),
        "season\nreuse copy m original\ncancel assigned p\noffer new p 5".into(),
        "accept old p\nday".into(),
    ] {
        for line in batch.lines() {
            l.add(0, line).unwrap();
        }
        l.settle();
        assert!(add(&mut l, "cancel keep m").is_err());
        let now = ids(&l);
        assert!(l.offer_changes(Some("wrong"), "b").is_none());
        let delta = l.offer_changes(Some("a"), "b").unwrap();
        assert_eq!(delta, (now.difference(&prior).cloned().collect(), prior.difference(&now).cloned().collect()));
        assert!(l.offer_changes(Some("a"), "b").is_none());
        assert_eq!(l.offer_changes(Some("b"), "a").unwrap(), Default::default());
        prior = now;
    }
}

#[test]
fn overflow_discards_the_whole_offer_watch_and_allows_a_clean_restart() {
    let mut l = run("deposit p 1000000");
    l.offer_changes(None, "a").unwrap();
    for i in 0..1024 {
        l.add(0, &format!("offer a{i} p 10")).unwrap();
    }
    l.settle();
    assert_eq!(l.offer_changes(Some("a"), "b").unwrap().0.len(), 1024);
    for i in 0..1024 {
        l.add(0, &format!("cancel a{i} p")).unwrap();
    }
    l.add(0, "offer b p 10").unwrap();
    l.settle();
    assert!(l.offer_changes(Some("b"), "c").is_none());
    l.offer_changes(None, "c").unwrap();
    add(&mut l, "cancel b p").unwrap();
    assert_eq!(l.offer_changes(Some("c"), "d").unwrap().1.len(), 1);
}

#[test]
fn pooled_and_literal_proofs_survive_reload_cancellation_and_payment() {
    let folder = std::env::temp_dir().join(format!("proof-pool-{}", std::process::id()));
    std::fs::create_dir(&folder).unwrap();
    let path = folder.join("market.deals");
    let cache = folder.join("cache");
    let open = || Store::<Ledger>::with_keys(path.to_str().unwrap(), folder.join("keys")).with_cache(cache.clone());
    let proofs: Vec<_> = (0..65u8).map(|v| format!("sha256-{}", sha(&[v]))).collect();
    let mut data = String::from("deposit p 1000000\noffer manual p 20\n");
    for i in 0..4096 {
        data += &format!("offer job.{i:04} p 20 {}\n", proofs[i % 65]);
    }
    std::fs::write(&path, data).unwrap();
    let verify = |closed: usize| {
        let mut store = open();
        let ledger = store.read().unwrap();
        let all = ledger.claims();
        assert_eq!(all.len(), 4097);
        assert!(ledger.active_claim("manual").unwrap().proof.is_empty());
        for i in 0..4096 {
            let id = format!("job.{i:04}");
            let proof = &proofs[i % 65];
            assert_eq!(all[&id].proof.as_str(), proof);
            assert_eq!(ledger.find(&id).unwrap().proof.as_str(), proof);
            assert_eq!(ledger.active_claim(&id).map(|c| c.proof), (i >= closed).then_some(proof.as_str()));
        }
        assert_eq!(ledger.called("job").count(), 4096);
    };
    verify(0);
    assert!(std::fs::read_dir(&cache).unwrap().flatten().any(|f| f.path().extension().is_some_and(|e| e == "lines")));
    verify(0);
    let mut changes = String::new();
    for i in 0..65 {
        changes +=
            &format!("prove job.{i:04} m {i:02x}\nreuse job.{:04} m job.{i:04}\ncancel job.{:04} p\n", i + 65, i + 130);
    }
    open().add(&changes).unwrap();
    verify(195);
    std::fs::remove_dir_all(&cache).unwrap();
    verify(195);
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn interleaved_deadlines_survive_two_bulk_days_during_replay() {
    use crate::ledger::FAIL_ARCHIVE;
    let (mut batch, mut each) = (ledger(), ledger());
    let mut both = |line: &str| {
        batch.add(0, line).unwrap();
        add(&mut each, line).unwrap();
    };
    both("deposit payer 100000");
    both("deposit maker 300000");
    for group in 0..3 {
        for i in (0..1024).rev() {
            let id = format!("scheduled-report-{i:04}-{group}");
            both(&format!("offer {id} payer 10 maker"));
            if group < 2 {
                both(&format!("claim {id} maker"));
            }
        }
        if group == 0 {
            both("day");
        }
    }
    for _ in 2..WINDOW {
        both("day");
    }
    assert_eq!(batch.day, WINDOW - 1);
    assert_eq!(batch.list("due", "").count(), 2048);
    for left in [1024, 0] {
        drop(batch.parts());
        let before = batch.audited_balances();
        FAIL_ARCHIVE.set(1024);
        assert!(batch.add(0, "day").unwrap_err().contains("injected archive error"));
        assert_eq!(batch.audited_balances(), before);
        batch.add(0, "day").unwrap();
        add(&mut each, "day").unwrap();
        assert_eq!(batch.list("due", "").count(), left);
        assert_eq!(batch.claims(), each.claims());
        assert_eq!(all(batch.places()), all(each.places()));
    }
    batch.settle();
    for list in ["due", "of payer", "mine payer", "for maker", "offers"] {
        assert!(batch.list(list, "").eq(each.list(list, "")), "{list}");
    }
}

#[test]
fn watch_counts_survive_switching_between_positions_and_totals() {
    let mut l = run("deposit ann 1000\ndeposit bob 1000\noffer r-a ann 10 bob\npay ann bob 5 r-old");
    let ids = ["a", "b", "a", "old", "b", "b"];
    let (initial, counts) = l.watch_phase_block("r-", &ids, "first", 1, None).unwrap();
    assert_eq!(json!(counts), json!({"missing":3,"offered":2,"given":1}));
    for line in ["offer r-b ann 10", "claim r-b bob", "claim r-a bob", "dispute r-b dan", "clear r-b carl"] {
        add(&mut l, line).unwrap();
    }
    assert!(l.phase_counts("wrong", "second").is_none());
    let (next, counts) = l.phase_counts(&initial, "second").unwrap();
    assert_eq!(json!(counts), json!({"open":5,"given":1}));
    assert!(l.phase_changes(&initial, "second").is_none());
    assert_eq!(l.phase_counts(&next, "second").unwrap(), (next.clone(), counts));
    add(&mut l, "accept r-a ann").unwrap();
    let (third, changes) = l.phase_changes(&next, "third").unwrap();
    assert_eq!(json!(changes), json!({"paid":[0,2]}));
    assert_eq!(json!(l.phase_counts(&third, "third").unwrap().1), json!({"open":3,"paid":2,"given":1}));
    for _ in 0..WINDOW {
        add(&mut l, "day").unwrap();
    }
    let (last, counts) = l.phase_counts(&third, "last").unwrap();
    assert_eq!(json!(counts), json!({"paid":5,"given":1}));
    assert!(l.phase_changes(&last, "last").unwrap().1.is_empty());
}

#[test]
fn payment_runs_match_individual_credits_across_history_and_product_boundaries() {
    let mut batch = ledger();
    let mut each = ledger();
    for l in [&mut batch, &mut each] {
        for who in ["p", "q", "r", "m", "n"] {
            l.add(0, &format!("grant {who} 111")).unwrap();
            l.add(0, &format!("deposit {who} 1000000")).unwrap();
        }
        for event in ["pay q m 13 prev", "pay r n 19 before", "pay r m 25 old"] {
            l.add(0, event).unwrap();
        }
        for i in 0..1100 {
            let payer = ["p", "q", "r"][i / 37 % 3];
            let maker = if i / 19 % 2 == 0 { "m" } else { "n" };
            let suffix = ["", ".a", ".nested.a", ".b"][i / 13 % 4];
            let id = format!("k{i:04}{suffix}");
            l.add(0, &format!("offer {id} {payer} {} {maker}", 11 + i % 41)).unwrap();
            l.add(0, &format!("claim {id} {maker}")).unwrap();
        }
        l.settle();
        drop(l.parts());
        for _ in 1..WINDOW {
            l.add(0, "day").unwrap();
        }
        l.add(0, "offer keep p 23").unwrap();
    }
    batch.settle();
    let ids = ["k0000", "k0013.a", "k0026.nested.a", "k0000", "keep"];
    let a = batch.watch_prefixed_phases("", &ids, "before").0;
    let b = each.watch_prefixed_phases("", &ids, "before").0;
    add(&mut batch, "day").unwrap();
    add(&mut each, "day").unwrap();
    assert_eq!(batch.phase_changes(&a, "after").unwrap().1, each.phase_changes(&b, "after").unwrap().1);
    assert_eq!(batch.claims(), each.claims());
    assert_eq!(all(batch.places()), all(each.places()));
    assert_eq!(ask(&batch, "audit", ""), ask(&each, "audit", ""));
    for payer in ["p", "q", "r"] {
        assert_eq!(batch.usage(payer), each.usage(payer));
        assert!(batch.bought(payer).eq(each.bought(payer)));
    }
    for maker in ["m", "n"] {
        for product in ["", "a", "b"] {
            assert!(batch.ordered(maker, product).eq(each.ordered(maker, product)));
        }
    }
}

#[test]
fn activity_watch_tracks_paid_receipts_and_net_balances_independently() {
    let mut l = run("deposit m 500\noffer a dan 20 m\nclaim a m");
    let (token, mut rows) = l.watch_activity(&["dan", "unknown", "m", "dan"], "start");
    for line in ["offer b dan 10", "cancel b dan", "deposit other 40"] {
        add(&mut l, line).unwrap();
    }
    assert_eq!(l.activity_changes(&token, "cancel"), Some((token.clone(), vec![])));
    for _ in 0..WINDOW {
        add(&mut l, "day").unwrap();
    }
    assert!(l.activity_changes("wrong", "end").is_none());
    let (next, changes) = l.activity_changes(&token, "end").unwrap();
    assert_eq!(changes.iter().map(|v| v.0).collect::<Vec<_>>(), [0, 2, 3]);
    for (i, row) in changes {
        rows[i] = row;
    }
    assert_eq!(rows[0], (1, 20, Some(WINDOW), 0, 980));
    assert_eq!(rows[2], l.activity("m"));
    assert_eq!(rows[0], rows[3]);
    assert!(l.activity_changes(&token, "end").is_none());
    assert!(l.activity_changes(&next, "end").unwrap().1.is_empty());
    l.watch_activity(&["m"], "end");
    assert!(l.activity_changes(&next, "end").is_none());
}

#[test]
fn activity_watch_expands_reordered_and_repeated_payers_once_per_position() {
    for (block, copies) in [
        (vec![], 1),
        (vec!["하나"], 1000),
        (vec!["z", "가", "a", "가", "나다", "z", "aa", "0"], 125),
        (vec!["xyz1", "abc2", "xyz1", "abc1", "xyz2"], 199),
        (vec!["가나", "가다", "다나", "다나", "가나", "가다", "다나"], 1),
    ] {
        let payers = block.repeat(copies);
        let mut l = ledger();
        for line in ["deposit z 11", "grant 가 10", "deposit abc2 2"] {
            add(&mut l, line).unwrap();
        }
        let (mut token, mut rows) = l.watch_activity(&payers, "start");
        let all = |l: &Ledger| payers.iter().map(|p| l.activity(p)).collect::<Vec<_>>();
        assert_eq!(rows, all(&l));
        for (i, events) in [
            "deposit a 12\ndeposit 가 1\ndeposit 가 2\ndeposit 하나 1\ndeposit xyz1 1\ndeposit 다나 1",
            "season\ndeposit 0 1\ndeposit aa 1\ndeposit 나다 1\ndeposit xyz2 2\ndeposit 가나 2",
            "deposit xyz1 4\ndeposit abc1 1\ndeposit 하나 3\ndeposit 가다 4\ndeposit z 2",
            "deposit absent 10",
        ]
        .iter()
        .enumerate()
        {
            for line in events.lines() {
                add(&mut l, line).unwrap();
            }
            let expected = all(&l);
            let delta =
                expected.iter().enumerate().filter(|(i, v)| rows[*i] != **v).map(|(i, &v)| (i, v)).collect::<Vec<_>>();
            let (next, changes) = l.activity_changes(&token, &i.to_string()).unwrap();
            assert_eq!(changes, delta);
            assert_eq!(next == token, changes.is_empty());
            assert!(l.activity_changes(&next, "again").unwrap().1.is_empty());
            token = next;
            rows = expected;
        }
    }
}

#[test]
fn batch_rule_warning_checks_the_entire_program_before_testing_a_dot() {
    assert_eq!(crate::rules_accept_dot("words <= 3"), Ok(true));
    assert_eq!(crate::rules_accept_dot("starts 보고서"), Ok(false));
    for rules in ["starts hello; bad", "has x\nday", "", &"has 가".repeat(1024)] {
        assert!(crate::rules_accept_dot(rules).is_err());
    }
}

#[test]
fn escrow_commits_mixed_balances_only_after_validation() {
    for saved in [false, true] {
        let mut l = run("grant p 3\ndeposit p 9\ngrant m 11\ndeposit m 29");
        if saved {
            drop(l.parts());
        }
        let (watch, _) = l.watch_activity(&["p", "m"], "start");
        let start = all(l.places());
        l.check("offer job p 10 m").unwrap();
        assert_eq!(all(l.places()), start);
        add(&mut l, "offer job p 10 m").unwrap();
        assert_eq!(has(&l, "p"), (0, 2));
        assert_eq!(l.find("job").unwrap().reward, Purse { free: 3, earned: 7 });
        if saved {
            drop(l.parts());
        }
        let pending = all(l.places());
        assert!(add(&mut l, "claim job m zz").is_err());
        l.check("claim job m").unwrap();
        assert_eq!(all(l.places()), pending);
        assert_eq!(l.find("job").unwrap().phase, Phase::Offered);
        add(&mut l, "claim job m").unwrap();
        assert_eq!(has(&l, "m"), (0, 0));
        assert_eq!(l.find("job").unwrap().bond, Purse { free: 11, earned: 29 });
        assert_eq!(l.activity_changes(&watch, "escrow").unwrap().1, vec![(0, l.activity("p")), (1, l.activity("m"))]);
        assert_eq!(l.places().map(|(_, p)| p.sum()).sum::<u64>(), 1052);
    }
}

#[test]
fn claim_answers_preserve_purse_shapes_and_list_fields() {
    let l = run("grant p 3\ndeposit p 7\ngrant m 40\noffer a p 10 m\nclaim a m");
    let expected = json!({"amount":null,"bond":{"earned":null,"free":40},"by":"m","claim":"a",
        "due_on_day":WINDOW,"payer":"p","phase":"open","reward":{"earned":7,"free":3},"stake":null});
    assert_eq!(ask(&l, "balance", "p")["held"][0], expected);
    let mut detail = expected;
    detail["today"] = json!(0);
    assert_eq!(ask(&l, "claim", "a"), detail);
    let mut read = l.claim_views();
    assert_eq!(json!(read("a").unwrap().answer("a", Some(0))), detail);
}

#[test]
fn phase_labels_match_full_claims_after_reopen_and_append() {
    let dir = std::env::temp_dir().join(format!("phase-labels-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let path = dir.join("market.deals");
    let open = || Store::<Ledger>::with_keys(path.to_str().unwrap(), dir.join("keys")).with_cache(dir.join("cache"));
    let mut input = String::from("deposit p 500000\ndeposit m 500000\njudge j\njudge k\n");
    for i in 0..4200 {
        input += &format!("offer 작업{i} p 5 m\nclaim 작업{i} m\naccept 작업{i} p\n");
    }
    input +=
        "pay p m 10 gift\noffer a p 10\noffer b p 10 m\nclaim b m\ndispute b p\nrefute b j\noffer c p 10\ncancel c p\n";
    std::fs::write(&path, input).unwrap();
    let check = |l: &Ledger, expected: [&str; 2]| {
        let mut read = l.phase_labels();
        for (id, label) in
            [("a", expected[0]), ("b", expected[1]), ("c", "cancelled"), ("gift", "given"), ("작업0", "paid")]
        {
            assert_eq!(read(id), Some(label));
        }
        for id in ["작업4199", "작업4198", "b", "작업0", "작업1", "missing", "작업2", "a", "a", "c", "b", "gift"]
        {
            assert_eq!(read(id), l.find(id).map(|c| c.phase_name()));
        }
    };
    check(open().read().unwrap(), ["offered", "doubted"]);
    let mut reader = open();
    check(reader.read().unwrap(), ["offered", "doubted"]);
    use std::io::Write;
    writeln!(std::fs::OpenOptions::new().append(true).open(&path).unwrap(), "claim a m\nrefute b k").unwrap();
    check(reader.read().unwrap(), ["open", "refuted"]);
    check(open().read().unwrap(), ["open", "refuted"]);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn similar_names_keep_priority_unicode_boundaries_and_live_balances() {
    for (name, choices) in [
        ("Abc0d", &["abc0d", "ABC0D", "bAc0d", "aAbc0d", "Abcod", "AbcOd"][..]),
        ("a한글0b", &["a글한0b", "a한글ob", "a한글Ob", "a한글0ba"]),
        ("가나다라마", &["가나다마라", "가나다라", "가나다라a", "가나다라마-"]),
        ("straße", &["STRASSE"]),
    ] {
        let mut ledger = run("");
        assert_eq!(ledger.like(name), None);
        for &expected in choices.iter().rev() {
            add(&mut ledger, &format!("judge {expected}")).unwrap();
            assert_eq!(ledger.like(name).as_deref(), Some(expected), "{name}");
        }
    }
    let mut ledger = run("deposit seller 10");
    assert_eq!(ledger.like("sel1er").as_deref(), Some("seller"));
    add(&mut ledger, "withdraw seller 10").unwrap();
    assert_eq!(ledger.like("sel1er"), None);
    let full = "a".repeat(lines::events::NAME);
    add(&mut ledger, &format!("judge {}", full.to_uppercase())).unwrap();
    assert_eq!(ledger.like(&full), Some(full.to_uppercase()));
    assert_eq!(ledger.like(&(full + "a")), None);
}

#[test]
fn a_handover_is_checked_against_lines_kept_elsewhere() {
    let folder = std::env::temp_dir().join(format!("deals-handover-{}", std::process::id()));
    std::fs::create_dir(&folder).unwrap();
    let made = std::cell::Cell::new(0);
    let open = |text: &str| {
        let file = folder.join(format!("{}.deals", made.replace(made.get() + 1)));
        std::fs::write(&file, text).unwrap();
        Store::<Ledger>::with_keys(file.to_str().unwrap(), folder.join("keys"))
    };
    let judge = hex(b"has x");
    let proof = format!("check-{}", sha(b"has x"));
    let text = format!(
        "judge carl\ndeposit dan 100\ndeposit ann 500\ndeposit bob 500\ncheck {judge}\noffer a ann 20 {proof}\nprove a bob 78\noffer b ann 21\nclaim b bob\ndispute b dan\nclear b carl\npay ann bob 40 rent\noffer c ann 10\nclaim c bob\noffer d ann 10\ncancel d ann\n"
    );
    let days = "day\n".repeat(WINDOW as usize);
    let mut before = open(&format!("{text}{days}"));
    let kept = TOOL.ask(&mut before, "settled", "").unwrap();
    let some = TOOL.ask(&mut before, "settled", "a rent").unwrap();
    assert!(kept.contains("maker=bob phase=paid offered=0 day=7 amount=21 paid=19 fee=2 judge=carl"), "{kept}");
    assert!(kept.contains("phase=given offered=0 day=0 amount=40 paid=38 fee=2") && kept.contains(&proof));
    assert_eq!((kept.lines().count(), some.lines().count()), (6, 3));
    let check = |store: &mut Store<Ledger>, kept: &str| {
        let error = TOOL.data(store, "handover", kept).err().unwrap_or_default();
        let known: lines::Value = error.parse().unwrap_or_default();
        let found =
            known["found"].as_array().map(|all| all.iter().filter_map(lines::Value::as_str).collect::<Vec<_>>());
        found.map_or(error, |found| found.join("\n"))
    };
    let mut later = open(&format!("{text}{days}offer later ann 5\noffer e ann 5\ncancel e ann\n"));
    let answered = TOOL.data(&mut before, "settled", "").unwrap();
    for kept in [&kept, &some, &answered] {
        assert_eq!(check(&mut later, kept), "", "what came later is no omission");
    }
    let line = |id: &str| kept.lines().find(|line| line.starts_with(&format!("{id} "))).unwrap();
    let mut wrong = |from: &str, to: &str| {
        assert!(kept.contains(from), "{from}");
        check(&mut later, &kept.replacen(from, to, 1))
    };
    assert_eq!(wrong(line("b"), ""), "omitted b");
    assert_eq!(wrong(line("b"), line("a")), "twice a\nomitted b");
    assert_eq!(wrong("rent ", "other "), "missing other\nomitted rent");
    assert_eq!(wrong("maker=bob", "maker=eve"), "different a maker=bob");
    for (id, field) in [
        ("a", format!("proof={proof}")),
        ("a", "content=".to_owned() + line("a").rsplit('=').next().unwrap()),
        ("b", "judge=carl".into()),
        ("b", "amount=21".into()),
        ("b", "paid=19".into()),
        ("b", "fee=2".into()),
        ("b", "payer=ann".into()),
        ("b", "offered=0".into()),
        ("b", "day=7".into()),
        ("d", "phase=cancelled".into()),
    ] {
        let changed = line(id).replace(&field, &format!("{field}0"));
        assert_eq!(wrong(line(id), &changed), format!("different {id} {field}"));
    }
    for (kept, why) in [("", "no_argument"), (line("a"), "unverifiable"), ("ledger=0 bytes=x", "x")] {
        assert!(check(&mut later, kept).contains(why), "{kept}");
    }
    let early = check(&mut open(&text), &kept);
    assert_eq!(early, format!("short ledger bytes={}\nunsettled b\nunsettled c", text.len()));
    let twin = text.replacen("deposit dan 100", "deposit dan 101", 1);
    let other = check(&mut open(&format!("{twin}{days}")), &kept);
    assert!(other.starts_with("other ledger=") && !other.contains('\n'), "same names and terms, other deal: {other}");
    std::fs::remove_dir_all(folder).unwrap();
}

#[test]
fn checking_a_handover_changes_nothing() {
    let mut ledger = run("deposit ann 100\noffer a ann 9 bob\ncancel a ann\noffer b ann 9");
    let before = saved(&mut ledger);
    let kept = ask(&ledger, "settled", "");
    ask(&ledger, "handover", kept.as_str().unwrap());
    let handover = TOOL.questions.iter().find(|question| question.name == "handover").unwrap().answer;
    assert!(handover(&ledger, "ledger=0 bytes=0 finished=1\nb").is_err());
    assert!(before == saved(&mut ledger));
}

fn batch_input(n: usize, event: &str, share: usize) -> String {
    let long = "a".repeat(40);
    let mut text = format!("deposit ann {0}\ndeposit {long} {0}\ndeposit bob {0}\n", 40 * n + 1);
    if event == "season" {
        text += &format!("grant ann {}\n", 10 * n + 1);
    }
    let proof = sha(b"content");
    for i in 0..n {
        let marked = i % 100 < share;
        if event == "day" {
            let payer = if marked { &long } else { "ann" };
            text += &format!("offer c{i} {payer} 10 bob\nclaim c{i} bob\n");
        } else if marked {
            text += &format!("offer c{i} ann 10 bob sha256-{proof}\n");
        } else {
            text += &format!("offer c{i} ann 10 bob\n");
        }
    }
    if event == "day" {
        text += &"day\n".repeat(WINDOW as usize - 1);
    }
    text
}

#[test]
#[ignore = "a measurement"]
fn batch_settlement_cost() {
    let cases: Vec<String> = ["day", "season"]
        .into_iter()
        .flat_map(|event| [0, 1, 10_000, 100_000].map(move |n| (event, n)))
        .flat_map(|(event, n)| [0, 10, 100].map(move |share| format!("{event}.{n}.{share}")))
        .collect();
    crate::weigh::alone("tests::batch_settlement_cost", &cases, |case| {
        use crate::ledger::FAIL_ARCHIVE;
        use crate::weigh::{cost, heap, peak};
        let words: Vec<&str> = case.split('.').collect();
        let (event, n, share): (_, usize, usize) = (words[0], words[1].parse().unwrap(), words[2].parse().unwrap());
        let text = batch_input(n, event, share);
        let built = || {
            let mut market = ledger();
            text.lines().for_each(|line| market.add(0, line).unwrap_or_else(|e| panic!("{line}: {e}")));
            market.settle();
            market
        };
        let mut market = built();
        let before = peak();
        let mut row = Vec::with_capacity(8);
        let ((), [_, _, allocations]) =
            heap(|| cost(&mut row, ["settle", "settle.work"], || market.add(0, event).unwrap()));
        let after = peak();
        market.settle();
        let done = saved(&mut market);
        if n > 0 {
            let mut failed = built();
            let untouched = saved(&mut failed);
            FAIL_ARCHIVE.set(n);
            assert!(failed.add(0, event).is_err());
            assert_eq!(saved(&mut failed), untouched);
            add(&mut failed, event).unwrap();
            assert_eq!(saved(&mut failed), done);
        }
        let folder = std::env::temp_dir().join(format!("deals-batch-{}", std::process::id()));
        std::fs::create_dir(&folder).unwrap();
        let file = folder.join("market.deals").display().to_string();
        std::fs::write(&file, &text).unwrap();
        let open = || Store::<Ledger>::with_keys(&file, folder.join("keys")).with_cache(folder.join("cache"));
        let mut writer = open();
        writer.add(event).unwrap();
        let same = |left: &Ledger| {
            assert_eq!(all(left.places()), all(market.places()));
            assert_eq!(ask(left, "audit", ""), ask(&market, "audit", ""));
            assert!(left.finished().eq(market.finished()));
        };
        same(writer.read().unwrap());
        same(open().read().unwrap());
        std::fs::remove_dir_all(folder).unwrap();
        let digest = u64::from_str_radix(&sha(&done.1)[..12], 16).unwrap();
        row.extend([
            ("allocations", allocations as f64, "allocations"),
            ("rss", after, "MB"),
            ("rss.added", after - before, "MB"),
            ("saved", digest as f64, "digest"),
        ]);
        row
    });
}
