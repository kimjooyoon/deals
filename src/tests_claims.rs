use super::*;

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
