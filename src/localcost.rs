use lines::{Document, Store};

use crate::ledger::Ledger;
use crate::local::{Checkpoint, Holder, Step};
use crate::localtests::{Nobody, TEXT_RULES};
use crate::tests::{hex, ledger, sha};
use crate::tree::Key;
use crate::weigh::{Row, alone, heap, us};

/// Every kind of step once, on top of all the orders. What comes before a step so that it can happen has no name.
fn steps() -> Vec<(&'static str, Step)> {
    let proof = format!("sha256-{}", sha(b"1"));
    let line = |name, line: String| (name, Step::Line(line));
    let mut steps = vec![
        line("grant", "grant p1 100".into()),
        line("deposit", "deposit p1 9000 d0".into()),
        line("withdraw", "withdraw p1 10 d1".into()),
        line("pay", "pay p1 p2 50 d2".into()),
        line("judge", "judge p3".into()),
        line("offer", "offer x0 p1 50".into()),
        line("cancel", "cancel x0 p1".into()),
        line("check", format!("check {}", hex(TEXT_RULES.as_bytes()))),
        line("", "offer x1 p1 50 p2".into()),
        line("claim", "claim x1 p2 31".into()),
        line("dispute", "dispute x1 p1".into()),
        line("clear", "clear x1 j0".into()),
        line("accept", "accept x1 p1".into()),
        line("", "offer x2 p1 50 p2\nclaim x2 p2\ndispute x2 p1".into()),
        line("refute", "refute x2 j0".into()),
        line("refute.last", "refute x2 j1".into()),
        line("", format!("offer x3 p1 50 {proof}\noffer x4 p1 50 {proof}\noffer x5 p1 50 {proof}")),
        line("prove", "prove x3 p2 31".into()),
        line("reuse", "reuse x4 p2 x3".into()),
        line("join", String::new()),
        line("reserve", "reserve f p2 r".into()),
        ("assign", Step::Assign("x5".into())),
        line("", "offer x6 p1 50 p2\nclaim x6 p2".into()),
        line("", "day\nday\nday\nday\nday\nday".into()),
        line("day", "day".into()),
        ("settle", Step::Settle("x6".into())),
        line("", "grant p4 100".into()),
        line("season", "season".into()),
    ];
    steps.push(("expire", Step::Expire(Key::Person("p4".into()))));
    steps
}

/// Five orders of six are still offered, and the others were paid. A tenth as many people as orders.
fn orders(n: usize) -> String {
    let people = n / 10;
    let mut text: String = (0..people).map(|i| format!("deposit p{i} 9000\n")).collect();
    text += "judge j0\njudge j1\njudge j2\n";
    for i in 0..n {
        let (payer, maker) = (i % people, (i + 1) % people);
        text += &format!("offer c{i} p{payer} 20 p{maker}\n");
        if i % 6 == 0 {
            text += &format!("claim c{i} p{maker}\naccept c{i} p{payer}\n");
        }
    }
    text
}

fn middle(mut times: Vec<f64>) -> f64 {
    times.sort_by(f64::total_cmp);
    times[times.len() / 2]
}

#[test]
#[ignore = "a measurement"]
fn local_cost() {
    let sizes = std::env::var("DEALS_LOCAL_ORDERS").unwrap_or_else(|_| "1000 10000 100000".into());
    let cases: Vec<String> = sizes.split(' ').map(String::from).collect();
    alone("localcost::local_cost", &cases, |case| {
        let text = orders(case.parse().unwrap());
        let folder = std::env::temp_dir().join(format!("deals-local-{}", std::process::id()));
        std::fs::create_dir(&folder).unwrap();
        let file = folder.join("market.deals").display().to_string();
        std::fs::write(&file, &text).unwrap();
        let mut store = Store::<Ledger>::with_keys(&file, folder.join("keys"));
        // Without anything that an earlier reader kept.
        let read = us(|| _ = store.read().unwrap());
        std::fs::remove_dir_all(&folder).unwrap();
        let mut whole = ledger();
        for line in text.lines() {
            whole.add(0, line).unwrap();
            whole.settle();
        }
        let mut holder = Holder::default();
        let (_, [held, ..]) = heap(|| holder = Holder::of(&whole, &text, &Nobody).unwrap());
        let build = us(|| _ = Holder::of(&whole, &text, &Nobody).unwrap());
        let mut row: Vec<Row> = vec![
            ("read", read, "us"),
            ("holder.build", build, "us"),
            ("holder.held", held as f64, "B"),
            ("checkpoint.bytes", holder.checkpoint().bytes().len() as f64, "B"),
        ];
        let (mut checks, mut makes, mut largest) = (Vec::new(), Vec::new(), 0);
        let mut take = |holder: &mut Holder, name: &'static str, step: &Step| {
            let before: Checkpoint = holder.checkpoint().clone();
            let mut witness = Vec::new();
            let make = us(|| witness = holder.step(step, &Nobody).unwrap_or_else(|why| panic!("{step:?}: {why:?}")));
            if name.is_empty() {
                return;
            }
            let check = middle((0..101).map(|_| us(|| _ = before.check(step, &witness, &Nobody).unwrap())).collect());
            row.push((format!("{name}.bytes").leak(), witness.len() as f64, "B"));
            row.push((format!("{name}.check").leak(), check, "us"));
            largest = largest.max(witness.len());
            checks.push(check);
            makes.push(make);
        };
        for (name, step) in steps() {
            let Step::Line(lines) = &step else {
                take(&mut holder, name, &step);
                continue;
            };
            let day = holder.checkpoint().day;
            let earned = "join x5 p1 f 9 CLOSES DUE 50";
            let join = earned.replace("CLOSES", &(day + 90).to_string()).replace("DUE", &(day + 99).to_string());
            for line in if name == "join" { &join } else { lines }.lines() {
                take(&mut holder, name, &Step::Line(line.into()));
            }
        }
        row.extend([
            ("all.check", middle(checks), "us"),
            ("all.make", middle(makes), "us"),
            ("all.largest", largest as f64, "B"),
        ]);
        row
    });
}
