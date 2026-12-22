use lines::Document;
use lines::dice::{Dice, rounds};
use wasmi::{Engine, Module};

use crate::check::{accepts, compile, engine, judge, load, store};
use crate::ledger::Ledger;
use crate::rules::CHECK_STEPS;
use crate::tests::{RIGHT, ROOT, hex, saved, sha};
use crate::weigh::{alone, heap, peak, us};

#[derive(Clone, Copy, PartialEq)]
enum Way {
    Fresh,
    Engine,
    Module,
}

struct Session {
    way: Way,
    engine: Engine,
    last: Option<(Vec<u8>, Module)>,
    compiled: u64,
}

impl Session {
    fn new(way: Way) -> Self {
        Self { way, engine: engine(), last: None, compiled: 0 }
    }

    fn verdict(&mut self, program: &[u8], content: &[u8]) -> (Result<bool, String>, u64) {
        if self.way == Way::Fresh {
            self.engine = engine();
        }
        if self.way != Way::Module || self.last.as_ref().is_none_or(|(known, _)| known != program) {
            self.compiled += 1;
            match compile(&self.engine, program) {
                Ok(module) => self.last = Some((program.to_vec(), module)),
                Err(error) => return (Err(error), CHECK_STEPS),
            }
        }
        let mut store = store(&self.engine).unwrap();
        let verdict = judge(&mut store, &self.last.as_ref().unwrap().1, Some(content));
        (verdict, store.get_fuel().unwrap())
    }
}

fn wasm(body: &str) -> Vec<u8> {
    wat::parse_str(format!("(module {body})")).unwrap()
}

fn check(body: &str) -> String {
    format!(
        r#"(memory (export "memory") 1) (func (export "check") (param i32 i32) (result i32) (local $i i32) {body})"#
    )
}

fn turns(n: u64) -> String {
    check(&format!(
        "(loop $l (local.set $i (i32.add (local.get $i) (i32.const 1))) (br_if $l (i32.lt_u (local.get $i) (i32.const {n})))) (i32.const 1)"
    ))
}

fn summing(n: usize) -> Vec<u8> {
    wasm(&check(&format!(
        "(if (local.get 1) (then (loop $l (local.set $i (i32.add (local.get $i) (i32.load8_u (local.get 0))))
        (local.set 0 (i32.add (local.get 0) (i32.const 1)))
        (br_if $l (local.tee 1 (i32.sub (local.get 1) (i32.const 1)))))))
        (i32.ne (local.get $i) (i32.const {}))",
        1_000_000_000 + n
    )))
}

fn rolled(dice: &mut Dice) -> (String, Vec<u8>) {
    let n = dice.roll(4);
    let program = match dice.roll(11) {
        0 => check(&format!("(i32.const {n})")),
        1 => check("(i32.load8_u (local.get 0))"),
        2 => format!(
            "{} (func $s (i32.store (i32.const 0) (i32.const {n}))) (start $s)",
            check("(i32.load (i32.const 0))")
        ),
        3 => check(
            "(if (i32.load (i32.const 0)) (then (return (i32.const 0)))) (i32.store (i32.const 0) (i32.const 1)) (i32.const 1)",
        ),
        4 => turns(1 + dice.roll(5000)),
        5 => check("(loop (br 0)) (i32.const 1)"),
        6 => check("unreachable"),
        7 => check(&format!("(i32.ne (memory.grow (i32.const {})) (i32.const -1))", 60 + n)),
        8 => format!("{} (func $s unreachable) (start $s)", check("(i32.const 1)")),
        _ => ROOT.into(),
    };
    let content = match dice.roll(if program == ROOT { 7 } else { 2 }) {
        0 => (0..dice.roll(5)).map(|_| dice.roll(3) as u8).collect(),
        1 => vec![1; [1, 64, 4096][dice.roll(3) as usize]],
        2 => wasm(r#"(func (export "walk"))"#),
        3 => wasm(r#"(func (export "run") (param i64) (result i64) (loop (br 0)) (i64.const 1))"#),
        4 => wasm(r#"(func (export "run") (param i64) (result i64) (i64.const 1000))"#),
        5 => wasm(RIGHT)[..40].to_vec(),
        _ => wasm(RIGHT),
    };
    (program, content)
}

#[test]
fn verdicts_and_ledgers_are_the_same_with_a_reused_engine_but_a_reused_module_spends_less() {
    let [yes, no, error, cheaper] = rounds(200, |_, dice| {
        let mut counts = [0; 4];
        let mut ways = [Way::Fresh, Way::Engine, Way::Module].map(Session::new);
        let mut pool: Vec<_> = (0..3).map(|_| rolled(dice)).collect();
        let (mut asked, mut told) = (Ledger::default(), Ledger::default());
        let mut order = Vec::new();
        for l in [&mut asked, &mut told] {
            l.add(0, "deposit ann 1000").unwrap();
        }
        for step in 0..24 {
            if dice.roll(4) == 0 {
                pool[dice.roll(3) as usize] = rolled(dice);
            }
            let (body, content) = pool[dice.roll(3) as usize].clone();
            let mut program = wasm(&body);
            if dice.roll(12) == 0 {
                program.truncate(program.len() - 3);
            }
            order.push(format!("{body} {} {}", program.len(), hex(&content)));
            let [fresh, engine, module] = ways.each_mut().map(|way| way.verdict(&program, &content));
            let said = || format!("step {step} of {order:#?}");
            assert_eq!(accepts(&program, &content), fresh.0, "{}", said());
            assert_eq!(engine, fresh, "{}", said());
            assert_eq!(module.0, fresh.0, "{}", said());
            assert!(module.1 >= fresh.1, "{}", said());
            counts[match fresh.0 {
                Ok(true) => 0,
                Ok(false) => 1,
                Err(_) => 2,
            }] += 1;
            counts[3] += u64::from(module.1 > fresh.1);
            let name = format!("check-{}", sha(&program));
            for (l, passes) in [(&mut asked, true), (&mut told, engine.0 == Ok(true))] {
                if l.add(0, &format!("check {}", hex(&program))).is_ok() {
                    l.add(0, &format!("offer o{step} ann 5 {name}")).unwrap();
                    let proved = passes && l.add(0, &format!("prove o{step} bob {}", hex(&content))).is_ok();
                    assert_eq!(proved, fresh.0 == Ok(true) && !content.is_empty(), "{}", said());
                }
            }
            assert!(saved(&mut asked) == saved(&mut told), "{}", said());
        }
        counts
    });
    assert!(yes > 500 && no > 500 && error > 500 && cheaper > 200, "{yes} {no} {error} {cheaper}");
}

#[test]
fn a_reused_module_would_accept_what_runs_out_of_fuel_alone() {
    let fresh = |n| Session::new(Way::Fresh).verdict(&wasm(&turns(n)), b"").0;
    let (mut most, mut over) = (1, CHECK_STEPS);
    while over - most > 1 {
        let n = (most + over) / 2;
        *if fresh(n) == Ok(true) { &mut most } else { &mut over } = n;
    }
    let program = wasm(&turns(over));
    let twice = |way| {
        let mut session = Session::new(way);
        [0; 2].map(|_| session.verdict(&program, b"").0.is_ok())
    };
    assert_eq!(twice(Way::Fresh), [false; 2]);
    assert_eq!(twice(Way::Engine), [false; 2]);
    assert_eq!(twice(Way::Module), [false, true]);
}

#[test]
fn a_reused_engine_keeps_the_code_of_every_program() {
    let programs: Vec<_> = (0..400).map(summing).collect();
    let mut session = Session::new(Way::Engine);
    let mut run = |programs: &[Vec<u8>]| heap(|| programs.iter().for_each(|p| _ = session.verdict(p, b"x"))).1[0];
    run(&programs[..200]);
    assert!(run(&programs[200..]) > 200 * 100);
    let mut session = Session::new(Way::Fresh);
    let mut run = |programs: &[Vec<u8>]| heap(|| programs.iter().for_each(|p| _ = session.verdict(p, b"x"))).1[0];
    run(&programs[..200]);
    assert!(run(&programs[200..]).abs() < 4096);
}

fn middle(mut times: Vec<f64>, part: usize) -> f64 {
    times.sort_by(f64::total_cmp);
    times[times.len() * part / 100]
}

#[test]
#[ignore = "a measurement"]
fn verdict_phases() {
    let right = wasm(RIGHT);
    let cases = [("sum", summing(1), &[1; 64][..]), ("code", wasm(ROOT), &right[..])];
    alone("verdicts::verdict_phases", &cases.each_ref().map(|c| c.0.to_string()), |case| {
        let (_, program, content) = cases.iter().find(|c| c.0 == case).unwrap();
        let mut times: [Vec<f64>; 7] = Default::default();
        for _ in 0..10_000 {
            let (mut engine_, mut module, mut store_, mut ready) = (None, None, None, None);
            times[0].push(us(|| engine_ = Some(engine())));
            let engine = engine_.as_ref().unwrap();
            times[1].push(us(|| module = Some(compile(engine, program).unwrap())));
            times[2].push(us(|| _ = compile(engine, content)));
            times[3].push(us(|| store_ = Some(store(engine).unwrap())));
            let store = store_.as_mut().unwrap();
            times[4].push(us(|| ready = load(store, module.as_ref().unwrap(), Some(content)).unwrap()));
            let (check, content_) = ready.unwrap();
            times[5].push(us(|| assert_eq!(check.call(store, content_).unwrap(), 1)));
            times[6].push(us(|| assert_eq!(accepts(program, content), Ok(true))));
        }
        ["engine", "compile", "compile.content", "store", "load", "call", "whole"]
            .into_iter()
            .zip(times)
            .map(|(name, times)| (name, middle(times, 50), "us"))
            .collect()
    });
}

#[test]
#[ignore = "a measurement"]
fn verdict_reuse() {
    const COUNT: usize = 10_000;
    let mut cases = Vec::new();
    for way in ["fresh", "engine", "module"] {
        for (repeat, bytes) in
            [(0, 64), (50, 64), (99, 64), (0, 0), (50, 0), (99, 0), (0, 4096), (50, 4096), (99, 4096)]
        {
            cases.push(format!("{way}.{repeat}.{bytes}.valid"));
        }
        cases.push(format!("{way}.99.64.error"));
    }
    alone("verdicts::verdict_reuse", &cases, |case| {
        let [way, repeat, bytes, kind] = case.split('.').collect::<Vec<_>>()[..] else { panic!() };
        let (repeat, bytes): (u64, usize) = (repeat.parse().unwrap(), bytes.parse().unwrap());
        let mut dice = Dice(7);
        let mut programs = Vec::new();
        let picks: Vec<_> = (0..COUNT)
            .map(|i| {
                if i == 0 || dice.roll(100) >= repeat {
                    let trap = format!("(drop (i32.const {i})) unreachable");
                    programs.push(if kind == "error" { wasm(&check(&trap)) } else { summing(i) });
                }
                programs.len() - 1
            })
            .collect();
        let content = vec![1; bytes];
        let way = [Way::Fresh, Way::Engine, Way::Module]
            [["fresh", "engine", "module"].iter().position(|w| *w == way).unwrap()];
        let before = peak();
        let mut times = Vec::with_capacity(COUNT);
        let (session, held) = heap(|| {
            let mut session = Session::new(way);
            for &pick in &picks {
                times.push(us(|| assert_eq!(session.verdict(&programs[pick], &content).0.is_ok(), kind == "valid")));
            }
            session
        });
        let mut row = vec![("p50", middle(times.clone(), 50), "us"), ("all", times.iter().sum::<f64>() / 1000.0, "ms")];
        if bytes == 64 {
            row.extend([
                ("first", times[0], "us"),
                ("p95", middle(times, 95), "us"),
                ("compiled", session.compiled as f64, "modules"),
                ("rss.added", peak() - before, "MB"),
                ("held", held[0] as f64 / 1024.0, "KB"),
            ]);
        }
        row
    });
}
