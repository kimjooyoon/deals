use super::{InputChecks, InputState::*, Ledger};
use lines::{Document, Text};

fn load(text: &str) -> Ledger {
    let mut ledger = Ledger::new(Text::Memory(text.into()));
    let mut at = 0;
    for line in text.lines() {
        ledger.add(at, line).unwrap();
        ledger.settle();
        at += line.len() as u64 + 1;
    }
    ledger
}

fn judged(data: &[u8]) -> Ledger {
    let data = lines::to_hex(data);
    load(&format!(
        "deposit ann 100\ndeposit cat 100\ncheck 6861732078\noffer p ann 10 cat\nclaim p cat {data}\naccept p ann\n"
    ))
}

#[test]
fn recheck_requires_authority_and_work_on_the_original_bytes() {
    let rule = format!("check-{}", crate::hash(b"has x"));
    for size in [1, 64, 1024, 4096] {
        let hash = format!("sha256-{}", crate::hash(&vec![b'x'; size]));
        for (byte, expected) in [(b'x', Matched), (b'y', Mismatch)] {
            let ledger = judged(&vec![byte; size]);
            for request in [&hash, &rule] {
                let mut short = InputChecks::new(&ledger, size as u64 - 1);
                assert_eq!(short.decide("p", request, true), Pending);
                let mut full = InputChecks::new(&ledger, size as u64);
                assert_eq!(full.decide("p", request, false), Pending);
                assert_eq!(full.reads(), 0);
                assert_eq!(full.decide("p", request, true), expected);
                assert_eq!(full.decide("p", request, true), expected);
                assert_eq!(full.decide("p", request, false), Pending);
                assert_eq!(full.reads(), 1);
            }
        }
    }
    let ledger = judged(&[0xff]);
    let mut checks = InputChecks::new(&ledger, 3);
    assert_eq!(ledger.content("p").unwrap(), "ff");
    assert_eq!(checks.decide("p", &format!("sha256-{}", crate::hash(b"ff")), true), Mismatch);
    assert_eq!(checks.decide("p", &format!("sha256-{}", crate::hash(&[0xff])), true), Matched);
    assert_eq!(checks.decide("p", &rule, true), Pending);
    assert_eq!(checks.decide("p", &format!("check-{}", crate::hash(b"absent")), true), Pending);
}

#[test]
fn a_paid_proof_is_not_a_grant_for_another_predicate() {
    let hash = format!("sha256-{}", crate::hash(b"x"));
    let rule = format!("check-{}", crate::hash(b"has x"));
    let ledger = load(&format!(
        "deposit ann 5000\ncheck 6861732078\noffer a ann 10 cat {hash}\nprove a cat 78\noffer waiting ann 10 cat {hash}\noffer b ann 10 cat {hash}\nreuse b cat a\n"
    ));
    let mut checks = InputChecks::new(&ledger, 1);
    for id in ["a", "b"] {
        assert_eq!(checks.decide(id, &hash, false), Paid);
    }
    assert_eq!(checks.decide("waiting", &hash, true), Pending);
    assert_eq!(checks.decide("absent", &hash, true), Pending);
    assert_eq!(checks.reads(), 0);
    assert_eq!(checks.decide("a", &rule, true), Matched);
    assert_eq!(checks.decide("b", &rule, false), Pending);
    assert_eq!(checks.decide("b", &rule, true), Matched);
    assert_eq!(checks.reads(), 1);
}

#[test]
fn paid_aliases_share_one_body_check_per_condition_and_never_share_authority() {
    let hash = format!("sha256-{}", crate::hash(b"x"));
    let ok = format!("check-{}", crate::hash(b"has x"));
    let wrong = format!("check-{}", crate::hash(b"has y"));
    for count in [1, 64, 256] {
        let mut text = format!(
            "deposit ann 5000\ncheck 6861732078\ncheck 6861732079\noffer src ann 10 cat {hash}\nprove src cat 78\n"
        );
        for i in 0..count {
            text.push_str(&format!("offer p{i} ann 10 cat {hash}\nreuse p{i} cat src\n"));
        }
        let ledger = load(&text);
        let mut checks = InputChecks::new(&ledger, 2);
        for i in 0..count {
            let id = format!("p{i}");
            assert_eq!(checks.decide(&id, &hash, false), Paid);
            assert_eq!(checks.decide(&id, &ok, false), Pending);
            assert_eq!(checks.decide(&id, &ok, true), Matched);
            assert_eq!(checks.decide(&id, &wrong, true), Mismatch);
        }
        assert_eq!(checks.reads(), 2);
    }
}

#[test]
fn original_bytes_round_trip_by_order_without_display_aliases() {
    let read = crate::TOOL.questions.iter().find(|q| q.name == "read_bytes").unwrap().answer;
    let verify = |data: &[u8]| {
        let ledger = judged(data);
        assert_eq!(ledger.original_bytes("p").unwrap(), data);
        let value = read(&ledger, "p").unwrap();
        if let Ok(text) = std::str::from_utf8(data) {
            assert_eq!(value, text);
        } else {
            assert_eq!(value, lines::json!({"hex":lines::to_hex(data)}));
        }
        assert!(read(&ledger, "0").is_err());
    };
    for byte in 0..=255 {
        verify(&[byte]);
        if byte >= 128 {
            verify(format!("{byte:02x}").as_bytes());
        }
    }
    for size in [1, 2047, 2048, 2049, 4095, 4096] {
        for byte in [b'f', 0xff] {
            let data = vec![byte; size];
            verify(&data);
            let ledger = judged(&data);
            let proof = format!("sha256-{}", crate::hash(&data));
            let mut checks = InputChecks::new(&ledger, size as u64);
            assert_eq!(checks.decide("p", &proof, true), Matched);
            assert_eq!(checks.reads(), 1);
        }
    }
    let proof = format!("sha256-{}", crate::hash(&[255]));
    let ledger = load(&format!(
        "deposit p 100\noffer a p 10 {proof}\nprove a m FF\noffer b p 10 {proof}\nreuse b m a\noffer c p 10 {proof}\n"
    ));
    assert_eq!(ledger.content("b").unwrap(), "FF");
    assert_eq!(read(&ledger, "b").unwrap(), lines::json!({"hex":"ff"}));
    assert!(read(&ledger, "c").is_err());
    let mut checks = InputChecks::new(&ledger, 0);
    assert_eq!(checks.decide("b", &proof, false), Paid);
    assert_eq!(checks.reads(), 0);
}

#[test]
fn draft_and_reuse_share_one_rule_budget() {
    let rule = format!("check-{}", crate::hash(b"has x"));
    let ledger = judged(b"xx");
    for before in [true, false] {
        let work = crate::Work::new(3);
        let mut draft = ledger.draft_within("xx", Some(&work)).unwrap();
        let mut checks = InputChecks::with_work(&ledger, 2, &work);
        if before {
            assert_eq!(draft(&rule), Some(true));
            assert_eq!(checks.decide("p", &rule, true), Pending);
        } else {
            assert_eq!(checks.decide("p", &rule, true), Matched);
            assert_eq!(draft(&rule), None);
        }
        assert!(work.is_spent());
    }
}
