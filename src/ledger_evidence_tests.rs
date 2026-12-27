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
fn original_value_validates_retrieved_digits_before_returning_binary() {
    let mut ledger = judged(&[0xff]);
    let at = ledger.find("p").unwrap().content.unwrap() as usize;
    let invalid = "content is written in hexadecimal digits, two for each byte";
    for (row, expected) in [
        ("claim p cat FF0G".to_owned(), invalid),
        ("claim p cat FFG1".to_owned(), invalid),
        ("claim p cat FFF".to_owned(), invalid),
        (format!("claim p cat {}G", "FF".repeat(4096)), "this has more than 4096 bytes"),
        ("claim p cat".to_owned(), "no original"),
    ] {
        let text = format!("{}{row}\n", "\n".repeat(at));
        ledger.text = Some(Text::Memory(text));
        assert_eq!(ledger.original_bytes("p").unwrap_err(), expected);
        assert_eq!(ledger.original_value("p").unwrap_err(), expected);
    }
    ledger.text = None;
    assert_eq!(ledger.original_value("p").unwrap_err(), "no document");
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

mod edges {
    use super::*;
    use lines::Value;

    fn compact(len: usize, capacity: usize) {
        assert!(capacity <= len.next_power_of_two().max(8), "length {len}, capacity {capacity}");
    }

    #[test]
    fn mixed_hex_reads_do_not_retain_the_padded_statement() {
        let spaces = " ".repeat(6144);
        let comment = format!("   # {}", "aF00".repeat(1536));
        for width in [5, 31, 257, 1023, 2053, 4093] {
            for (tail, suffix, padding) in
                [(b"\0\xf0\x9f\xa6\x80", "00f09Fa680", &spaces), (b"\0\xf0\x9f\xa6\xff", "00f09Fa6Ff", &comment)]
            {
                let mut bytes = vec![b'j'; width - tail.len()];
                bytes.extend_from_slice(tail);
                let digits = "6A".repeat(width - tail.len()) + suffix;
                let line = format!("claim p cat {digits}{padding}");
                assert!(line.len() < crate::LINE_BYTES);
                let ledger =
                    load(&format!("deposit ann 100\ndeposit cat 100\noffer p ann 10 cat\n{line}\naccept p ann\n"));
                let raw = ledger.original_bytes("p").unwrap();
                assert_eq!(raw, bytes);
                compact(raw.len(), raw.capacity());
                let display = ledger.content("p").unwrap();
                compact(display.len(), display.capacity());
                let value = ledger.original_value("p").unwrap();
                let returned = if let Ok(text) = std::str::from_utf8(&bytes) {
                    assert_eq!(display, text);
                    assert_eq!(value, text);
                    &value
                } else {
                    assert_eq!(display, digits);
                    assert_eq!(value, lines::json!({"hex":lines::to_hex(&bytes)}));
                    &value["hex"]
                };
                let Value::String(body) = returned else { panic!("expected string") };
                compact(body.len(), body.capacity());
            }
        }
    }

    #[test]
    fn chained_reuse_keeps_the_selected_offset_when_the_same_bytes_are_proved_again() {
        let bytes = [0xff, 0xab, 0x00];
        let proof = format!("sha256-{}", crate::hash(&bytes));
        let text = format!(
            "deposit p 100\noffer src p 10 {proof}\nprove src m fFaB00   # original\n\
         offer newer p 10 {proof}\nprove newer m FFAB00\n\
         offer copy p 10 {proof}\nreuse copy m src\noffer last p 10 {proof}\nreuse last m copy\n"
        );
        let ledger = load(&text);
        let at = |line| Some(text.find(line).unwrap() as u64);
        assert_eq!(ledger.find("newer").unwrap().content, at("prove newer"));
        assert_eq!(ledger.content("newer").unwrap(), "FFAB00");
        for id in ["src", "copy", "last"] {
            assert_eq!(ledger.find(id).unwrap().content, at("prove src"));
            assert_eq!(ledger.content(id).unwrap(), "fFaB00");
            assert_eq!(ledger.original_bytes(id).unwrap(), bytes);
            assert_eq!(ledger.original_value(id).unwrap(), lines::json!({"hex":"ffab00"}));
        }
    }

    #[test]
    fn missing_or_damaged_originals_keep_the_same_read_error() {
        let proof = format!("sha256-{}", crate::hash(b"ab"));
        let prefix = format!("deposit p 100\noffer src p 10 {proof}\n");
        let mut ledger = load(&format!(
            "{prefix}prove src m 6162\noffer copy p 10 {proof}\nreuse copy m src\noffer open p 10 {proof}\n"
        ));
        for id in ["open", "absent"] {
            let error = format!("{id} brought no text: `claim {id}` says what became of it");
            assert_eq!(ledger.original_bytes(id).unwrap_err(), error);
            assert_eq!(ledger.original_value(id).unwrap_err(), error);
            assert_eq!(ledger.content(id).unwrap_err(), error);
        }
        for corrupt in ["deposit p 100", "prove src m 616", "prove src m 61g2"] {
            *ledger.text() = Text::Memory(format!("{prefix}{corrupt}\n"));
            let error = ledger.original_bytes("src").unwrap_err();
            for id in ["src", "copy"] {
                assert_eq!(ledger.original_bytes(id).unwrap_err(), error);
                assert_eq!(ledger.original_value(id).unwrap_err(), error);
                assert_eq!(ledger.content(id).unwrap_err(), error);
            }
        }
    }
}
