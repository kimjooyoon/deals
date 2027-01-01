use aws_lc_rs::signature::{KeyPair, ML_DSA_87_SIGNING, PqdsaKeyPair};
use deals::{EVENTS, Ledger, Phase, Pins, Place, Records, Signer};
use lines::{Document, Store, Text, records::RecordDocument};
use sha2::{Digest, Sha256};

fn key(byte: u8) -> PqdsaKeyPair {
    PqdsaKeyPair::from_seed(&ML_DSA_87_SIGNING, &[byte; 32]).unwrap()
}

fn sign(key: &PqdsaKeyPair, message: &[u8]) -> Vec<u8> {
    let mut sig = vec![0; 4627];
    assert_eq!(key.sign(message, &mut sig).unwrap(), sig.len());
    sig
}

#[test]
fn every_new_event_has_an_explicit_role() {
    let ledger = Ledger::new(Text::Memory(String::new()));
    assert_eq!(Ledger::DOMAIN, "kimjooyoon/deals");
    use Signer::{Admin, Name, Nobody};
    let rows = [
        ("grant p 10", Admin),
        ("deposit p 10", Admin),
        ("pay p m 10", Name("p")),
        ("withdraw p 10", Name("p")),
        ("offer a p 10 m", Name("p")),
        ("cancel a p", Name("p")),
        ("claim a m 78", Name("m")),
        ("check 6861732078", Admin),
        ("prove a m 78", Name("m")),
        ("reuse a m b", Name("m")),
        ("join a p f 1 2 3 4", Name("p")),
        ("reserve f m r", Name("m")),
        ("judge j", Admin),
        ("dispute a d", Name("d")),
        ("accept a p", Name("p")),
        ("clear a j", Name("j")),
        ("refute a j", Name("j")),
        ("day", Admin),
        ("season", Admin),
    ];
    assert_eq!(EVENTS.len(), rows.len());
    for (event, (line, signer)) in EVENTS.iter().zip(rows) {
        assert!(event.is_called(line.split_whitespace().next().unwrap()));
        assert_eq!(ledger.record_signer(line), signer, "{line}");
    }
    assert_eq!(ledger.signer("check 6861732078"), Nobody);
    for invalid in ["", "unknown", "grant", "pay p", "key p", "offer a p 10 m x y", "check", "# day"] {
        assert_eq!(ledger.record_signer(invalid), Nobody);
    }
}

#[test]
fn the_bank_payer_maker_and_judge_are_distinct() {
    let (bank, payer, maker, judge) = (key(1), key(2), key(3), key(4));
    let keys = [
        (Signer::Admin, bank.public_key().as_ref()),
        (Signer::Name("p"), payer.public_key().as_ref()),
        (Signer::Name("m"), maker.public_key().as_ref()),
        (Signer::Name("j"), judge.public_key().as_ref()),
    ];
    let start = || Records::new(Pins::fresh([1; 32], &keys), "").unwrap();
    let mut records = start();
    let mut prior: Vec<(&str, Vec<u8>)> = Vec::new();
    for (line, right, wrong) in [
        ("deposit p 500", &bank, &payer),
        ("grant m 500", &bank, &maker),
        ("judge j", &bank, &judge),
        ("check 6861732078", &bank, &maker),
        ("pay p m 10 rent", &payer, &bank),
        ("offer a p 20 m", &payer, &maker),
        ("claim a m 78", &maker, &payer),
        ("dispute a p", &payer, &judge),
        ("clear a j", &judge, &bank),
        ("day", &bank, &judge),
    ] {
        let message = records.message(line).unwrap();
        let copy = prior.iter().fold(start(), |state, (text, sig)| state.verify(text, sig).unwrap());
        assert!(copy.verify(line, &sign(wrong, &message)).is_err(), "{line}");
        let sig = sign(right, &message);
        records = records.verify(line, &sig).unwrap();
        prior.push((line, sig));
    }
    for invalid in ["grant p 0", "pay m p 99999", "claim a j", "withdraw unknown 5", "pay p m 10 rent"] {
        assert!(records.message(invalid).is_err(), "{invalid}");
    }
    let tip = records.tip();
    let ledger = records.finish(tip).unwrap();
    assert_eq!(ledger.find("rent").unwrap().phase, Phase::Given);
    assert_eq!(ledger.find("a").unwrap().phase, Phase::Open);
}

#[test]
fn the_signed_ledger_remains_unchanged_at_cutover() {
    let dir = std::env::temp_dir().join(format!("deals-cutover-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let file = dir.join("deals");
    let mut fixture = Store::<Ledger>::with_fixture_keys(file.to_str().unwrap(), dir.join("archive-fixtures"));
    fixture.key("bank").unwrap();
    fixture.add("deposit p 100\ncheck 6861732078").unwrap();
    let old = std::fs::read_to_string(&file).unwrap();
    let payer = key(5);
    let pins = Pins {
        stream: [2; 32],
        archive: Sha256::digest(&old).into(),
        keys: &[(Signer::Name("p"), payer.public_key().as_ref())],
    };
    let records = Records::new(pins, &old).unwrap();
    assert!(records.message("deposit p 1").is_err());
    let line = "pay p m 40 rent";
    let signature = sign(&payer, &records.message(line).unwrap());
    let end = records.verify(line, &signature).unwrap();
    let tip = end.tip();
    assert_eq!(end.finish(tip).unwrap().purse(&Place::Person("p".into())).earned, 60);
    assert_eq!(std::fs::read_to_string(&file).unwrap(), old);
    std::fs::remove_dir_all(dir).unwrap();
}
