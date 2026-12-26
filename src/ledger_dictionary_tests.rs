use super::*;

#[test]
fn shared_ids_keep_cursors_when_unrelated_names_arrive() {
    use lines::Document;
    let mut packed = Ledger::default();
    let mut plain = Ledger::default();
    let prefix = "market-공유주문-2026-";
    for ledger in [&mut packed, &mut plain] {
        ledger.add(0, "deposit p 1000000").unwrap();
        ledger.add(0, "deposit m 1000000").unwrap();
    }
    let proof = format!("sha256-{}", "a".repeat(64));
    for i in 0..1024 {
        let suffix = match i % 4 {
            0 => String::new(),
            1 => " m".into(),
            2 => format!(" {proof}"),
            _ => format!(" m {proof}"),
        };
        let line = format!("offer {prefix}{i} p 10{suffix}");
        packed.add(0, &line).unwrap();
        plain.add(0, &line).unwrap();
        plain.settle();
    }
    packed.settle();
    assert_eq!(packed.ids.dictionary.prefixes.as_slice(), [prefix]);
    assert!(plain.ids.plain());
    for l in [&packed, &plain] {
        assert!(l.proof_ids_below("m", 512).is_none());
        let mut visited = Vec::new();
        l.visit_proof_ids_below("m", 513, |id| visited.push(id.to_owned())).unwrap();
        assert!(l.proof_ids_below("m", 513).unwrap().eq(visited.iter().map(String::as_str)));
        let names = visited.into_iter().collect::<BTreeSet<_>>();
        assert_eq!(names, (0..1024).filter(|i| i % 4 >= 2).map(|i| format!("{prefix}{i}")).collect());
    }
    drop(packed.parts());
    for line in [
        "offer a p 10",
        "offer 시장 p 10",
        "offer market p 10",
        &format!("offer {prefix} p 10"),
        &format!("claim {prefix}0 m"),
        "claim a m",
        &format!("claim {prefix}1 m"),
        "claim 시장 m",
    ] {
        for ledger in [&mut packed, &mut plain] {
            ledger.add(0, line).unwrap();
            ledger.settle();
        }
    }
    for list in ["offers", "mine p", "work", "of p", "of m", "for m", "proof", "verify m", "due"] {
        let expected: Vec<_> = plain.list(list, "").collect();
        assert!(!expected.is_empty());
        assert!(packed.list(list, "").eq(expected.iter().cloned()), "{list}");
        for (at, (place, ..)) in expected.iter().enumerate().step_by(97) {
            assert!(packed.list(list, place).take(5).eq(expected[at..].iter().take(5).cloned()), "{list} {place}");
        }
        for from in ["0", "market", "market-공", prefix, "9999999990 ", "z", "하"] {
            assert!(packed.list(list, from).take(3).eq(plain.list(list, from).take(3)), "{list} {from}");
        }
    }
}

#[test]
fn ordered_tags_round_trip_all_groups_and_gaps_including_multibyte_tags() {
    let mut open = Map::default();
    let mut names = vec![String::new(), "a".to_string(), "힣".to_string()];
    for i in 0..256 {
        let p = format!("market-{i:03}-거래대상-");
        for suffix in ["a", "b", "가", "각"] {
            let id = format!("{p}{suffix}");
            open.insert(id.clone().into(), OpenRow(Claim::default()));
            names.push(id);
        }
        names.extend([format!("market-{i:03}"), format!("market-{i:03}-힣"), p]);
    }
    names.sort();
    for _ in 0..2 {
        let ids = ListIds::choose(&open, open.prefix_len("", usize::MAX)).0;
        assert_eq!(ids.dictionary.prefixes.len(), 256);
        let encoded = names.iter().map(|id| ids.encode(id).unwrap()).collect::<Vec<_>>();
        assert!(encoded.windows(2).all(|w| w[0] < w[1]));
        for (key, name) in encoded.iter().zip(&names) {
            assert!(!key.contains(' '));
            assert_eq!(ids.decode(key), name.as_str());
        }
        open.parts();
    }
}

#[test]
fn a_single_outlier_cannot_break_order_or_hide_a_shared_group() {
    let mut open = Map::default();
    for i in 0..4096 {
        open.insert(name!("project-공동주문-{i:04}"), OpenRow(Claim::default()));
    }
    open.insert("a".into(), OpenRow(Claim::default()));
    let ids = ListIds::choose(&open, open.prefix_len("", usize::MAX)).0;
    assert_eq!(ids.dictionary.prefixes.as_slice(), ["project-공동주문-"]);
    assert!(ids.encode("project-공동주문-1234").unwrap().len() < 8);
    assert_eq!(ids.decode(&ids.encode("다른주문").unwrap()), "다른주문");
}

#[test]
fn short_index_prefixes_survive_unrelated_endpoints_and_unicode_gaps() {
    let mut open = Map::default();
    for i in 0..16384 {
        let id = if i % 2 == 0 { name!("task-{i:05}") } else { name!("주문-{i:05}") };
        open.insert(id, OpenRow(Claim::default()));
    }
    open.insert("a".into(), OpenRow(Claim::default()));
    open.insert("힣".into(), OpenRow(Claim::default()));
    for _ in 0..2 {
        assert_eq!(open.common_prefix(), "");
        let (ids, ranks) = ListIds::choose(&open, 16386);
        assert!(!ranks);
        assert!((2..=512).contains(&ids.dictionary.prefixes.len()));
        for key in ["task-01234", "주문-01235"] {
            assert!(ids.encode(key).unwrap().len() < key.len());
        }
        let names = ["a", "task-", "task-01234", "task-01234가", "task-99999", "주", "주문-01235", "힣"];
        let codes = names.map(|id| ids.encode(id).unwrap());
        assert!(codes.windows(2).all(|w| w[0] < w[1]));
        for (id, code) in names.into_iter().zip(codes) {
            assert_eq!(ids.decode(&code), id);
        }
        open.parts();
    }
}

#[test]
fn short_shared_prefix_preserves_order_for_late_arrivals() {
    let mut open = Map::default();
    for i in 0..16384 {
        open.insert(name!("job-{i:05}"), OpenRow(Claim::default()));
    }
    open.parts();
    let (ids, ranks) = ListIds::choose(&open, 16384);
    assert!(!ranks);
    assert!((2..=512).contains(&ids.dictionary.prefixes.len()));
    assert!(ids.dictionary.prefixes.iter().all(|p| p.starts_with("job-")));
    let names = ["job", "job-", "job-00000", "job-00000가", "job-16383", "job.", "주문"];
    let codes = names.map(|id| ids.encode(id).unwrap());
    assert!(codes[2].len() < 6);
    assert!(codes.windows(2).all(|pair| pair[0] < pair[1]));
    for (code, id) in codes.iter().zip(names) {
        assert_eq!(ids.decode(code), id);
    }
}

#[test]
fn ordered_codes_preserve_dictionary_entries_gaps_and_cursors() {
    let mut ids = ListIds::default();
    let mut all = vec![String::new(), "a".into(), "힣".into()];
    for i in 0..4097 {
        let name = format!("job-{i:05}-한글");
        assert_eq!(ids.append(&name).len(), 4);
        all.extend([format!("job-{i:05}"), format!("{name}-b"), name]);
    }
    all.sort();
    let mut previous = None;
    for id in all {
        let key = ids.encode(&id).unwrap();
        assert!(!key.contains(' '));
        assert!(previous.as_ref().is_none_or(|p| p < &key));
        assert_eq!(ids.decode(&key), id);
        let mut cursor = format!("of who {id}");
        ids.seek(&mut cursor);
        assert_eq!(cursor, format!("of who {key}"));
        previous = Some(key);
    }
    let codes = [0, 1, 63, 64, 4095, 4096, 262143, 262144, (1 << 24) - 2, (1 << 24) - 1].map(ListIds::code);
    assert!(codes.windows(2).all(|pair| pair[0] < pair[1]));
    assert!(codes.iter().all(|code| code.len() == 4 && !code.contains(' ')));
}

#[test]
fn unrelated_ids_reclaim_old_ranks_and_keep_new_names_after_repacking() {
    use lines::Document;
    let mut bulk = Ledger::default();
    let mut reference = Ledger::default();
    let id = |i: usize| format!("{i:05}-independent-market-item");
    for l in [&mut bulk, &mut reference] {
        l.add(0, "deposit p 1000000").unwrap();
        l.add(0, "deposit m 1000000").unwrap();
    }
    for i in 0..1024 {
        let event = format!("offer {} p 10", id(i * 2));
        bulk.add(0, &event).unwrap();
        reference.add(0, &event).unwrap();
        reference.settle();
    }
    bulk.settle();
    assert_eq!(bulk.ids.ranges.len(), 1024);
    assert!(reference.ids.plain());
    for i in 0..512 {
        for event in [format!("cancel {} p", id(i * 2)), format!("offer {} p 10", id(i * 2 + 1))] {
            bulk.add(0, &event).unwrap();
            reference.add(0, &event).unwrap();
            reference.settle();
        }
        if [0, 510, 511].contains(&i) {
            drop(bulk.parts());
            bulk.settle();
            assert_eq!(bulk.ids.ranges.len(), 1024);
            assert_eq!(bulk.ids.dictionary.retired, if i == 511 { 0 } else { i + 1 });
            for list in ["of p", "mine p", "offers", "work"] {
                assert!(bulk.list(list, "").eq(reference.list(list, "")));
            }
            let all = reference.list("offers", "").map(|(place, id, _)| (place, id)).collect::<Vec<_>>();
            for offset in [0, 1, 511, 1023] {
                assert!(bulk.positions("offers", &all[offset].0).eq(all[offset..].iter().cloned()));
            }
            for seek in [id(0), id(1), id(513), id(1024), id(2049)] {
                assert!(bulk.list("of p", &seek).take(5).eq(reference.list("of p", &seek).take(5)));
            }
        }
    }
    assert_eq!(bulk.ids.encode(&id(1)).unwrap().len(), 4);
    assert!(bulk.ids.encode(&id(0)).unwrap().len() > 4);
}
