use super::offers::{dear, packed_price, price_cursor};
use super::*;

#[test]
fn bounded_proof_ids_are_complete_or_decline_the_scan() {
    use lines::Document;
    let mut ledger = Ledger::default();
    let proof = format!("sha256-{}", "a".repeat(64));
    ledger.add(0, "deposit p 100000").unwrap();
    ledger.add(0, "deposit m 100000").unwrap();
    for (i, side) in ["p 20", "p 30 m", "p 40 mm", "m 10"].iter().enumerate() {
        ledger.add(0, &format!("offer j{i} {side} {proof}")).unwrap();
    }
    ledger.add(0, "offer judge p 10").unwrap();
    assert!(ledger.proof_ids_below("m", 100).is_none());
    assert!(ledger.visit_proof_ids_below("m", 100, |_| unreachable!()).is_none());
    ledger.settle();
    for maker in ["m", "mm", "p", "other"] {
        let expected = ledger.proof_views(maker, "").map(|(_, id, _)| id.to_string()).collect::<BTreeSet<_>>();
        for bound in 0..=expected.len() {
            assert!(ledger.proof_ids_below(maker, bound).is_none());
            assert!(ledger.visit_proof_ids_below(maker, bound, |_| unreachable!()).is_none());
        }
        let actual = ledger.proof_ids_below(maker, expected.len() + 1).unwrap().map(|s| s.into_owned());
        assert_eq!(actual.collect::<BTreeSet<_>>(), expected);
    }
}

#[test]
fn ranked_proofs_match_a_full_sort_before_and_after_displacements() {
    use lines::Document;
    let mut ledger = Ledger::default();
    let x = format!("sha256-{}", check::hash(b"x"));
    let y = format!("sha256-{}", check::hash(b"y"));
    for line in ["deposit p 100000", &format!("offer src p 10 {x}"), "prove src m 78"] {
        ledger.add(0, line).unwrap();
    }
    for i in 0..257 {
        let gross = 400 - i / 3;
        let earned = if i < 100 { 1 + i % 9 } else { 30 + (i * 37) % 61 };
        let proof = if i % 13 == 0 { &y } else { &x };
        let by = if i % 2 == 0 { " m" } else { "" };
        for line in [
            format!("grant p{i} {}", gross - earned),
            format!("deposit p{i} {earned}"),
            format!("offer j{i:03} p{i} {gross}{by} {proof}"),
        ] {
            ledger.add(0, &line).unwrap();
        }
    }
    ledger.settle();
    for cost in [0, 8, 50, 90] {
        let mut reference: Vec<_> = ledger
            .proof_views("m", "")
            .filter_map(|(_, id, c)| {
                let earned = c.reward.split_fee().1.earned;
                (c.proof == x && earned > cost).then_some((Name::from("src"), id, earned, !c.by.is_empty()))
            })
            .collect();
        reference.sort_by_key(|row| std::cmp::Reverse(row.2));
        for limit in [0, 1, 2, 3, 7, 8, 16, 31, 32, 64, 128, 256, 257, usize::MAX] {
            let expected = &reference[..limit.min(reference.len())];
            let (scanned, mut matches) = ledger.exact_matches("m", cost, limit);
            let views: Vec<_> = ledger.proof_views("m", "").collect();
            assert_eq!(matches.len(), expected.len());
            for row in expected {
                let price = matches.prices().next().unwrap();
                let hit = matches.next().unwrap();
                assert_eq!(price, (hit.earned, hit.source.len() + hit.id.len()));
                assert_eq!(matches.prices().len(), matches.len());
                let (_, id, claim) = &views[hit.scanned - 1];
                assert!(hit.scanned <= scanned);
                assert_eq!(hit.id, *id);
                assert_eq!(hit.amount, claim.amount);
                assert_eq!((hit.source, hit.id, hit.earned), (row.0.clone(), row.1.clone(), row.2));
            }
            let amounts = ledger.exact_rewards("m", cost, limit);
            assert_eq!(amounts.len(), expected.len());
            assert!(amounts.eq(expected.iter().map(|row| row.2)), "cost={cost} limit={limit}");
            let (again, orders) = ledger.ranked_reuse("m", cost, limit);
            assert_eq!(scanned, again);
            assert_eq!(orders.collect::<Vec<_>>(), expected);
        }
    }
}

#[test]
fn sparse_amount_scan_matches_ordered_jobs_with_pending_edits() {
    use lines::Document;
    let hit = format!("sha256-{}", check::hash(b"x"));
    let miss = format!("sha256-{}", check::hash(b"y"));
    let mut ledger = Ledger::default();
    for line in ["deposit p 1000000", "deposit m 100000", &format!("offer src p 10 {hit}"), "prove src m 78"] {
        ledger.add(0, line).unwrap();
    }
    for i in 0..1024 {
        let proof = if i % 32 == 0 { &hit } else { &miss };
        ledger.add(0, &format!("offer j{i:04} p 100 {proof}")).unwrap();
    }
    ledger.settle();
    assert!(ledger.select_values("m", 0, 64, true, 256, |_, _, _, _| ()).is_none());
    drop(ledger.parts());
    for line in [
        "cancel j0000 p",
        &format!("offer self m 300 {hit}"),
        &format!("offer private p 300 other {hit}"),
        &format!("offer own p 200 m {hit}"),
        "offer manual p 300",
        "reuse j0032 m src",
    ] {
        ledger.add(0, line).unwrap();
    }
    ledger.settle();
    for cost in [0, 94, 95, 190] {
        for limit in [1, 8, 30, 31, 64, 512] {
            let expected: Vec<_> = ledger.exact_matches("m", cost, limit).1.map(|row| row.earned).collect();
            let scan = ledger.scan_rewards("m", cost, limit);
            assert!(scan.into_iter().map(|(std::cmp::Reverse(v), ())| v).eq(expected.iter().copied()));
            assert!(ledger.exact_rewards("m", cost, limit).eq(expected));
        }
    }
    assert_eq!(ledger.exact_rewards("m", 0, 512).count(), 31);
}

#[test]
fn merged_proof_keys_keep_ties_and_seek_across_dictionary_gaps() {
    use lines::Document;
    let hit = format!("sha256-{}", check::hash(b"x"));
    let miss = format!("sha256-{}", check::hash(b"y"));
    for shared in [false, true] {
        let mut ledger = Ledger::default();
        for line in ["deposit p 100000", "deposit m 100", &format!("offer src p 10 {hit}"), "prove src m 78"] {
            ledger.add(0, line).unwrap();
        }
        let id = |i| {
            if shared { format!("공유주문-긴이름-{i:04}") } else { format!("{i:04}-independent-order-name") }
        };
        for i in 0..1024 {
            let by = if i % 2 == 0 { " m" } else { "" };
            let proof = if i % 7 == 6 { &hit } else { &miss };
            ledger.add(0, &format!("offer {} p 20{by} {proof}", id(i))).unwrap();
        }
        ledger.settle();
        assert_eq!(ledger.ids.ranges.is_empty(), shared);
        assert!(!ledger.ids.plain());
        drop(ledger.parts());
        for extra in ["a".to_owned(), format!("{}a", id(5)), "후속".to_owned()] {
            ledger.add(0, &format!("offer {extra} p 20 m {hit}")).unwrap();
        }
        ledger.settle();
        let expected: Vec<_> = ledger
            .proof_views("m", "")
            .enumerate()
            .filter_map(|(i, (_, id, c))| (c.proof == hit).then_some((i, id, !c.by.is_empty())))
            .collect();
        for limit in [512, 1, 2, 7, 64, 512] {
            let (scanned, hits) = ledger.exact_matches("m", 0, limit);
            let ids = expected.iter().take(limit).map(|(_, id, _)| id.clone());
            assert!(hits.map(|hit| hit.id).eq(ids));
            let orders = ledger.ranked_reuse("m", 0, limit).1;
            assert_eq!(scanned, expected.get(limit - 1).map_or(1027, |(i, ..)| (i + 2).min(1027)));
            assert!(
                orders
                    .map(|(_, id, _, by)| (id, by))
                    .eq(expected.iter().take(limit).map(|(_, id, by)| (id.clone(), *by)))
            );
        }
    }
}

#[test]
fn compact_ranks_keep_decimal_cursors_and_page_byte_limits() {
    let mut ledger = Ledger::default();
    let mut offers = Vec::new();
    let mut mine = Vec::new();
    let amounts =
        [2, 9, 10, 11, 99, 100, 999, 1000, 10000, 100000, 1000000, 10000000, 100000000, 999999999, 1000000000];
    for (i, amount) in amounts.into_iter().enumerate() {
        for suffix in ["a", "aa", "한"] {
            let id = name!("order-{i}-{suffix}");
            let since = [0, 1, 92, 93, 99, 100, 999, 10000][i % 8];
            let c = Claim { amount, payer: "p".into(), since, ..Claim::default() };
            for key in c.lists(&id) {
                ledger.lists.insert(key, ());
            }
            offers.push((name!("{:010} {id}", 9_999_999_999u64 - amount), id.clone()));
            mine.push((name!("{:010} {id}", since + WINDOW), id));
        }
    }
    let all = mine.iter().map(|(key, id)| (name!("p {key}"), id.clone())).collect();
    for (list, mut rows) in [("offers", offers), ("mine p", mine), ("mine", all)] {
        rows.sort();
        let mut cursors = BTreeSet::new();
        for (place, _) in &rows {
            for (at, _) in place.char_indices() {
                cursors.insert(place[..at].to_owned());
            }
            cursors.insert(place.to_string());
            cursors.insert(format!("{place}\0"));
        }
        for cursor in ["9999999999", "9:", "9999x", "999999999:", "0", "00/", "00000000", "한"] {
            cursors.insert(cursor.to_owned());
        }
        for from in cursors {
            let start = rows.partition_point(|(place, _)| place.as_str() < from.as_str());
            assert!(ledger.positions(list, &from).eq(rows[start..].iter().cloned()), "{list} {from:?}");
        }
    }
    let rows: Vec<_> = ledger.positions("offers", "").collect();
    let size = rows[0].1.len() + 1 + rows[1].1.len();
    for (limit, bytes, taken) in [(0, size, 0), (10, 0, 0), (10, size - 1, 1), (10, size, 2), (2, 1000, 2)] {
        let (ids, next) = ledger.offer_page("", limit, bytes);
        assert!(ids.split_ascii_whitespace().eq(rows[..taken].iter().map(|(_, id)| id.as_str())));
        assert_eq!(next, Some(rows[taken].0.clone()));
    }
}

#[test]
fn short_order_groups_keep_public_pages_and_late_ids_in_order() {
    use lines::Document;
    let mut ledger = Ledger::default();
    ledger.add(0, "deposit p 1000000").unwrap();
    let mut names: Vec<_> = (0..32768).map(|i| format!("j{i:06}")).collect();
    for id in &names {
        ledger.add(0, &format!("offer {id} p 10")).unwrap();
    }
    ledger.settle();
    assert!(ledger.ids.dictionary.prefixes.len() > 48);
    drop(ledger.parts());
    for id in ["a", "j", "j000", "j000999한", "j015500a", "j032767z", "j040000", "한글"] {
        ledger.add(0, &format!("offer {id} p 10")).unwrap();
        names.push(id.into());
    }
    ledger.add(0, "cancel j000999 p").unwrap();
    names.retain(|s| s != "j000999");
    names.sort();
    ledger.settle();
    for _ in 0..2 {
        let mut cursor = None;
        let mut found = Vec::new();
        loop {
            let (ids, next) = ledger.offer_page(cursor.as_deref().unwrap_or(""), 511, 65536);
            found.extend(ids.split_ascii_whitespace().map(str::to_owned));
            if next.is_none() {
                break;
            }
            cursor = next;
        }
        assert_eq!(found, names);
        drop(ledger.parts());
    }
}

#[test]
fn short_price_ranks_seek_like_decimal_cursors_even_between_digits() {
    let mut public = Vec::new();
    let mut packed = Vec::new();
    for amount in (0..=110).chain([999, 1000, 9999, 10000, 999999999, 1000000000]).rev() {
        let rank = price_key(amount);
        assert_eq!(rank.len() == 1, amount < 80);
        for id in ["a", "ab", "한글"] {
            let cursor = name!("{} {id}", dear(amount));
            let key = name!("{rank} {id}");
            assert_eq!(price_cursor(&key, id, id), cursor);
            assert_eq!(packed_price(&cursor), key);
            public.push(cursor);
            packed.push(key);
        }
    }
    assert!(public.is_sorted() && packed.is_sorted());
    for cursor in &public {
        for end in 0..=10 {
            for suffix in ["", " ", "/", "0", "9", ":", "한글"] {
                let seek = name!("{}{suffix}", &cursor[..end]);
                let rank = packed_price(&seek);
                assert_eq!(public.partition_point(|x| x < &seek), packed.partition_point(|x| x < &rank), "{seek}");
            }
        }
    }
}
