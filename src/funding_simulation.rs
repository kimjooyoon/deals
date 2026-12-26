use super::*;

const ROUNDS: u64 = 3000;

fn fund_round(round: u64, dice: &mut Dice) -> [u64; 5] {
    let (mut l, mut plain) = (ledger(), ledger());
    let (x, proof) = (hex(b"x"), format!("sha256-{}", sha(b"x")));
    let [mut reserved, mut paid, mut ignored, mut seasons, mut shrunk] = [0; 5];
    for who in ["u0", "u1", "u2", "u3", "u4"] {
        _ = [&mut l, &mut plain].map(|l| add(l, &format!("deposit {who} 300")).unwrap());
    }
    let open_offers = |l: &Ledger| l.list("offers", "").map(|(_, id, _)| id).collect::<BTreeSet<_>>();
    let step_of = |step: u64| step.to_string();
    l.offer_changes(None, "0").unwrap();
    let (mut offers, mut seen) = (BTreeSet::new(), 0);
    let (mut marker, mut rewards) = (l.exact_marker("u3"), Vec::<u64>::new());
    for step in 0..100 {
        let (payer, maker, order, fund) =
            (dice.roll(3), 3 + dice.roll(2), step - dice.roll(12).min(step), dice.roll(6));
        let line = match dice.roll(24) {
            0 | 1 => format!("grant u{payer} {}", 1 + dice.roll(8)),
            2..6 => format!("offer o{step} u{payer} {} {proof}", 2 + dice.roll(40)),
            6 => format!("offer o{step} u{payer} {} u{maker} {proof}", 2 + dice.roll(40)),
            7..14 => {
                let Some(claim) = l.find(&format!("o{order}")) else { continue };
                let there = l.fund(&format!("f{fund}")).filter(|_| dice.roll(8) > 0);
                let [target, closes, due] = there.map_or_else(
                    || [1 + dice.roll(40), l.day + dice.roll(5), l.day + 3 + dice.roll(5)],
                    |there| [there.target, there.closes, there.due],
                );
                format!("join o{order} {} f{fund} {target} {closes} {due} {}", claim.payer, claim.reward.earned)
            }
            14..17 => format!("reserve f{fund} u{maker} r{}", dice.roll(12)),
            17..20 => format!("prove o{order} u{maker} {x}"),
            20 => format!("cancel o{order} u{payer}"),
            21 if dice.roll(3) == 0 => "season".into(),
            21 => format!("prove o{order} u{maker} {x}"),
            _ => "day".into(),
        };
        let before = l.claims();
        if round.is_multiple_of(4) && (line == "day" || line == "season") {
            fail_everywhere(&mut l, &line, 1, true);
            add(&mut plain, &line).unwrap();
        } else {
            let result = l.add(0, &line);
            assert_eq!(result, plain.add(0, &line), "{line}");
            if result.is_err() {
                assert!(l.claims() == before, "{line}");
                continue;
            }
        }
        if round.is_multiple_of(3) {
            saved(&mut l);
        }
        l.settle();
        let now = open_offers(&l);
        let (added, removed) = l.offer_changes(Some(&step_of(seen)), &step_of(step)).unwrap();
        assert!(added.iter().eq(now.difference(&offers)) && removed.iter().eq(offers.difference(&now)), "{line}");
        (offers, seen) = (now, step);
        if let Some(changes) = l.exact_changes_since(&marker) {
            for change in changes {
                match change {
                    ExactChange::Added(0) | ExactChange::Removed(0) => {}
                    ExactChange::Added(net) => rewards.push(net.into()),
                    ExactChange::Removed(net) => {
                        let at = rewards.iter().position(|reward| *reward == u64::from(net));
                        rewards.swap_remove(at.unwrap_or_else(|| panic!("{net} was not there before {line}")));
                    }
                }
            }
            rewards.sort_by(|a, b| b.cmp(a));
            assert!(l.exact_rewards("u3", 0, usize::MAX).eq(rewards.iter().copied()), "{line}");
        } else {
            rewards = l.exact_rewards("u3", 0, usize::MAX).collect();
        }
        marker = l.exact_marker("u3");
        let after = l.claims();
        for (id, was) in &before {
            let is = &after[id];
            assert!(!was.phase.is_over() || was == is, "{id} was over before {line}");
            paid += u64::from(was.phase != Phase::Paid && is.phase == Phase::Paid);
            ignored += u64::from(was.phase == Phase::Offered && is.phase == Phase::Ignored && line == "day");
            if was.phase == Phase::Funding && is.phase != Phase::Funding {
                assert!(is.phase == Phase::Cancelled || line.starts_with("reserve "), "{id} after {line}");
            }
            let right = l.fund_of(id).and_then(|fund| l.fund(&fund)?.right);
            if let Some(right) = right.filter(|_| was.phase == Phase::Offered) {
                assert_eq!(is.by, right.maker, "{line}");
                assert!(is.phase != Phase::Cancelled, "{line}");
                shrunk += u64::from(is.amount < was.amount);
            }
            if is.phase == Phase::Paid && was.phase != Phase::Paid {
                assert!(l.fund_of(id).is_none() || was.phase == Phase::Offered, "{line}");
            }
        }
        reserved += u64::from(line.starts_with("reserve "));
        seasons += u64::from(line == "season");
        for name in (0..6).map(|n| format!("f{n}")) {
            let Some(fund) = l.fund(&name) else { continue };
            let orders: Vec<_> = l.fund_orders(&name, "").collect();
            let is_over = ["closed", "ended"].contains(&fund.state(l.day));
            assert!(!is_over || orders.iter().all(|(_, claim)| claim.phase.is_over()), "{name} after {line}");
            assert_eq!(l.live_funds("").any(|(_, live)| live == name), !is_over, "{name} after {line}");
            assert!(orders.iter().all(|(_, claim)| claim.proof == fund.proof));
            if line.starts_with(&format!("reserve {name} ")) {
                let nets = orders.iter().filter(|(_, claim)| claim.phase == Phase::Offered);
                let sum: u64 = nets.map(|(_, claim)| claim.reward.earned - fee(claim.reward.earned)).sum();
                assert!(sum >= fund.target && fund.right.unwrap().counted == sum, "{line}");
            }
        }
        earned_and_free_kept(&l, &line);
        l.settle();
        lists_are_right(&l, &line);
    }
    plain.settle();
    assert!(l.places().eq(plain.places()) && l.claims() == plain.claims());
    [reserved, paid, ignored, seasons, shrunk]
}

#[test]
fn no_order_of_events_pays_a_fund_twice_or_leaves_something_in_it() {
    let [reserved, paid, ignored, seasons, shrunk] = rounds(ROUNDS, fund_round);
    assert!(
        reserved > 500 && paid > 500 && ignored > 200 && seasons > 500 && shrunk > 30,
        "{reserved} {paid} {ignored} {seasons} {shrunk}"
    );
}

#[test]
#[ignore]
fn replay_fund_round() {
    lines::dice::replay("DEALS_FUND_ROUND", ROUNDS, fund_round);
}
