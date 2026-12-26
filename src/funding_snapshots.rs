use super::*;

/// Two programs with one type name, which read and save a ledger each in its own way.
macro_rules! version {
    ($source:expr, $has_funds:expr) => {{
        struct Version(Ledger);

        impl Document for Version {
            const SOURCE: &'static str = $source;
            const VALIDATES_ON_ADD: bool = Ledger::VALIDATES_ON_ADD;

            fn new(text: lines::Text) -> Self {
                Version(Ledger::new(text))
            }

            fn text(&mut self) -> &mut lines::Text {
                self.0.text()
            }

            fn check(&self, line: &str) -> Result<(), String> {
                self.0.check(line)
            }

            fn add(&mut self, at: u64, line: &str) -> Result<(), String> {
                REPLAYED.set(REPLAYED.get() + 1);
                self.0.add(at, line)
            }

            fn settle(&mut self) {
                self.0.settle()
            }

            fn parts(&mut self) -> Vec<&mut dyn lines::Part> {
                let place = |part: &&mut dyn lines::Part| std::ptr::from_ref(&**part).addr();
                let mut funds: Vec<_> = self.0.funds.parts().iter().map(place).collect();
                funds.extend(self.0.fund_lists.parts().iter().map(place));
                let mut parts = self.0.parts();
                parts.retain(|part| $has_funds || !funds.contains(&place(part)));
                parts
            }

            fn signer<'a>(&self, line: &'a str) -> lines::Signer<'a> {
                self.0.signer(line)
            }
        }

        let name = std::any::type_name::<Version>();
        (
            name,
            |folder: &Folder| {
                let file = folder.0.join("a.deals");
                Store::<Version>::with_keys(file.to_str().unwrap(), folder.0.join("keys"))
                    .with_cache(folder.0.join("cache"))
            },
            |version: &Version| all_of(&version.0),
        )
    }};
}

thread_local! { static REPLAYED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) }; }

#[test]
fn a_snapshot_from_before_funds_is_rebuilt_once_and_then_answers_like_a_replay() {
    let folder = Folder::new("fund-upgrade");
    let proof = sha(b"x");
    let mut text = "deposit p 9000\ndeposit q 9000\ndeposit m 9000\ngrant p 300\n".to_string();
    for i in 0..600 {
        let payer = ["p", "q"][i % 2];
        text += &format!("offer o{i} {payer} 10 sha256-{proof}\noffer w{i} {payer} 9\n");
    }
    text += "claim w1 m\nclaim w2 m\nprove o7 m 78\ncancel o9 q\nseason\nday\n";
    std::fs::write(folder.0.join("a.deals"), &text).unwrap();
    let count = text.lines().count();
    let snapshots = || {
        let files = std::fs::read_dir(folder.0.join("cache")).unwrap().map(|file| file.unwrap().path());
        files.filter(|path| path.extension().is_some_and(|kind| kind == "lines")).count()
    };
    let (before, open_before, answers_before) = version!("the program before funds", false);
    let (after, open, answers) = version!(Ledger::SOURCE, true);
    assert_eq!(before, after, "only their sources tell their snapshots apart");
    let replayed = |lines: usize, what: &str| assert_eq!(REPLAYED.replace(0), lines, "{what}");
    let old = answers_before(open_before(&folder).read().unwrap());
    replayed(count, "the old program read all");
    assert!(answers_before(open_before(&folder).read().unwrap()) == old);
    replayed(0, "it kept a snapshot");
    assert_eq!(snapshots(), 1);

    let replay = |text: &str| {
        let mut plain = ledger();
        let mut at = 0;
        for line in text.lines() {
            plain.add(at, line).unwrap();
            plain.settle();
            at += line.len() as u64 + 1;
        }
        all_of(&plain)
    };
    assert!(answers(open(&folder).read().unwrap()) == replay(&text));
    replayed(count, "the new program doesn't take the old snapshot");
    assert_eq!(snapshots(), 2);
    let mut store = open(&folder);
    assert!(answers(store.read().unwrap()) == replay(&text));
    replayed(0, "it rebuilt only once");
    let more = "join o11 q f 9 3 5 10\nreserve f m r\njoin o13 q g 90 3 5 10\nday\nprove o11 m 78\nday\n";
    store.add(more).unwrap();
    text += more;
    assert!(answers(store.read().unwrap()) == replay(&text));
    assert!(answers(open(&folder).read().unwrap()) == replay(&text));
}

#[test]
fn large_funds_keep_the_lists_through_bulk_changes_and_a_restart() {
    let folder = Folder::new("fund-large");
    let proof = sha(b"x");
    let mut text = "deposit p 100000\ngrant p 1500\n".to_string();
    (0..1500).for_each(|i| text += &format!("offer j{i:04} p {} sha256-{proof}\n", 10 + i % 7));
    let mut store = folder.open("a.deals");
    store.add(&text).unwrap();
    let free: Vec<_> = store.read().unwrap().claims().into_iter().collect();
    let joins = free.iter().filter(|(_, claim)| claim.reward.earned > 0);
    let joins: String = joins.map(|(id, c)| format!("join {id} p f 9000 3 5 {}\n", c.reward.earned)).collect();
    let count = joins.lines().count() as u64;
    store.add(&joins).unwrap();
    for lines in ["reserve f m r", "season", "prove j1400 m 78\nreuse j1401 m j1400", "day\nday\nday\nday\nday"] {
        store.add(lines).unwrap();
        let ledger = store.read().unwrap();
        lists_are_right(ledger, lines);
        earned_and_free_kept(ledger, lines);
        assert_eq!(folder.open("a.deals").read().unwrap().claims(), ledger.claims(), "{lines}");
    }
    let ledger = store.read().unwrap();
    assert_eq!(ledger.fund("f").unwrap().right.unwrap().orders, count);
    assert_eq!((ledger.phase_totals()["ignored"], ledger.phase_totals()["paid"]), (count - 2, 2));
    assert_eq!(ledger.audited_balances().1, 0);
}
