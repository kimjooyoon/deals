pub fn peak() -> f64 {
    let mut usage = std::mem::MaybeUninit::<libc::rusage>::zeroed();
    let usage = unsafe {
        assert_eq!(libc::getrusage(libc::RUSAGE_SELF, usage.as_mut_ptr()), 0);
        usage.assume_init()
    };
    usage.ru_maxrss as f64 * if cfg!(target_os = "macos") { 1.0 } else { 1024.0 } / 1048576.0
}

pub fn us(work: impl FnOnce()) -> f64 {
    let start = std::time::Instant::now();
    work();
    start.elapsed().as_nanos() as f64 / 1000.0
}

const CASE: &str = "DEALS_CASE";
pub const PROCESSES: usize = 7;

pub fn alone(test: &str, cases: &[String], work: impl Fn(&str) -> Vec<(&'static str, f64, &'static str)>) {
    if let Ok(case) = std::env::var(CASE) {
        work(&case).iter().for_each(|(name, value, unit)| println!("\nalone {name} {value} {unit}"));
        return;
    }
    for case in cases {
        let mut all = Vec::<(String, String, Vec<f64>)>::new();
        for _ in 0..PROCESSES {
            let mut child = std::process::Command::new(std::env::current_exe().unwrap());
            child.args([test, "--exact", "--ignored", "--nocapture"]).env(CASE, case);
            let output = child.output().unwrap();
            assert!(output.status.success(), "{case}: {}", String::from_utf8_lossy(&output.stderr));
            let text = String::from_utf8(output.stdout).unwrap();
            for line in text.lines().filter_map(|line| line.strip_prefix("alone ")) {
                let [name, value, unit] = line.split(' ').collect::<Vec<_>>()[..] else { panic!("{line}") };
                let value = value.parse().unwrap();
                match all.iter_mut().find(|row| row.0 == name) {
                    Some(row) => row.2.push(value),
                    None => all.push((name.into(), unit.into(), vec![value])),
                }
            }
        }
        assert!(!all.is_empty(), "{case}");
        for (name, unit, mut values) in all {
            assert_eq!(values.len(), PROCESSES);
            println!("raw {case}.{name} {values:.2?}");
            values.sort_by(f64::total_cmp);
            println!("measured {case}.{name} {:.2} {unit}", values[PROCESSES / 2]);
        }
    }
}
