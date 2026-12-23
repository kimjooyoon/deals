use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

struct Counting;

#[global_allocator]
static COUNTING: Counting = Counting;

thread_local! { static HEAP: Cell<[i64; 3]> = const { Cell::new([0; 3]) }; }

fn count(bytes: i64, live: i64, calls: i64) {
    _ = HEAP.try_with(|heap| {
        let [held, blocks, all] = heap.get();
        heap.set([held + bytes, blocks + live, all + calls]);
    });
}

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        count(layout.size() as i64, 1, 1);
        unsafe { System.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        count(layout.size() as i64, 1, 1);
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, at: *mut u8, layout: Layout) {
        count(-(layout.size() as i64), -1, 0);
        unsafe { System.dealloc(at, layout) }
    }

    unsafe fn realloc(&self, at: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        count(size as i64 - layout.size() as i64, 0, 1);
        unsafe { System.realloc(at, layout, size) }
    }
}

pub fn heap<T>(work: impl FnOnce() -> T) -> (T, [i64; 3]) {
    let before = HEAP.get();
    let made = work();
    let after = HEAP.get();
    (made, std::array::from_fn(|i| after[i] - before[i]))
}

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

/// Instructions this process has retired, which other programs on the machine hardly change. None without a counter.
pub fn instructions() -> Option<u64> {
    #[cfg(target_os = "macos")]
    unsafe {
        let mut usage = std::mem::MaybeUninit::<libc::rusage_info_v4>::zeroed();
        let status = libc::proc_pid_rusage(libc::getpid(), libc::RUSAGE_INFO_V4, usage.as_mut_ptr().cast());
        assert_eq!(status, 0);
        Some(usage.assume_init().ri_instructions).filter(|count| *count > 0)
    }
    #[cfg(not(target_os = "macos"))]
    None
}

pub type Row = (&'static str, f64, &'static str);

/// The time of this work, and its instructions where they are counted.
pub fn cost<T>(row: &mut Vec<Row>, [time, count]: [&'static str; 2], work: impl FnOnce() -> T) -> T {
    let mut made = None;
    let before = instructions();
    let took = us(|| made = Some(work()));
    let after = instructions();
    row.push((time, took, "us"));
    if let Some((before, after)) = before.zip(after) {
        row.push((count, (after - before) as f64 / 1000.0, "kinstr"));
    }
    made.unwrap()
}

const CASE: &str = "DEALS_CASE";
pub const PROCESSES: usize = 7;

pub fn alone(test: &str, cases: &[String], work: impl Fn(&str) -> Vec<Row>) {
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
