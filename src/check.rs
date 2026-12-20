//! Programs that decide instead of a judge whether some content is what was wanted.
//!
//! Such a program is a WebAssembly module that exports `memory` and `check(start: i32, length: i32) -> i32`, and gives 1
//! for content that is right. The content is put behind the memory that the module starts with. It sees
//! nothing but the content. It has no floating point numbers, and what it may compute is counted in steps, not
//! in time, so it decides the same on every computer.
//!
//! If the content is code, the program can try it: it may import `run(i64) -> i64` from `content`, which calls the `run`
//! that the content exports, a module of its own. The two share their steps, and nothing else. Everybody can read the
//! program, so one that tries only a few numbers gets code that knows just these. It should take them from the bytes
//! of the content, which whoever writes the code can't choose freely.

use std::fmt::Display;

use sha2::{Digest, Sha256};
use wasmi::{Config, Engine, Func, Linker, Module, Store, StoreLimits, StoreLimitsBuilder};

use crate::rule;
use crate::rules::{CHECK_PAGES, CHECK_STEPS, PROOF_BYTES};

const PAGE: usize = 1 << 16;

/// Is this rules in words (see `rule.rs`), and no module?
pub fn rules(program: &[u8]) -> Option<&str> {
    if program.starts_with(b"\0asm") { None } else { std::str::from_utf8(program).ok() }
}

/// Can this check anything?
pub fn valid(program: &[u8]) -> Result<(), String> {
    match rules(program) {
        Some(rules) => rule::check(rules),
        None => run(program, None).map(|_| ()),
    }
}

pub fn accepts(program: &[u8], content: &[u8]) -> Result<bool, String> {
    match rules(program) {
        // (all of it is text, or it can't be what the rules mean)
        Some(rules) => std::str::from_utf8(content).map_or(Ok(false), |content| rule::accept(rules, content)),
        None => run(program, Some(content)),
    }
}

/// The bytes that hexadecimal digits stand for.
pub fn bytes(hex: &str) -> Result<Vec<u8>, String> {
    if hex.len() > 2 * PROOF_BYTES as usize {
        return Err(format!("this has more than {PROOF_BYTES} bytes"));
    }
    const DIGIT: [u8; 256] = {
        let mut table = [u8::MAX; 256];
        let mut i = 0;
        while i < 16 {
            table[b"0123456789abcdef"[i] as usize] = i as u8;
            table[b"0123456789ABCDEF"[i] as usize] = i as u8;
            i += 1;
        }
        table
    };
    const INVALID: &str = "content is written in hexadecimal digits, two for each byte";
    let (pairs, tail) = hex.as_bytes().as_chunks::<2>();
    if !tail.is_empty() {
        return Err(INVALID.into());
    }
    let mut bytes = Vec::with_capacity(pairs.len());
    for &[a, b] in pairs {
        let (hi, lo) = (DIGIT[a as usize], DIGIT[b as usize]);
        if hi | lo == u8::MAX {
            return Err(INVALID.into());
        }
        bytes.push(hi << 4 | lo);
    }
    Ok(bytes)
}

pub fn hash(content: &[u8]) -> String {
    Sha256::digest(content).iter().map(|byte| format!("{byte:02x}")).collect()
}

fn wrong(error: impl Display) -> String {
    format!("the check fails: {error}")
}

/// Starts a program and asks it about this content, or says why it can't check anything. Without content it only starts,
/// and code to try does nothing.
fn run(program: &[u8], content: Option<&[u8]>) -> Result<bool, String> {
    let mut config = Config::default();
    config.consume_fuel(true).floats(false);
    let engine = Engine::new(&config);
    let module = Module::new(&engine, program).map_err(wrong)?;
    let limits = StoreLimitsBuilder::new().memory_size(CHECK_PAGES as usize * PAGE).table_elements(1000).build();
    let mut store = Store::<StoreLimits>::new(&engine, limits);
    store.limiter(|limits| limits);
    store.set_fuel(CHECK_STEPS).map_err(wrong)?;
    let mut linker = Linker::new(&engine);
    if module.imports().next().is_some() {
        let run = match content {
            Some(content) => {
                let code = Module::new(&engine, content).map_err(|e| format!("the content isn't code: {e}"))?;
                let code = Linker::new(&engine).instantiate_and_start(&mut store, &code).map_err(wrong)?;
                code.get_func(&store, "run").ok_or("the content has no function run")?
            }
            None => Func::wrap(&mut store, |_: i64| 0i64),
        };
        linker.define("content", "run", run).map_err(wrong)?;
    }
    let instance = linker.instantiate_and_start(&mut store, &module).map_err(wrong)?;
    let memory = instance.get_memory(&store, "memory").ok_or("the check has no memory")?;
    let check = instance.get_typed_func::<(i32, i32), i32>(&store, "check").map_err(wrong)?;
    let Some(content) = content else { return Ok(false) };
    let start = memory.data_size(&store);
    memory.grow(&mut store, content.len().div_ceil(PAGE) as u64).map_err(wrong)?;
    memory.write(&mut store, start, content).map_err(wrong)?;
    Ok(check.call(&mut store, (start as i32, content.len() as i32)).map_err(wrong)? == 1)
}
