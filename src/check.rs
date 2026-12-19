//! Programs that decide instead of a judge whether some content is what was wanted.
//!
//! Such a program is a WebAssembly module that exports `memory` and `check(start: i32, length: i32) -> i32`, and gives 1
//! for content that is right. The content is put behind the memory that the module starts with. It can import nothing,
//! so it sees nothing but the content. It has no floating point numbers, and what it may compute is counted in steps, not
//! in time, so it decides the same on every computer.

use std::fmt::Display;

use sha2::{Digest, Sha256};
use wasmi::{Config, Engine, Linker, Memory, Module, Store, StoreLimits, StoreLimitsBuilder, TypedFunc};

use crate::rules::{CHECK_PAGES, CHECK_STEPS, PROOF_BYTES};

const PAGE: usize = 1 << 16;

/// The bytes that hexadecimal digits stand for.
pub fn bytes(hex: &str) -> Result<Vec<u8>, String> {
    if hex.len() > 2 * PROOF_BYTES as usize {
        return Err(format!("this has more than {PROOF_BYTES} bytes"));
    }
    let digit = |c: &u8| (*c as char).to_digit(16).map(|digit| digit as u8);
    let byte = |pair: &[u8]| Some(digit(pair.first()?)? << 4 | digit(pair.get(1)?)?);
    let bytes: Option<Vec<u8>> = hex.as_bytes().chunks(2).map(byte).collect();
    bytes.ok_or("content is written in hexadecimal digits, two for each byte".into())
}

pub fn hash(content: &[u8]) -> String {
    Sha256::digest(content).iter().map(|byte| format!("{byte:02x}")).collect()
}

/// A program that has started.
pub struct Check {
    store: Store<StoreLimits>,
    memory: Memory,
    check: TypedFunc<(i32, i32), i32>,
}

fn wrong(error: impl Display) -> String {
    format!("the check fails: {error}")
}

/// Starts a program, or says why it can't check anything.
pub fn start(program: &[u8]) -> Result<Check, String> {
    let mut config = Config::default();
    config.consume_fuel(true).floats(false);
    let engine = Engine::new(&config);
    let module = Module::new(&engine, program).map_err(wrong)?;
    let limits = StoreLimitsBuilder::new().memory_size(CHECK_PAGES as usize * PAGE).table_elements(1000).build();
    let mut store = Store::<StoreLimits>::new(&engine, limits);
    store.limiter(|limits| limits);
    store.set_fuel(CHECK_STEPS).map_err(wrong)?;
    let instance = Linker::new(&engine).instantiate_and_start(&mut store, &module).map_err(wrong)?;
    let memory = instance.get_memory(&store, "memory").ok_or("the check has no memory")?;
    let check = instance.get_typed_func::<(i32, i32), i32>(&store, "check").map_err(wrong)?;
    Ok(Check { store, memory, check })
}

impl Check {
    pub fn accepts(mut self, content: &[u8]) -> Result<bool, String> {
        let start = self.memory.data_size(&self.store);
        self.memory.grow(&mut self.store, content.len().div_ceil(PAGE) as u64).map_err(wrong)?;
        self.memory.write(&mut self.store, start, content).map_err(wrong)?;
        Ok(self.check.call(&mut self.store, (start as i32, content.len() as i32)).map_err(wrong)? == 1)
    }
}
