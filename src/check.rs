use std::fmt::Display;

use sha2::{Digest, Sha256};
use wasmi::{Config, Engine, Func, Linker, Module, Store, StoreLimits, StoreLimitsBuilder, TypedFunc};

use crate::rule;
use crate::rules::{CHECK_PAGES, CHECK_STEPS, PROOF_BYTES};

const PAGE: usize = 1 << 16;

pub fn rules(program: &[u8]) -> Option<&str> {
    if program.starts_with(b"\0asm") { None } else { std::str::from_utf8(program).ok() }
}

pub fn valid(program: &[u8]) -> Result<(), String> {
    match rules(program) {
        Some(rules) => rule::check(rules),
        None => run(program, None).map(|_| ()),
    }
}

pub fn accepts(program: &[u8], content: &[u8]) -> Result<bool, String> {
    match rules(program) {
        Some(rules) => std::str::from_utf8(content).map_or(Ok(false), |content| rule::accept(rules, content)),
        None => run(program, Some(content)),
    }
}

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
    lines::to_hex(&Sha256::digest(content))
}

fn wrong(error: impl Display) -> String {
    format!("the check fails: {error}")
}

pub(crate) fn engine() -> Engine {
    let mut config = Config::default();
    config.consume_fuel(true).floats(false);
    Engine::new(&config)
}

pub(crate) fn compile(engine: &Engine, program: &[u8]) -> Result<Module, String> {
    Module::new(engine, program).map_err(wrong)
}

pub(crate) fn store(engine: &Engine) -> Result<Store<StoreLimits>, String> {
    let limits = StoreLimitsBuilder::new().memory_size(CHECK_PAGES as usize * PAGE).table_elements(1000).build();
    let mut store = Store::<StoreLimits>::new(engine, limits);
    store.limiter(|limits| limits);
    store.set_fuel(CHECK_STEPS).map_err(wrong)?;
    Ok(store)
}

type Loaded = (TypedFunc<(i32, i32), i32>, (i32, i32));

pub(crate) fn load(
    store: &mut Store<StoreLimits>,
    module: &Module,
    content: Option<&[u8]>,
) -> Result<Option<Loaded>, String> {
    let mut linker = Linker::new(store.engine());
    if module.imports().next().is_some() {
        let run = match content {
            Some(content) => {
                let code = Module::new(store.engine(), content).map_err(|e| format!("the content isn't code: {e}"))?;
                let code = Linker::new(store.engine()).instantiate_and_start(&mut *store, &code).map_err(wrong)?;
                code.get_func(&*store, "run").ok_or("the content has no function run")?
            }
            None => Func::wrap(&mut *store, |_: i64| 0i64),
        };
        linker.define("content", "run", run).map_err(wrong)?;
    }
    let instance = linker.instantiate_and_start(&mut *store, module).map_err(wrong)?;
    let memory = instance.get_memory(&*store, "memory").ok_or("the check has no memory")?;
    let check = instance.get_typed_func::<(i32, i32), i32>(&*store, "check").map_err(wrong)?;
    let Some(content) = content else { return Ok(None) };
    let start = memory.data_size(&*store);
    memory.grow(&mut *store, content.len().div_ceil(PAGE) as u64).map_err(wrong)?;
    memory.write(&mut *store, start, content).map_err(wrong)?;
    Ok(Some((check, (start as i32, content.len() as i32))))
}

pub(crate) fn judge(store: &mut Store<StoreLimits>, module: &Module, content: Option<&[u8]>) -> Result<bool, String> {
    let Some((check, content)) = load(store, module, content)? else { return Ok(false) };
    Ok(check.call(store, content).map_err(wrong)? == 1)
}

fn run(program: &[u8], content: Option<&[u8]>) -> Result<bool, String> {
    let engine = engine();
    let module = compile(&engine, program)?;
    judge(&mut store(&engine)?, &module, content)
}
