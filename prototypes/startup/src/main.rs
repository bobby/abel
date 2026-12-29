//! Starts a session from an embedded library, evaluates one form, and reports how
//! long each step took.
//!
//! usage: startup [small|large] [mismatch]
//!
//! `mismatch` changes an engine setting so that the embedded code is rejected and
//! the fallback runs.

use std::time::Instant;
use wasmtime::{Config, Engine, Extern, Instance, Module, Result, Store};

include!("../config.rs");

macro_rules! library {
    ($name:literal) => {
        (
            include_bytes!(concat!(env!("OUT_DIR"), "/", $name, ".wasm")).as_slice(),
            include_bytes!(concat!(env!("OUT_DIR"), "/", $name, ".cwasm")).as_slice(),
        )
    };
}

/// Loads embedded native code, or compiles the embedded Wasm if it isn't usable here.
fn load(engine: &Engine, wasm: &[u8], native: &[u8]) -> Result<Module> {
    // SAFETY: `native` was produced by this package's build script.
    match unsafe { Module::deserialize(engine, native) } {
        Ok(module) => Ok(module),
        Err(error) => {
            println!("  embedded code rejected: {error:#}");
            Module::new(engine, wasm)
        }
    }
}

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let has = |name: &str| args.iter().any(|a| a == name);
    let (wasm, native) = if has("large") { library!("large") } else { library!("small") };
    let mut config: Config = config();
    if has("mismatch") {
        config.epoch_interruption(false);
    }

    let mut last = Instant::now();
    let start = last;
    let mut steps = Vec::new();
    let mut step = |name| {
        let now = Instant::now();
        steps.push(format!("{name} {:.2}", (now - last).as_secs_f64() * 1e3));
        last = now;
    };

    let engine = Engine::new(&config)?;
    step("engine");
    let library = load(&engine, wasm, native)?;
    step("load");
    let mut store = Store::new(&engine, ());
    store.set_epoch_deadline(1);
    let library = Instance::new(&mut store, &library, &[])?;
    let memory = library.get_memory(&mut store, "memory").unwrap();
    let table = library.get_table(&mut store, "table").unwrap();
    step("instantiate");

    // What the compiler would emit for a small form that calls the library.
    let form = |n: u32| {
        wat::parse_str(format!(
            r#"(module
              (import "session" "memory" (memory 1)) (import "session" "table" (table 1 funcref))
              (type $f (func (param i32 i32) (result i32)))
              (func (export "eval") (result i32)
                (call_indirect (type $f) (i32.const 3) (i32.const {n}) (i32.const 7))))"#
        ))
    };
    let mut eval = |n| -> Result<i32> {
        let module = Module::new(&engine, form(n)?)?;
        let imports: [Extern; 2] = [memory.into(), table.into()];
        let instance = Instance::new(&mut store, &module, &imports)?;
        instance.get_typed_func::<(), i32>(&mut store, "eval")?.call(&mut store, ())
    };
    assert_eq!(eval(6)?, 6 * 7);
    step("first form");
    assert_eq!(eval(5)?, 5 * 7);
    step("second form");

    println!(
        "wasm {} KB, native {} KB | ms: {} | total {:.2}",
        wasm.len() / 1024,
        native.len() / 1024,
        steps.join(", "),
        start.elapsed().as_secs_f64() * 1e3
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Code from another configuration, another platform or a damaged file is
    /// rejected with an error, and the fallback gives a working module.
    #[test]
    fn unusable_native_code_falls_back_to_compiling() -> Result<()> {
        let (wasm, native) = library!("small");
        let engine = Engine::new(&config())?;
        assert!(unsafe { Module::deserialize(&engine, native) }.is_ok());

        let mut settings = config();
        settings.epoch_interruption(false);
        let other_settings = Engine::new(&settings)?.precompile_module(wasm)?;

        let os = if cfg!(target_os = "linux") { "apple-darwin" } else { "unknown-linux-gnu" };
        let mut platform = config();
        platform.target(&format!("{}-{os}", std::env::consts::ARCH))?;
        let other_platform = Engine::new(&platform)?.precompile_module(wasm)?;

        let truncated = native[..100].to_vec();
        for unusable in [other_settings, other_platform, truncated] {
            let error = unsafe { Module::deserialize(&engine, &unusable) }.unwrap_err();
            println!("rejected: {error:#}");
            let module = load(&engine, wasm, &unusable)?;
            let mut store = Store::new(&engine, ());
            assert!(
                Instance::new(&mut store, &module, &[])?.get_table(&mut store, "table").is_some()
            );
        }
        Ok(())
    }

    /// Code that needs a processor feature this machine lacks is rejected too. The
    /// machine is simulated: the engine is told that no feature is present.
    #[test]
    fn code_for_a_newer_processor_is_rejected() -> Result<()> {
        let (wasm, native) = library!("small");
        let feature = if cfg!(target_arch = "aarch64") { "has_lse" } else { "has_avx2" };
        let mut newer = config();
        newer.target(env!("TARGET"))?;
        // SAFETY: this code is only offered to an engine that should reject it.
        unsafe { newer.cranelift_flag_enable(feature) };
        let newer = Engine::new(&newer)?.precompile_module(wasm)?;

        let mut older = config();
        older.target(env!("TARGET"))?;
        // SAFETY: claiming too few features is always safe.
        unsafe { older.detect_host_feature(|_| Some(false)) };
        let older = Engine::new(&older)?;
        let error = unsafe { Module::deserialize(&older, &newer) }.unwrap_err();
        println!("rejected: {error:#}");
        // The embedded code needs no optional features, so it still loads.
        assert!(unsafe { Module::deserialize(&older, native) }.is_ok());
        Ok(())
    }
}
