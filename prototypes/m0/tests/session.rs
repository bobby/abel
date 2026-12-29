//! Separate modules sharing a session: calls through slots, redefinition, traps
//! and interrupts.

use m0::abi::Abi;
use m0::session::{Session, WitState};
use std::time::Duration;
use wasmtime::component::Linker;
use wasmtime::{Engine, Instance, Result, Val};
use wit_parser::Resolve;

fn block_on<F: Future>(future: F) -> F::Output {
    tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap().block_on(future)
}

async fn call(session: &mut Session, instance: Instance, name: &str, args: &[i32]) -> Result<i32> {
    let func = instance.get_func(&mut session.store, name).unwrap();
    let args: Vec<_> = args.iter().map(|v| Val::I32(*v)).collect();
    let mut out = [Val::I32(0)];
    func.call_async(&mut session.store, &args, &mut out).await?;
    Ok(out[0].unwrap_i32())
}

/// Defines a one-argument function in table slot `slot`.
fn define(slot: u32, body: &str) -> String {
    format!(
        r#"(module (import "session" "table" (table 1 funcref))
             (func $f (param i32) (result i32) {body})
             (elem (i32.const {slot}) $f))"#
    )
}

const CALLER: &str = r#"(module
    (import "session" "memory" (memory 1))
    (import "session" "table" (table 1 funcref))
    (type $f (func (param i32) (result i32)))
    (func (export "call") (param i32) (result i32)
      (call_indirect (type $f) (local.get 0) (i32.const 1)))
    (func (export "bump") (result i32)
      (i32.store (i32.const 512) (i32.add (i32.load (i32.const 512)) (i32.const 1)))
      (i32.load (i32.const 512)))
    (func (export "trap") (result i32) (drop (call 1)) (unreachable))
    (func (export "spin") (result i32) (drop (call 1)) (loop (br 0)) (unreachable)))"#;

fn interrupt_soon(engine: &Engine) -> std::thread::JoinHandle<()> {
    let engine = engine.clone();
    std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(50));
        engine.increment_epoch();
    })
}

#[test]
fn redefining_a_slot_changes_existing_callers() -> Result<()> {
    block_on(async {
        let mut session = Session::new(&Session::engine()).await?;
        session.load(define(1, "(i32.add (local.get 0) (i32.const 1))")).await?;
        let caller = session.load(CALLER).await?;
        assert_eq!(call(&mut session, caller, "call", &[10]).await?, 11);
        session.load(define(1, "(i32.mul (local.get 0) (i32.const 2))")).await?;
        assert_eq!(call(&mut session, caller, "call", &[10]).await?, 20);
        Ok(())
    })
}

#[test]
fn a_slot_with_another_signature_is_caught() -> Result<()> {
    block_on(async {
        let mut session = Session::new(&Session::engine()).await?;
        let caller = session.load(CALLER).await?;
        session
            .load(
                r#"(module (import "session" "table" (table 1 funcref))
                     (func $f (param i64) (result i32) (i32.const 0))
                     (elem (i32.const 1) $f))"#,
            )
            .await?;
        let error = call(&mut session, caller, "call", &[1]).await.unwrap_err();
        assert_eq!(error.downcast_ref(), Some(&wasmtime::Trap::BadSignature));
        Ok(())
    })
}

#[test]
fn traps_and_interrupts_keep_the_session() -> Result<()> {
    block_on(async {
        let engine = Session::engine();
        let mut session = Session::new(&engine).await?;
        let caller = session.load(CALLER).await?;
        assert_eq!(call(&mut session, caller, "bump", &[]).await?, 1);

        let error = call(&mut session, caller, "trap", &[]).await.unwrap_err();
        assert_eq!(error.downcast_ref(), Some(&wasmtime::Trap::UnreachableCodeReached));

        let interrupter = interrupt_soon(&engine);
        let error = call(&mut session, caller, "spin", &[]).await.unwrap_err();
        assert_eq!(error.downcast_ref(), Some(&wasmtime::Trap::Interrupt));
        interrupter.join().unwrap();
        session.store.set_epoch_deadline(1);

        // Memory has the effects of all three calls, and new modules still work.
        assert_eq!(call(&mut session, caller, "bump", &[]).await?, 4);
        session.load(define(1, "(local.get 0)")).await?;
        assert_eq!(call(&mut session, caller, "call", &[7]).await?, 7);
        Ok(())
    })
}

const WIT: &str = "package demo:risky;
interface api { ok: func() -> u32; fail: func() -> u32; }
world guest { import api; }";

const RISKY: &str = r#"(module
    (import "demo:risky/api" "ok" (func $ok (result i32)))
    (import "demo:risky/api" "fail" (func $fail (result i32)))
    (func (export "ok") (result i32) (call $ok))
    (func (export "fail") (result i32) (call $fail))
    (func (export "trap") (result i32) (drop (call $ok)) (unreachable))
    (func $recur (export "recur") (result i32) (i32.add (call $recur) (i32.const 1)))
    (func (export "spin") (result i32) (drop (call $ok)) (loop (br 0)) (unreachable)))"#;

async fn risky(engine: &Engine) -> Result<(Session, Instance)> {
    let mut resolve = Resolve::default();
    let package = resolve.push_source("risky.wit", WIT).unwrap();
    let world = resolve.select_world(&[package], None).unwrap();
    let mut linker = Linker::<WitState>::new(engine);
    let mut api = linker.instance("demo:risky/api")?;
    api.func_wrap("ok", |_, (): ()| Ok((1u32,)))?;
    api.func_wrap("fail", |_, (): ()| -> Result<(u32,)> { wasmtime::bail!("host failure") })?;
    let mut session = Session::with_world(engine, Abi::new(resolve), world, linker).await?;
    let instance = session.load(RISKY).await?;
    Ok((session, instance))
}

/// Traps and interrupts in session code leave WIT imports usable. This is what the
/// separate component store is for.
#[test]
fn session_traps_keep_wit_imports() -> Result<()> {
    block_on(async {
        let engine = Session::engine();
        let (mut session, risky) = risky(&engine).await?;
        let interrupter = interrupt_soon(&engine);
        let error = call(&mut session, risky, "spin", &[]).await.unwrap_err();
        assert_eq!(error.downcast_ref(), Some(&wasmtime::Trap::Interrupt));
        interrupter.join().unwrap();
        session.store.set_epoch_deadline(1);
        assert_eq!(call(&mut session, risky, "ok", &[]).await?, 1);
        assert!(call(&mut session, risky, "trap", &[]).await.is_err());
        assert_eq!(call(&mut session, risky, "ok", &[]).await?, 1);
        Ok(())
    })
}

/// Unbounded recursion is a common mistake at a prompt.
#[test]
fn stack_overflow_keeps_the_session() -> Result<()> {
    block_on(async {
        let (mut session, risky) = risky(&Session::engine()).await?;
        let error = call(&mut session, risky, "recur", &[]).await.unwrap_err();
        assert_eq!(error.downcast_ref(), Some(&wasmtime::Trap::StackOverflow));
        assert_eq!(call(&mut session, risky, "ok", &[]).await?, 1);
        Ok(())
    })
}

/// A trap inside a component disables the component store until it is rebuilt.
/// Session memory and code are unaffected.
#[test]
fn component_traps_need_only_the_component_store_rebuilt() -> Result<()> {
    block_on(async {
        let (mut session, risky) = risky(&Session::engine()).await?;
        let pure = session.load(CALLER).await?;
        assert_eq!(call(&mut session, pure, "bump", &[]).await?, 1);
        let error = call(&mut session, risky, "fail", &[]).await.unwrap_err();
        assert!(format!("{error:?}").contains("host failure"));
        assert!(call(&mut session, risky, "ok", &[]).await.is_err());

        session.reset_wit().await?;
        // The module loaded before the trap works without reloading.
        assert_eq!(call(&mut session, risky, "ok", &[]).await?, 1);
        assert_eq!(call(&mut session, pure, "bump", &[]).await?, 2);
        Ok(())
    })
}
