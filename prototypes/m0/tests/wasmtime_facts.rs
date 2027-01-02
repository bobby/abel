//! Wasmtime behavior that adapters depend on. If an upgrade changes one of these, revisit them
//! (section 8.3 of DESIGN.md).
use wasmtime::component::{Component, Linker, Val, WasmList};
use wasmtime::{Engine, Module, Store};

/// A host function re-exported by a component can't be called from the host, so
/// reaching WASI from a session needs a forwarding component with real code.
#[test]
fn reexported_host_function_is_not_callable() {
    let engine = Engine::default();
    let source = r#"(component
        (import "f" (func $f (param "x" u32) (result u32)))
        (export "g" (func $f)))"#;
    let mut linker: Linker<()> = Linker::new(&engine);
    linker.root().func_wrap("f", |_, (x,): (u32,)| Ok((x + 1,))).unwrap();
    let mut store = Store::new(&engine, ());
    let callable = Component::new(&engine, source)
        .and_then(|c| linker.instantiate(&mut store, &c))
        .map(|i| i.get_func(&mut store, "g").is_some());
    println!("re-export: {callable:?}");
    assert!(!matches!(callable, Ok(true)));
}

/// A host function called by a core module can call a sync component function,
/// even while the store's event loop is running.
#[test]
fn nested_sync_component_call_works_inside_event_loop() {
    let engine = Engine::default();
    let component = Component::new(
        &engine,
        r#"(component
        (core module $m (func (export "inc") (param i32) (result i32)
            local.get 0 i32.const 1 i32.add))
        (core instance $i (instantiate $m))
        (func (export "inc") (param "x" u32) (result u32) (canon lift (core func $i "inc"))))"#,
    )
    .unwrap();
    let mut store = Store::new(&engine, ());
    let inc = Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap()
        .get_func(&mut store, "inc")
        .unwrap();
    let mut linker = wasmtime::Linker::new(&engine);
    linker
        .func_wrap("api", "inc", move |mut caller: wasmtime::Caller<'_, ()>, x: i32| {
            let mut out = [Val::Bool(false)];
            inc.call(&mut caller, &[Val::U32(x as u32)], &mut out)?;
            let Val::U32(n) = out[0] else { unreachable!() };
            Ok(n as i32)
        })
        .unwrap();
    let module = Module::new(
        &engine,
        r#"(module
        (import "api" "inc" (func $inc (param i32) (result i32)))
        (func (export "run") (result i32) (call $inc (call $inc (i32.const 40)))))"#,
    )
    .unwrap();
    let run = linker
        .instantiate(&mut store, &module)
        .unwrap()
        .get_typed_func::<(), i32>(&mut store, "run")
        .unwrap();
    let result = tokio::runtime::Builder::new_current_thread().build().unwrap().block_on(
        store.run_concurrent(async |accessor| accessor.with(|mut store| run.call(&mut store, ()))),
    );
    assert_eq!(result.unwrap().unwrap(), 42);
}

/// After a trap in one component, nothing else in its store runs either. So a session must
/// start all of its components again.
#[test]
fn a_trap_ends_everything_in_a_store() {
    let engine = Engine::default();
    let component = |code: &str| {
        let source = format!(
            r#"(component
            (core module $m (func (export "f") {code}))
            (core instance $i (instantiate $m))
            (func (export "f") (canon lift (core func $i "f"))))"#
        );
        Component::new(&engine, source).unwrap()
    };
    let mut store = Store::new(&engine, ());
    let linker = Linker::new(&engine);
    let mut function = |code: &str| {
        let instance = linker.instantiate(&mut store, &component(code)).unwrap();
        instance.get_func(&mut store, "f").unwrap()
    };
    let (good, bad) = (function(""), function("unreachable"));
    good.call(&mut store, &[], &mut []).unwrap();
    bad.call(&mut store, &[], &mut []).unwrap_err();
    let error = good.call(&mut store, &[], &mut []).unwrap_err();
    assert!(format!("{error:?}").contains("cannot enter component instance"), "{error:?}");
}

/// Adapters return a list that covers all of their memory, and the host reads results through it. It
/// sees what is written later, also once memory has grown, but it keeps its length.
#[test]
fn a_list_stays_a_view_of_memory() {
    let engine = Engine::default();
    let source = r#"(component
        (core module $m
            (memory (export "memory") 1)
            (func (export "all") (result i32)
                (i32.store (i32.const 12) (i32.shl (memory.size) (i32.const 16)))
                (i32.const 8))
            (func (export "write") (param i32 i32)
                (i32.store8 (local.get 0) (local.get 1)))
            (func (export "grow") (drop (memory.grow (i32.const 2000)))))
        (core instance $i (instantiate $m))
        (func (export "all") (result (list u8))
            (canon lift (core func $i "all") (memory (core memory $i "memory"))))
        (func (export "write") (param "at" u32) (param "value" u32)
            (canon lift (core func $i "write")))
        (func (export "grow") (canon lift (core func $i "grow"))))"#;
    // With little room reserved, memory must move to grow.
    let mut config = wasmtime::Config::new();
    config.memory_reservation(1 << 16).memory_reservation_for_growth(0);
    for engine in [engine, Engine::new(&config).unwrap()] {
        let component = Component::new(&engine, source).unwrap();
        let mut store = Store::new(&engine, ());
        let instance = Linker::new(&engine).instantiate(&mut store, &component).unwrap();
        let all = instance.get_typed_func::<(), (WasmList<u8>,)>(&mut store, "all").unwrap();
        let write = instance.get_typed_func::<(u32, u32), ()>(&mut store, "write").unwrap();
        let grow = instance.get_typed_func::<(), ()>(&mut store, "grow").unwrap();
        let (view,) = all.call(&mut store, ()).unwrap();
        write.call(&mut store, (1000, 7)).unwrap();
        assert_eq!(view.as_le_slice(&store)[1000], 7);
        grow.call(&mut store, ()).unwrap();
        write.call(&mut store, (1000, 8)).unwrap();
        assert_eq!((view.len(), view.as_le_slice(&store)[1000]), (1 << 16, 8));
        assert_eq!(all.call(&mut store, ()).unwrap().0.len(), 2001 << 16);
    }
}

/// Not everything can be tested: a function that doesn't exist yet can't be called. So a new
/// version is a reason to look at the list.
#[test]
fn the_list_of_what_is_missing_is_for_this_version() {
    let lock = include_str!("../../../Cargo.lock");
    let version = lock.split("name = \"wasmtime\"\nversion = \"").nth(1).unwrap();
    let version = version.split('"').next().unwrap();
    assert_eq!(
        version, "52.0.1",
        "check the table in section 8.3 of DESIGN.md against the new version, then change this"
    );
}
