//! Generates forwarders for the real WASI 0.3.1 command-line interfaces and uses
//! them to read a file through Wasmtime's implementation.

use m0::abi::Abi;
use m0::forward::{interface_component, is_async, stream_component};
use std::collections::HashMap;
use std::time::Instant;
use wasmtime::component::{Component, Instance, Linker, ResourceTable, Val};
use wasmtime::{Engine, Result, Store};
use wasmtime_wasi::{FsPerms, WasiCtx, WasiCtxView, WasiView};
use wit_parser::{Resolve, Type, WorldItem};

struct Host {
    ctx: WasiCtx,
    table: ResourceTable,
}

impl WasiView for Host {
    fn ctx(&mut self) -> WasiCtxView<'_> {
        WasiCtxView { ctx: &mut self.ctx, table: &mut self.table }
    }
}

struct Wasi {
    abi: Abi,
    store: Store<Host>,
    forwarders: HashMap<String, Instance>,
}

impl Wasi {
    /// Calls a WASI function through its forwarder.
    async fn call(&mut self, interface: &str, name: &str, args: Vec<Val>) -> Result<Val> {
        let id = format!("wasi:{interface}@0.3.1");
        let resolve = &self.abi.resolve;
        let (_, definition) = resolve
            .interfaces
            .iter()
            .find(|(i, _)| resolve.id_of(*i).as_ref() == Some(&id))
            .unwrap();
        let (index, _, func) = definition.functions.get_full(name).unwrap();
        let func_is_async = is_async(func);
        // More than four flat parameters travel as a one-element list.
        let flat: usize = func.params.iter().map(|p| self.abi.flat_count(&p.ty)).sum();
        let args = match func_is_async && flat > 4 {
            true => vec![Val::List(vec![Val::Tuple(args)])],
            false => args,
        };
        let has_result = func.result.is_some();
        let target = self.forwarders[&id].get_func(&mut self.store, format!("fn{index}")).unwrap();
        let mut out = vec![Val::Bool(false); has_result as usize];
        target.call_async(&mut self.store, &args, &mut out).await?;
        Ok(match out.pop() {
            Some(Val::List(mut one)) if func_is_async => one.pop().unwrap(),
            Some(val) => val,
            None => Val::Tuple(vec![]),
        })
    }
}

fn ok(val: Val) -> Val {
    let Val::Result(Ok(Some(val))) = val else { panic!("expected ok, got {val:?}") };
    *val
}

#[test]
fn reads_a_file_through_generated_forwarders() -> Result<()> {
    let dir = tempfile::tempdir()?;
    std::fs::write(dir.path().join("greeting.txt"), "hello abel")?;

    let engine = Engine::default();
    let mut resolve = Resolve::default();
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/wit/wasi-cli-0.3.1");
    let (package, _) = resolve.push_path(path).unwrap();
    let world = resolve.select_world(&[package], Some("imports")).unwrap();
    let mut linker = Linker::<Host>::new(&engine);
    wasmtime_wasi::p3::add_to_linker(&mut linker)?;
    let ctx = WasiCtx::builder().preopened_dir(dir.path(), "data", FsPerms::ReadOnly)?.build();
    let store = Store::new(&engine, Host { ctx, table: ResourceTable::new() });
    let mut wasi = Wasi { abi: Abi::new(resolve), store, forwarders: HashMap::new() };

    let runtime = tokio::runtime::Builder::new_current_thread().enable_all().build()?;
    runtime.block_on(async {
        let (mut generate, mut compile, mut reload, mut instantiate) = (0.0, 0.0, 0.0, 0.0);
        let mut bytes = 0;
        let imports: Vec<_> = wasi.abi.resolve.worlds[world].imports.values().cloned().collect();
        for item in imports {
            let WorldItem::Interface { id, .. } = item else { continue };
            let start = Instant::now();
            let wasm = interface_component(&wasi.abi, id)?;
            generate += start.elapsed().as_secs_f64() * 1e3;
            bytes += wasm.len();
            let start = Instant::now();
            let component = Component::new(&engine, wasm)?;
            compile += start.elapsed().as_secs_f64() * 1e3;
            // Load it again from native code, as a cache would.
            let native = component.serialize()?;
            let start = Instant::now();
            // SAFETY: `native` was just produced by `serialize`.
            let component = unsafe { Component::deserialize(&engine, native)? };
            reload += start.elapsed().as_secs_f64() * 1e3;
            let start = Instant::now();
            let instance = linker.instantiate_async(&mut wasi.store, &component).await?;
            instantiate += start.elapsed().as_secs_f64() * 1e3;
            wasi.forwarders.insert(wasi.abi.resolve.id_of(id).unwrap(), instance);
        }
        println!(
            "{} interfaces, {} KB | ms: generate {generate:.1}, compile {compile:.1}, reload {reload:.1}, instantiate {instantiate:.2}",
            wasi.forwarders.len(),
            bytes / 1024
        );

        // Sync and async calls without resources.
        let before = wasi.call("clocks/monotonic-clock", "now", vec![]).await?;
        wasi.call("clocks/monotonic-clock", "wait-for", vec![Val::U64(20_000_000)]).await?;
        let after = wasi.call("clocks/monotonic-clock", "now", vec![]).await?;
        let (Val::U64(before), Val::U64(after)) = (before, after) else { unreachable!() };
        assert!(after - before >= 20_000_000);

        // A resource in a list, then borrowed in parameters passed through memory.
        let dirs = wasi.call("filesystem/preopens", "get-directories", vec![]).await?;
        let Val::List(dirs) = dirs else { unreachable!() };
        let Val::Tuple(first) = &dirs[0] else { unreachable!() };
        assert_eq!(first[1], Val::String("data".into()));
        let flags = |names: &[&str]| Val::Flags(names.iter().map(|n| n.to_string()).collect());
        let args = vec![
            first[0].clone(),
            flags(&[]),
            Val::String("greeting.txt".into()),
            flags(&[]),
            flags(&["read"]),
        ];
        let file = wasi.call("filesystem/types", "[method]descriptor.open-at", args).await?;
        let args = vec![ok(file), Val::U64(0)];
        let read = wasi.call("filesystem/types", "[method]descriptor.read-via-stream", args).await?;
        let Val::Tuple(read) = read else { unreachable!() };

        // The stream came from one component and is read by another.
        let component = Component::new(&engine, stream_component(&wasi.abi, &Type::U8)?)?;
        let streams = linker.instantiate_async(&mut wasi.store, &component).await?;
        let open = streams.get_func(&mut wasi.store, "open").unwrap();
        let read_stream = streams.get_func(&mut wasi.store, "read").unwrap();
        let mut handle = [Val::Bool(false)];
        open.call_async(&mut wasi.store, &read[..1], &mut handle).await?;
        let mut text = Vec::new();
        loop {
            let mut out = [Val::Bool(false)];
            let args = [handle[0].clone(), Val::U32(4)];
            read_stream.call_async(&mut wasi.store, &args, &mut out).await?;
            let [Val::Tuple(chunk)] = out else { unreachable!() };
            let Val::List(items) = &chunk[0] else { unreachable!() };
            assert!(items.len() <= 4);
            text.extend(items.iter().map(|v| match v {
                Val::U8(b) => *b,
                _ => unreachable!(),
            }));
            if chunk[1] == Val::U32(1) {
                break;
            }
        }
        assert_eq!(String::from_utf8(text)?, "hello abel");
        Ok(())
    })
}
