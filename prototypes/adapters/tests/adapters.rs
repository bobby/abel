//! Calls through an adapter give the same as calls of the component itself.

#[path = "../../../crates/abel-session/tests/values/mod.rs"]
mod values;

use abel_wit::Packages;
use adapters::adapter::{CANCELLED, UNSTARTED};
use adapters::bridge::Memory;
use adapters::{Function, Host, Plain, build};
use m0::abi::{Abi, Heap};
use std::fmt::Write;
use std::sync::Arc;
use std::sync::atomic::{AtomicI64, Ordering};
use values::Generator;
use wasmtime::Result;
use wasmtime::component::{Val, WasmList};
use wit_parser::{Type, TypeDefKind};

struct Writer<'a>(&'a mut Plain);

impl Heap for Writer<'_> {
    fn alloc(&mut self, size: usize, align: usize) -> Result<u32> {
        self.0.allocate(size as u32, align as u32)
    }

    fn write(&mut self, at: u32, bytes: &[u8]) -> Result<()> {
        self.0.data()[at as usize..][..bytes.len()].copy_from_slice(bytes);
        Ok(())
    }
}

/// The core values of a value in memory.
fn flatten(abi: &Abi, memory: &[u8], ty: &Type, at: usize, flat: &mut Vec<u64>) {
    let number = |at: usize, size: usize| {
        let mut bytes = [0; 8];
        bytes[..size].copy_from_slice(&memory[at..at + size]);
        u64::from_le_bytes(bytes)
    };
    let end = flat.len() + abi.flat_count(ty);
    let (tag, cases) = match abi.kind(ty) {
        None if *ty != Type::String => return flat.push(number(at, abi.size(ty))),
        None | Some(TypeDefKind::List(_)) => {
            return flat.extend([number(at, 4), number(at + 4, 4)]);
        }
        Some(TypeDefKind::Record(record)) => {
            let types: Vec<_> = record.fields.iter().map(|field| field.ty).collect();
            return fields(abi, memory, &types, at, flat);
        }
        Some(TypeDefKind::Tuple(tuple)) => return fields(abi, memory, &tuple.types, at, flat),
        Some(TypeDefKind::Option(some)) => (wit_parser::Int::U8, vec![None, Some(*some)]),
        Some(TypeDefKind::Result(result)) => (wit_parser::Int::U8, vec![result.ok, result.err]),
        Some(TypeDefKind::Variant(all)) => (all.tag(), all.cases.iter().map(|c| c.ty).collect()),
        Some(TypeDefKind::Enum(all)) => (all.tag(), vec![None; all.cases.len()]),
        Some(other) => panic!("{other:?}"),
    };
    let case = number(at, abi.size(&Type::U8).max([1, 2, 4][tag as usize]));
    flat.push(case);
    if let Some(ty) = &cases[case as usize] {
        let offset = abi.sizes.payload_offset(tag, cases.iter().map(Option::as_ref)).size_wasm32();
        flatten(abi, memory, ty, at + offset, flat);
    }
    flat.resize(end, 0);
}

fn fields(abi: &Abi, memory: &[u8], types: &[Type], at: usize, flat: &mut Vec<u64>) {
    for (offset, ty) in abi.sizes.field_offsets(types) {
        flatten(abi, memory, ty, at + offset.size_wasm32(), flat);
    }
}

/// Writes arguments to memory and returns the core values, as a session's code passes them.
fn arguments(
    abi: &Abi,
    types: &[Type],
    max: usize,
    values: &[Val],
    memory: &mut Plain,
) -> Vec<u64> {
    let size = abi.sizes.record(types);
    let at = memory.allocate(size.size.size_wasm32() as u32, 8).unwrap();
    for ((offset, ty), value) in abi.sizes.field_offsets(types).into_iter().zip(values) {
        let at = at + offset.size_wasm32() as u32;
        abi.store(&mut Writer(memory), ty, value, at).unwrap();
    }
    let mut flat = Vec::new();
    fields(abi, memory.data(), types, at as usize, &mut flat);
    if flat.len() > max { vec![at.into()] } else { flat }
}

const SCALARS: [&str; 13] =
    ["bool", "s8", "u8", "s16", "u16", "s32", "u32", "s64", "u64", "f32", "f64", "char", "string"];

fn ty(random: &mut Generator, depth: usize) -> String {
    if depth == 0 || random.below(4) == 0 {
        return SCALARS[random.below(13)].into();
    }
    let part = |random: &mut Generator| ty(random, depth - 1);
    match random.below(6) {
        0 | 1 => format!("list<{}>", part(random)),
        2 => format!("option<{}>", part(random)),
        3 => format!("result<{}, {}>", part(random), part(random)),
        4 => {
            let parts: Vec<_> = (0..1 + random.below(5)).map(|_| part(random)).collect();
            format!("tuple<{}>", parts.join(", "))
        }
        _ => ["shape", "point", "color"][random.below(3)].into(),
    }
}

/// A function that waits is called `waitN`, and another `sameN`.
const COUNT: usize = 60;

fn generated() -> (Packages, Packages, Vec<u8>) {
    let random = &mut Generator(0x9e37_79b9_7f4a_7c15);
    let (mut wit, mut code) = (String::new(), String::new());
    for i in 0..COUNT {
        let params: Vec<_> = (0..random.below(5)).map(|_| ty(random, 3)).collect();
        let result = match &params[..] {
            [] => String::new(),
            [one] => format!(" -> {one}"),
            all => format!(" -> tuple<{}>", all.join(", ")),
        };
        let all: Vec<_> = params.iter().enumerate().map(|(i, ty)| format!("p{i}: {ty}")).collect();
        let all = all.join(", ");
        writeln!(wit, "  same{i}: func({all}){result};\n  wait{i}: async func({all}){result};")
            .unwrap();
        let names = (0..params.len()).map(|i| format!("p{i}")).collect::<Vec<_>>().join(" ");
        let body = match params.len() {
            0 => "unit".into(),
            1 => names.clone(),
            _ => format!("(tuple {names})"),
        };
        writeln!(
            code,
            "(defn ^:export same{i} [{names}] {body})
(defn ^:export wait{i} [{names}] (do (c/pause {}) {body}))",
            i % 2,
        )
        .unwrap();
    }
    let wit = format!(
        "package demo:echo;
interface clock {{ pause: async func(ms: u32); }}
interface echo {{
  record point {{ x: f32, name: string, y: s64 }}
  enum color {{ red, green }}
  variant shape {{ none, named(string), at(point), many(list<point>), wide(s64) }}
{wit}}}
world provider {{ import clock; export echo; }}
world app {{ import echo; }}"
    );
    let provider = Packages::parse(&wit, Some("provider")).unwrap();
    let code = format!("(ns provider (:require [\"demo:echo/clock\" :as c]))\n{code}");
    let bytes = build(&provider, &code);
    (provider, Packages::parse(&wit, Some("app")).unwrap(), bytes)
}

/// Strings, nested lists, variants and results through all kinds of calls.
#[test]
fn values_are_those_of_a_component() {
    let (_, packages, provider) = generated();
    let mut host = Host::new(&packages, "demo:echo/echo", &provider, |linker| {
        let mut clock = linker.instance("demo:echo/clock").unwrap();
        clock
            .func_wrap_concurrent("pause", |_, (ms,): (u32,)| {
                Box::pin(async move {
                    // Some calls return at once.
                    for _ in 0..ms {
                        tokio::task::yield_now().await;
                    }
                    Ok(())
                })
            })
            .unwrap();
    })
    .unwrap();
    let abi = Abi::new(packages.resolve().clone());
    let random = &mut Generator(0x1234_5678_9abc_def1);
    let mut compared = 0;
    for name in (0..COUNT).flat_map(|i| [format!("same{i}"), format!("wait{i}")]) {
        let interface =
            abi.resolve.interfaces.iter().find(|(_, i)| i.name.as_deref() == Some("echo"));
        let ty = interface.unwrap().1.functions[&name].clone();
        let types: Vec<_> = ty.params.iter().map(|param| param.ty).collect();
        let function = host.function(&name).unwrap_or_else(|e| panic!("{name}: {e:#}"));
        let direct = host.direct(&name);
        let wanted: Vec<_> = direct.ty(&host.store).params().map(|(_, ty)| ty).collect();
        for _ in 0..25 {
            let values: Vec<_> = wanted.iter().map(|ty| random.value(ty)).collect();
            let mut memory = Plain::default();
            let args = arguments(
                &abi,
                &types,
                if function.is_async { 4 } else { 16 },
                &values,
                &mut memory,
            );
            let expected = host.call_direct(direct, &values, ty.result.is_some()).unwrap();
            for is_new in [false, true] {
                let to = function.room(&mut memory).unwrap();
                let returned = match is_new {
                    true => host.call(&function, &mut memory, &args, to),
                    false => host.call_now(&function, &mut memory, &args, to),
                };
                let returned = returned.unwrap_or_else(|e| panic!("{name}{values:?}: {e:#}"));
                let found = result(&abi, &function, &ty.result, &mut memory, to, returned);
                // `NaN` isn't among the values.
                assert_eq!(found, expected, "{name} {values:?}");
            }
            compared += 1;
        }
    }
    assert_eq!(compared, 2 * 25 * COUNT);
}

fn result(
    abi: &Abi,
    function: &Function,
    ty: &Option<Type>,
    memory: &mut Plain,
    to: u32,
    returned: Option<u64>,
) -> Option<Val> {
    let ty = ty.as_ref()?;
    Some(match returned.filter(|_| !function.is_async && !function.returns_in_memory()) {
        Some(bits) => abi.lift(memory.data(), ty, &mut &[bits][..]).unwrap(),
        None => abi.load(memory.data(), ty, to as usize).unwrap(),
    })
}

const WAITS: &str = "package demo:waits;
interface clock { pause: async func(text: string) -> string; }
interface waits {
  resource thing { constructor(n: s64); get: func() -> s64; }
  fetch: async func(text: string) -> list<string>;
  eat: async func(thing: thing, text: string) -> s64;
  alive: func() -> s64;
  keep: func(a: bits, b: list<bits>) -> bits;
  flags bits { a, b, c, d, e, f, g, h, i }
}
world provider { import clock; export waits; }
world app { import waits; }";

/// A component whose calls with texts that start with `slow` never return.
fn waiting() -> (Host, Arc<AtomicI64>) {
    let packages = Packages::parse(WAITS, Some("provider")).unwrap();
    let provider = build(
        &packages,
        "(ns provider (:require [\"demo:waits/clock\" :as c]))
(defrecord ^:export Thing [^s64 n])
(defn ^:export ->thing [n] (->Thing n))
(defn ^:export thing.get [self] (:n self))
(defn ^:export fetch [text] (array text (c/pause text)))
(defn ^:export eat [thing text] (do (c/pause text) (:n thing)))
(defn ^:export alive [] 1)
(defn ^:export keep [a b] a)",
    );
    let packages = Packages::parse(WAITS, Some("app")).unwrap();
    let open = Arc::new(AtomicI64::new(0));
    let count = open.clone();
    struct Open(Arc<AtomicI64>);
    impl Drop for Open {
        fn drop(&mut self) {
            self.0.fetch_sub(1, Ordering::SeqCst);
        }
    }
    let host = Host::new(&packages, "demo:waits/waits", &provider, |linker| {
        let mut clock = linker.instance("demo:waits/clock").unwrap();
        clock
            .func_wrap_concurrent("pause", move |_, (text,): (String,)| {
                count.fetch_add(1, Ordering::SeqCst);
                let open = Open(count.clone());
                Box::pin(async move {
                    let _open = open;
                    tokio::task::yield_now().await;
                    if text.starts_with("slow") {
                        std::future::pending::<()>().await;
                    }
                    Ok((text.to_uppercase(),))
                })
            })
            .unwrap();
    });
    (host.unwrap(), open)
}

fn text(memory: &mut Plain, text: &str) -> [u64; 2] {
    let at = memory.allocate(text.len() as u32, 1).unwrap();
    memory.data()[at as usize..][..text.len()].copy_from_slice(text.as_bytes());
    [at.into(), text.len() as u64]
}

/// Two calls at a time, of which one is cancelled. The other's result is read while it is open.
#[test]
fn cancelled_calls_leave_nothing() {
    let (mut host, open) = waiting();
    let abi = Abi::new(Packages::parse(WAITS, Some("app")).unwrap().resolve().clone());
    let fetch = host.function("fetch").unwrap();
    let item = abi.resolve.interfaces.iter().find(|(_, i)| i.name.as_deref() == Some("waits"));
    let ty = item.unwrap().1.functions["fetch"].result.unwrap();
    // Enough that memory would have to grow if they left something.
    let quick = format!("quick{}", "x".repeat(5000));
    let slow = format!("slow{}", "x".repeat(5000));
    let mut size = (0, 0);
    for round in 0..200 {
        let mut memory = Plain::default();
        let args = text(&mut memory, &slow);
        let slow = host.begin(&fetch, &memory, &args).unwrap();
        let args = text(&mut memory, &quick);
        let quick_call = host.begin(&fetch, &memory, &args).unwrap();
        let answer = host.end(quick_call).unwrap();
        assert_eq!(open.load(Ordering::SeqCst), 1);
        let to = fetch.room(&mut memory).unwrap();
        assert!(host.take(&fetch, &mut memory, answer, to).unwrap());
        let found = abi.load(memory.data(), &ty, to as usize).unwrap();
        let expected = [quick.clone(), quick.to_uppercase()].map(Val::String);
        assert_eq!(found, Val::List(expected.into()));
        let answer = host.cancel(slow).unwrap();
        assert_eq!(answer as u32, CANCELLED);
        assert!(!host.take(&fetch, &mut memory, answer, to).unwrap());
        assert_eq!(open.load(Ordering::SeqCst), 0);
        // The first rounds make what the components keep.
        if round == 10 {
            size = host.sizes();
        }
        if round > 10 {
            assert_eq!(host.sizes(), size, "round {round}");
        }
    }
}

/// The adapter has the session's resources, so a handle is passed like any other number.
#[test]
fn resources_stay_in_the_adapter() {
    let (mut host, _) = waiting();
    let [new, get, eat] =
        ["[constructor]thing", "[method]thing.get", "eat"].map(|name| host.function(name).unwrap());
    let mut size = (0, 0);
    for round in 0..50 {
        let mut memory = Plain::default();
        let things = [42, 43, 44].map(|n| host.call(&new, &mut memory, &[n], 0).unwrap().unwrap());
        for _ in 0..2 {
            // This only borrows it.
            assert_eq!(host.call(&get, &mut memory, &[things[0]], 0).unwrap(), Some(42));
        }
        let to = eat.room(&mut memory).unwrap();
        let [at, length] = text(&mut memory, "x");
        host.call(&eat, &mut memory, &[things[0], at, length], to).unwrap();
        assert_eq!(memory.data()[to as usize], 42);
        // A call that has started takes what it was given, also if it is cancelled.
        let [at, length] = text(&mut memory, "slow");
        let call = host.begin(&eat, &memory, &[things[1], at, length]).unwrap();
        let answer = host.cancel(call).unwrap();
        assert_ne!(answer as u32, UNSTARTED);
        assert!(!host.take(&eat, &mut memory, answer, to).unwrap());
        host.drop_handle("drop-thing", things[2] as u32).unwrap();
        if round == 10 {
            size = host.sizes();
        }
        if round > 10 {
            assert_eq!(host.sizes(), size);
        }
    }
    // Its number is free again and wasn't taken by another.
    let mut memory = Plain::default();
    let thing = host.call(&new, &mut memory, &[1], 0).unwrap().unwrap();
    assert!(thing < 10, "{thing}");
}

#[test]
fn flags_are_passed_as_they_are() {
    let (mut host, _) = waiting();
    let function = host.function("keep").unwrap();
    let mut memory = Plain::default();
    for bits in [0, 1, 0x155, 0x1ff] {
        for is_new in [false, true] {
            let args = [bits, 8, 0];
            let found = match is_new {
                true => host.call(&function, &mut memory, &args, 0),
                false => host.call_now(&function, &mut memory, &args, 0),
            };
            assert_eq!(found.unwrap(), Some(bits));
        }
    }
}

/// Wasmtime doesn't promise that a list stays a view of the memory it was in. This must be looked at
/// again when its version changes.
#[test]
fn a_list_stays_a_view_of_memory() {
    let (mut host, _) = waiting();
    let fetch = host.function("fetch").unwrap();
    let call = |host: &mut Host, size: usize| {
        let mut memory = Plain::default();
        let args = text(&mut memory, &"y".repeat(size));
        let call = host.begin(&fetch, &memory, &args).unwrap();
        host.end(call).unwrap()
    };
    let old = host.view().unwrap();
    let bytes = |host: &Host, view: &WasmList<u8>, at: usize| view.as_le_slice(&host.store)[at];
    let before = old.len();
    // The address is that of a list, whose first item is a text.
    let answer = call(&mut host, 100) as u32 as usize;
    let word = |host: &Host, view: &WasmList<u8>, at: usize| {
        u32::from_le_bytes([0, 1, 2, 3].map(|i| bytes(host, view, at + i))) as usize
    };
    let list = word(&host, &old, answer);
    let found = word(&host, &old, list);
    assert_eq!([bytes(&host, &old, found), bytes(&host, &old, found + 99)], [b'y'; 2]);
    // Memory has moved or grown after this, and the list still has the size that it had.
    call(&mut host, 1 << 24);
    assert!(host.view().unwrap().len() > before);
    assert_eq!(old.len(), before);
    assert_eq!(bytes(&host, &old, found), b'y');
}

const BYTES: &str = "package demo:bytes;
interface echo { pass: async func(data: stream<u8>) -> stream<u8>; }
world provider { export echo; }
world app { import echo; }";

/// Both ends of a stream are in the adapter. A read and a write wait for each other, and a read that
/// waits can be cancelled.
#[test]
fn bytes_go_through_streams() {
    let provider = Packages::parse(BYTES, Some("provider")).unwrap();
    let provider = build(&provider, "(ns provider) (defn ^:export pass [data] data)");
    let packages = Packages::parse(BYTES, Some("app")).unwrap();
    let mut host = Host::new(&packages, "demo:bytes/echo", &provider, |_| {}).unwrap();
    let pass = host.function("pass").unwrap();
    let (given, got) = (host.stream("pass", 0).unwrap(), host.stream("pass", 1).unwrap());
    let mut size = (0, 0);
    for round in 0..50 {
        let mut memory = Plain::default();
        let [reader, writer] = host.make(given).unwrap();
        let to = pass.room(&mut memory).unwrap();
        host.call(&pass, &mut memory, &[reader.into()], to).unwrap();
        let same = memory.data()[to as usize].into();
        let call = host.read(got, same, 100).unwrap();
        let answer = host.cancel(call).unwrap();
        // It was cancelled after no items.
        assert_eq!(host.read_bytes(answer, &mut []).unwrap(), 2);
        let data: Vec<u8> = (0..60_000).map(|i| (i * 7 + round) as u8).collect();
        let read = host.read(got, same, 50_000).unwrap();
        let write = host.write(given, writer, &data).unwrap();
        let mut found = vec![0; 60_000];
        let answer = host.end(read).unwrap();
        assert_eq!(host.read_bytes(answer, &mut found).unwrap(), 50_000 << 4);
        // A write ends once something was taken, and the rest is written again.
        let answer = host.end(write).unwrap();
        assert_eq!(host.written(answer).unwrap(), 50_000 << 4);
        let write = host.write(given, writer, &data[50_000..]).unwrap();
        let read = host.read(got, same, 50_000).unwrap();
        let answer = host.end(read).unwrap();
        assert_eq!(host.read_bytes(answer, &mut found[50_000..]).unwrap(), 10_000 << 4);
        assert!(found == data);
        let answer = host.end(write).unwrap();
        assert_eq!(host.written(answer).unwrap(), 10_000 << 4);
        host.close(given, true, writer).unwrap();
        host.close(got, false, same).unwrap();
        if round == 10 {
            size = host.sizes();
        }
        if round > 10 {
            assert_eq!(host.sizes(), size);
        }
    }
}
