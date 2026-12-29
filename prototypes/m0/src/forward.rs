//! Generates forwarding components.
//!
//! Host functions can't be called through a plain re-export, and the host can
//! only read streams whose element type it knew at compile time. Both problems
//! disappear when a small guest does the work. None of the generated code depends
//! on what the types contain: layouts are only ever passed through by pointer.
//!
//! - A sync function is exported with the same type.
//! - An async function's result is wrapped as `list<R>` with one element, because
//!   a list's memory layout is what the callee already wrote.
//! - Stream operations read and write `list<T>`, which has a stream buffer's layout.

use crate::abi::Abi;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use wasmtime::{Result, error::Context as _, format_err};
use wit_component::{ComponentEncoder, StringEncoding, embed_component_metadata};
use wit_parser::abi::{AbiVariant, WasmType};
use wit_parser::{Function, Handle, InterfaceId, Resolve, Type, TypeDefKind};

/// Named types each interface contributes to the generated world.
type Uses = BTreeMap<InterfaceId, BTreeSet<String>>;

pub fn is_async(func: &Function) -> bool {
    use wit_parser::FunctionKind::*;
    matches!(func.kind, AsyncFreestanding | AsyncMethod(_) | AsyncStatic(_))
}

/// Writes a type as WIT, recording the named types it uses.
pub fn type_text(resolve: &Resolve, ty: &Type, uses: &mut Uses) -> String {
    let Type::Id(id) = ty else {
        return match ty {
            Type::Bool => "bool",
            Type::U8 => "u8",
            Type::U16 => "u16",
            Type::U32 => "u32",
            Type::U64 => "u64",
            Type::S8 => "s8",
            Type::S16 => "s16",
            Type::S32 => "s32",
            Type::S64 => "s64",
            Type::F32 => "f32",
            Type::F64 => "f64",
            Type::Char => "char",
            Type::String => "string",
            Type::ErrorContext => "error-context",
            Type::Id(_) => unreachable!(),
        }
        .to_owned();
    };
    let def = &resolve.types[*id];
    if let (Some(name), wit_parser::TypeOwner::Interface(owner)) = (&def.name, def.owner) {
        uses.entry(owner).or_default().insert(name.clone());
        return format!("%{name}");
    }
    let mut text = |ty: &Type| type_text(resolve, ty, uses);
    match &def.kind {
        TypeDefKind::List(t) => format!("list<{}>", text(t)),
        TypeDefKind::Option(t) => format!("option<{}>", text(t)),
        TypeDefKind::Tuple(t) => {
            let items: Vec<_> = t.types.iter().map(text).collect();
            format!("tuple<{}>", items.join(", "))
        }
        TypeDefKind::Result(r) => match (&r.ok, &r.err) {
            (None, None) => "result".to_owned(),
            (Some(ok), None) => format!("result<{}>", text(ok)),
            (ok, Some(err)) => {
                let ok = ok.as_ref().map_or("_".to_owned(), &mut text);
                format!("result<{ok}, {}>", text(err))
            }
        },
        TypeDefKind::Stream(t) => match t {
            Some(t) => format!("stream<{}>", text(t)),
            None => "stream".to_owned(),
        },
        TypeDefKind::Future(t) => match t {
            Some(t) => format!("future<{}>", text(t)),
            None => "future".to_owned(),
        },
        TypeDefKind::Handle(Handle::Own(r)) => text(&Type::Id(*r)),
        TypeDefKind::Handle(Handle::Borrow(r)) => format!("borrow<{}>", text(&Type::Id(*r))),
        kind => unreachable!("anonymous {}", kind.as_str()),
    }
}

fn wasm(types: &[WasmType]) -> String {
    types
        .iter()
        .map(|t| match t {
            WasmType::I32 | WasmType::Pointer | WasmType::Length => "i32 ",
            WasmType::I64 | WasmType::PointerOrI64 => "i64 ",
            WasmType::F32 => "f32 ",
            WasmType::F64 => "f64 ",
        })
        .collect()
}

/// A bump arena that is emptied whenever no operation is in progress.
const RUNTIME: &str = r#"
  (memory (export "memory") 2)
  (global $top (mut i32) (i32.const 1024))
  (global $active (mut i32) (i32.const 0))
  (func $alloc (export "cabi_realloc")
    (param $old i32) (param $old_size i32) (param $align i32) (param $size i32) (result i32)
    (local $at i32)
    (local.set $at (i32.and
      (i32.add (global.get $top) (i32.sub (local.get $align) (i32.const 1)))
      (i32.sub (i32.const 0) (local.get $align))))
    (global.set $top (i32.add (local.get $at) (local.get $size)))
    (if (i32.gt_u (global.get $top) (i32.mul (memory.size) (i32.const 65536)))
      (then (if (i32.eq (i32.const -1) (memory.grow (i32.add (i32.const 1) (i32.div_u
          (i32.sub (global.get $top) (i32.mul (memory.size) (i32.const 65536)))
          (i32.const 65536)))))
        (then (unreachable)))))
    (memory.copy (local.get $at) (local.get $old) (local.get $old_size))
    (local.get $at))
  (func $begin (global.set $active (i32.add (global.get $active) (i32.const 1))))
  (func $reset (if (i32.eqz (global.get $active)) (then (global.set $top (i32.const 1024)))))
  (func $end
    (global.set $active (i32.sub (global.get $active) (i32.const 1)))
    (call $reset))
  ;; Waits for one waitable, remembering the operation's state for its callback.
  (func $wait (param $waitable i32) (param $state i32) (result i32)
    (local $set i32)
    (local.set $set (call $set-new))
    (call $join (local.get $waitable) (local.get $set))
    (i32.store offset=12 (local.get $state) (local.get $set))
    (call $context-set (local.get $state))
    (i32.or (i32.const 2) (i32.shl (local.get $set) (i32.const 4))))
  (func $unwait (param $waitable i32) (param $state i32)
    (call $join (local.get $waitable) (i32.const 0))
    (call $set-drop (i32.load offset=12 (local.get $state))))
"#;

const ROOT_IMPORTS: &str = r#"
  (import "$root" "[waitable-set-new]" (func $set-new (result i32)))
  (import "$root" "[waitable-set-drop]" (func $set-drop (param i32)))
  (import "$root" "[waitable-join]" (func $join (param i32 i32)))
  (import "$root" "[subtask-drop]" (func $subtask-drop (param i32)))
  (import "$root" "[context-get-0]" (func $context-get (result i32)))
  (import "$root" "[context-set-0]" (func $context-set (param i32)))
"#;

/// A borrowed resource among a function's parameters. The forwarder receives its own
/// handle for each, and must drop it before returning.
struct Borrow {
    /// The interface that defines the resource, and its name there.
    resource: (InterfaceId, String),
    /// Position among the flat parameters.
    flat: usize,
    /// Offset among the parameters when they are passed in memory.
    offset: usize,
}

/// Only borrows passed directly are found, not those inside lists or records.
fn borrows(abi: &Abi, func: &Function) -> Vec<Borrow> {
    let (mut found, mut flat, mut offset) = (Vec::new(), 0, 0_usize);
    for param in &func.params {
        offset = offset.next_multiple_of(abi.align(&param.ty));
        if let Some(TypeDefKind::Handle(Handle::Borrow(id))) = abi.kind(&param.ty) {
            let mut def = &abi.resolve.types[*id];
            while let TypeDefKind::Type(Type::Id(id)) = def.kind {
                def = &abi.resolve.types[id];
            }
            if let (Some(name), wit_parser::TypeOwner::Interface(owner)) = (&def.name, def.owner) {
                found.push(Borrow { resource: (owner, name.clone()), flat, offset });
            }
        }
        flat += abi.flat_count(&param.ty);
        offset += abi.size(&param.ty);
    }
    found
}

/// A component exporting `fn0`, `fn1`, … for the functions of `interface`, in order.
pub fn interface_component(abi: &Abi, interface: InterfaceId) -> Result<Vec<u8>> {
    let resolve = &abi.resolve;
    let module = resolve.id_of(interface).context("interface has no name")?;
    let mut uses = Uses::new();
    uses.entry(interface).or_default();
    let (mut exports, mut imports, mut code) = (String::new(), String::new(), String::new());
    let mut drops: Vec<(InterfaceId, String)> = Vec::new();

    for (i, func) in resolve.interfaces[interface].functions.values().enumerate() {
        let name = &func.name;
        let mut params: Vec<String> = Vec::new();
        for (p, param) in func.params.iter().enumerate() {
            params.push(format!("p{p}: {}", type_text(resolve, &param.ty, &mut uses)));
        }
        let result = func.result.as_ref().map(|ty| type_text(resolve, ty, &mut uses));
        let (size, align) = match &func.result {
            Some(ty) => (abi.size(ty).max(1), abi.align(ty)),
            None => (1, 1),
        };
        let alloc = format!(
            "(call $alloc (i32.const 0) (i32.const 0) (i32.const {align}) (i32.const {size}))"
        );

        let borrows = borrows(abi, func);
        let mut dropper = |borrow: &Borrow| match drops.iter().position(|r| *r == borrow.resource) {
            Some(n) => n,
            None => {
                drops.push(borrow.resource.clone());
                drops.len() - 1
            }
        };

        if !is_async(func) {
            let release: String = borrows
                .iter()
                .map(|b| format!(" (call $drop{} (local.get {}))", dropper(b), b.flat))
                .collect();
            let sig = resolve.wasm_signature(AbiVariant::GuestImport, func);
            let arrow = result.as_ref().map(|r| format!(" -> {r}")).unwrap_or_default();
            writeln!(exports, "  export fn{i}: func({}){arrow};", params.join(", "))?;
            writeln!(
                imports,
                "  (import \"{module}\" \"{name}\" (func $i{i} (param {}) (result {})))",
                wasm(&sig.params),
                wasm(&sig.results)
            )?;
            let own = sig.params.len() - sig.retptr as usize;
            let args: String = (0..own).map(|p| format!("(local.get {p})")).collect();
            let types = wasm(&sig.params[..own]);
            if sig.retptr {
                writeln!(
                    code,
                    "  (func (export \"fn{i}\") (param {types}) (result i32) (local $r i32)
    (local.set $r {alloc}) (call $i{i} {args} (local.get $r)){release} (local.get $r))
  (func (export \"cabi_post_fn{i}\") (param i32) (call $reset))"
                )?;
            } else {
                let results = wasm(&sig.results);
                writeln!(
                    code,
                    "  (func (export \"fn{i}\") (param {types}) (result {results}) (call $i{i} {args}){release})
  (func (export \"cabi_post_fn{i}\") (param {results}) (call $reset))"
                )?;
            }
            continue;
        }

        let sig = resolve.wasm_signature(AbiVariant::GuestImportAsync, func);
        // Too many parameters to pass flat: take them as a one-element list, which
        // puts them in memory exactly as the import wants them.
        let (params, core_params, args) = if sig.indirect_params {
            let types: Vec<_> = params.iter().map(|p| p.split_once(": ").unwrap().1).collect();
            let list = format!("args: list<tuple<{}>>", types.join(", "));
            (list, "i32 i32".to_owned(), "(local.get 0)".to_owned())
        } else {
            let own = &sig.params[..sig.params.len() - sig.retptr as usize];
            let args = (0..own.len()).map(|p| format!("(local.get {p})")).collect();
            (params.join(", "), wasm(own), args)
        };
        let arrow = result.as_ref().map(|r| format!(" -> list<{r}>")).unwrap_or_default();
        writeln!(exports, "  export fn{i}: async func({params}){arrow};")?;
        writeln!(
            imports,
            "  (import \"{module}\" \"[async-lower]{name}\" (func $i{i} (param {}) (result i32)))
  (import \"[export]$root\" \"[task-return]fn{i}\" (func $r{i} (param {})))",
            wasm(&sig.params),
            if result.is_some() { "i32 i32" } else { "" },
        )?;
        let (ret_arg, ret) = match result {
            Some(_) => ("(i32.load (local.get $s))", "(i32.load (local.get $s)) (i32.const 1)"),
            None => ("", ""),
        };
        // State: result pointer, subtask, unused, waitable set, borrowed handles.
        let (mut save, mut release) = (String::new(), String::new());
        for (n, b) in borrows.iter().enumerate() {
            let at = 16 + 4 * n;
            let handle = match sig.indirect_params {
                true => format!("(i32.load offset={} (local.get 0))", b.offset),
                false => format!("(local.get {})", b.flat),
            };
            write!(save, "(i32.store offset={at} (local.get $s) {handle})")?;
            write!(release, "(call $drop{} (i32.load offset={at} (local.get $s)))", dropper(b))?;
        }
        let state_size = 16 + 4 * borrows.len();
        writeln!(
            code,
            "  (func $d{i} (param $s i32) (result i32)
    {release}
    (call $r{i} {ret}) (call $end) (i32.const 0))
  (func (export \"[async-lift]fn{i}\") (param {core_params}) (result i32)
    (local $s i32) (local $status i32)
    (call $begin)
    (local.set $s (call $alloc (i32.const 0) (i32.const 0) (i32.const 4) (i32.const {state_size})))
    {save}
    (i32.store (local.get $s) {alloc})
    (local.set $status (call $i{i} {args} {ret_arg}))
    (if (i32.eq (i32.and (local.get $status) (i32.const 15)) (i32.const 2))
      (then (return (call $d{i} (local.get $s)))))
    (i32.store offset=4 (local.get $s) (i32.shr_u (local.get $status) (i32.const 4)))
    (call $wait (i32.load offset=4 (local.get $s)) (local.get $s)))
  (func (export \"[callback][async-lift]fn{i}\") (param $event i32) (param $index i32) (param $state i32) (result i32)
    (local $s i32)
    (local.set $s (call $context-get))
    ;; Still starting or running: keep waiting.
    (if (i32.ne (local.get $state) (i32.const 2))
      (then (return (i32.or (i32.const 2)
        (i32.shl (i32.load offset=12 (local.get $s)) (i32.const 4))))))
    (call $unwait (local.get $index) (local.get $s))
    (call $subtask-drop (local.get $index))
    (call $d{i} (local.get $s)))"
        )?;
    }
    for (n, (owner, name)) in drops.iter().enumerate() {
        let module = resolve.id_of(*owner).context("interface has no name")?;
        writeln!(
            imports,
            "  (import \"{module}\" \"[resource-drop]{name}\" (func $drop{n} (param i32)))"
        )?;
    }
    build(abi, &uses, &exports, &imports, &code)
        .with_context(|| format!("forwarding component for {module}"))
}

/// A component with the operations on streams of `elem`.
pub fn stream_component(abi: &Abi, elem: &Type) -> Result<Vec<u8>> {
    let mut uses = Uses::new();
    let t = type_text(&abi.resolve, elem, &mut uses);
    let (size, align) = (abi.size(elem), abi.align(elem));
    // `open` and `take` convert between a stream and its handle in this component.
    // `create` returns both ends' handles packed, as `stream.new` does.
    let exports = format!(
        "  export open: func(s: stream<{t}>) -> u32;
  export take: func(h: u32) -> stream<{t}>;
  export create: func() -> u64;
  export read: async func(h: u32, max: u32) -> tuple<list<{t}>, u32>;
  export write: async func(h: u32, items: list<{t}>) -> u32;
  export close: func(h: u32);
  export close-writer: func(h: u32);
"
    );
    let imports = r#"
  (import "[export]$root" "[stream-new-0]open" (func $new (result i64)))
  (import "[export]$root" "[async-lower][stream-read-0]open" (func $read (param i32 i32 i32) (result i32)))
  (import "[export]$root" "[async-lower][stream-write-0]open" (func $write (param i32 i32 i32) (result i32)))
  (import "[export]$root" "[stream-drop-readable-0]open" (func $close (param i32)))
  (import "[export]$root" "[stream-drop-writable-0]open" (func $close-writer (param i32)))
  (import "[export]$root" "[task-return]read" (func $read-return (param i32 i32 i32)))
  (import "[export]$root" "[task-return]write" (func $write-return (param i32)))
"#;
    // State: buffer, unused, unused, waitable set.
    let code = format!(
        r#"
  (export "close" (func $close))
  (export "close-writer" (func $close-writer))
  (func (export "open") (param i32) (result i32) (local.get 0))
  (func (export "take") (param i32) (result i32) (local.get 0))
  (func (export "create") (result i64) (call $new))
  (func $read-done (param $s i32) (param $code i32) (result i32)
    (call $read-return (i32.load (local.get $s))
      (i32.shr_u (local.get $code) (i32.const 4))
      (i32.and (local.get $code) (i32.const 15)))
    (call $end) (i32.const 0))
  (func (export "[async-lift]read") (param $h i32) (param $max i32) (result i32)
    (local $s i32) (local $code i32)
    (call $begin)
    (local.set $s (call $alloc (i32.const 0) (i32.const 0) (i32.const 4) (i32.const 16)))
    (i32.store (local.get $s) (call $alloc (i32.const 0) (i32.const 0) (i32.const {align})
      (i32.mul (local.get $max) (i32.const {size}))))
    (local.set $code (call $read (local.get $h) (i32.load (local.get $s)) (local.get $max)))
    (if (i32.eq (local.get $code) (i32.const -1))
      (then (return (call $wait (local.get $h) (local.get $s)))))
    (call $read-done (local.get $s) (local.get $code)))
  (func (export "[callback][async-lift]read") (param i32) (param $h i32) (param $code i32) (result i32)
    (call $unwait (local.get $h) (call $context-get))
    (call $read-done (call $context-get) (local.get $code)))
  (func $write-done (param $code i32) (result i32)
    (call $write-return (local.get $code)) (call $end) (i32.const 0))
  (func (export "[async-lift]write") (param $h i32) (param $ptr i32) (param $len i32) (result i32)
    (local $s i32) (local $code i32)
    (call $begin)
    (local.set $s (call $alloc (i32.const 0) (i32.const 0) (i32.const 4) (i32.const 16)))
    (local.set $code (call $write (local.get $h) (local.get $ptr) (local.get $len)))
    (if (i32.eq (local.get $code) (i32.const -1))
      (then (return (call $wait (local.get $h) (local.get $s)))))
    (call $write-done (local.get $code)))
  (func (export "[callback][async-lift]write") (param i32) (param $h i32) (param $code i32) (result i32)
    (call $unwait (local.get $h) (call $context-get))
    (call $write-done (local.get $code)))
"#
    );
    build(abi, &uses, &exports, imports, &code).with_context(|| format!("stream component for {t}"))
}

fn build(abi: &Abi, uses: &Uses, exports: &str, imports: &str, code: &str) -> Result<Vec<u8>> {
    let mut world = "package abel:forward;\nworld forward {\n".to_owned();
    for (interface, names) in uses {
        let id = abi.resolve.id_of(*interface).context("interface has no name")?;
        writeln!(world, "  import {id};")?;
        if !names.is_empty() {
            let names: Vec<_> = names.iter().map(|n| format!("%{n}")).collect();
            writeln!(world, "  use {id}.{{{}}};", names.join(", "))?;
        }
    }
    world.push_str(exports);
    world.push_str("}\n");
    let mut resolve = abi.resolve.clone();
    let package =
        resolve.push_source("forward.wit", &world).map_err(|e| format_err!("{e:?}\n{world}"))?;
    let id = resolve.packages[package].worlds["forward"];
    let module = format!("(module {ROOT_IMPORTS} {imports} {RUNTIME} {code})");
    let mut module = wat::parse_str(&module)?;
    encode(&mut module, &resolve, id)
}

/// Wraps a core module as a component for `world`.
pub fn encode(
    module: &mut Vec<u8>,
    resolve: &Resolve,
    world: wit_parser::WorldId,
) -> Result<Vec<u8>> {
    let error = |e| format_err!("{e:?}");
    embed_component_metadata(module, resolve, world, StringEncoding::UTF8).map_err(error)?;
    ComponentEncoder::default()
        .validate(true)
        .module(module)
        .map_err(error)?
        .encode()
        .map_err(error)
}
