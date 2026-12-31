//! Components through which the host makes async calls that it can cancel.
//!
//! Once the host has called a function of a component, it can't cancel the call. A
//! component can cancel the calls that it makes, though. So for each interface with async
//! functions there is a small component with similar functions. Each of them calls the
//! real one, and at the same time `stop`, which the host provides. `stop` returns only if
//! the call must be cancelled. The one that is still running after the other is cancelled.
//!
//! Another kind of component calls functions that aren't async, because the host can call
//! those of a component, but not those that it defines for one.
//!
//! Such a component never looks at the values that it passes on. Results are returned as
//! a list with one item, or none if the call was cancelled, because a list is only the
//! address of what the call left in memory. Arguments that have to be in memory are passed
//! as a list too.

use abel_wit::Packages;
use std::collections::BTreeMap;
use std::fmt::Write;
use wasmtime::{Result, format_err};
use wit_component::{ComponentEncoder, StringEncoding, embed_component_metadata};
use wit_parser::abi::{AbiVariant, FlatTypes, WasmType};
use wit_parser::{
    Function, FunctionKind, Handle, Int, Resolve, SizeAlign, Type, TypeDefKind, TypeId, TypeOwner,
    WorldItem,
};

/// The interface of `stop`.
pub const SIGNAL: &str = "abel:caller/signal";
/// The module of functions that belong to a world.
const ROOT: &str = "$root";

pub struct Caller {
    pub bytes: Vec<u8>,
    /// The interface that it exports.
    pub interface: String,
    pub functions: BTreeMap<String, Shape>,
}

/// How to call one of its functions. The first argument is the number of the call.
#[derive(Clone, Copy, Debug)]
pub struct Shape {
    /// Its functions have numbers, because not every name can be used again, such as those of methods.
    number: usize,
    /// Whether the others are in a list with one tuple.
    pub in_memory: bool,
    /// Whether the item in the resulting list means something.
    pub has_result: bool,
}

impl Shape {
    /// The name of the function for it.
    pub fn name(&self) -> String {
        format!("call{}", self.number)
    }
}

/// The names of types that belong to interfaces, by those and their names there.
#[derive(Default)]
pub struct Names {
    all: BTreeMap<(String, String), String>,
    pub has_resources: bool,
}

impl Names {
    /// What makes the names known to an interface or world.
    pub fn uses(&self) -> String {
        let all = self.all.iter();
        all.map(|((interface, name), own)| format!("  use {interface}.{{%{name} as {own}}};\n"))
            .collect()
    }

    /// Writes a type in WIT, or returns `None` for one that Abel can't pass.
    pub fn show(&mut self, resolve: &Resolve, ty: &Type) -> Option<String> {
        let Type::Id(id) = ty else {
            return match ty {
                Type::ErrorContext => None,
                _ => Some(format!("{ty:?}").to_lowercase()),
            };
        };
        let def = &resolve.types[*id];
        let mut all = |types: &[Type]| -> Option<String> {
            let all: Option<Vec<_>> = types.iter().map(|ty| self.show(resolve, ty)).collect();
            Some(all?.join(", "))
        };
        Some(match &def.kind {
            TypeDefKind::Type(ty) => self.show(resolve, ty)?,
            TypeDefKind::List(item) => format!("list<{}>", all(&[*item])?),
            TypeDefKind::Option(some) => format!("option<{}>", all(&[*some])?),
            TypeDefKind::Tuple(tuple) => format!("tuple<{}>", all(&tuple.types)?),
            TypeDefKind::Result(result) => match (result.ok, result.err) {
                (None, None) => "result".into(),
                (Some(ok), None) => format!("result<{}>", all(&[ok])?),
                (None, Some(err)) => format!("result<_, {}>", all(&[err])?),
                (Some(ok), Some(err)) => format!("result<{}>", all(&[ok, err])?),
            },
            TypeDefKind::Stream(None) => "stream".into(),
            TypeDefKind::Future(None) => "future".into(),
            TypeDefKind::Stream(Some(item)) => format!("stream<{}>", all(&[*item])?),
            TypeDefKind::Future(Some(item)) => format!("future<{}>", all(&[*item])?),
            TypeDefKind::Handle(Handle::Own(id)) => self.show(resolve, &Type::Id(*id))?,
            TypeDefKind::Handle(Handle::Borrow(id)) => {
                format!("borrow<{}>", self.show(resolve, &Type::Id(*id))?)
            }
            TypeDefKind::Record(_)
            | TypeDefKind::Variant(_)
            | TypeDefKind::Enum(_)
            | TypeDefKind::Flags(_)
            | TypeDefKind::Resource => {
                self.has_resources |= matches!(def.kind, TypeDefKind::Resource);
                let TypeOwner::Interface(interface) = def.owner else { return None };
                let key = (resolve.id_of(interface)?, def.name.clone()?);
                let next = format!("t{}", self.all.len());
                self.all.entry(key).or_insert(next).clone()
            }
            _ => return None,
        })
    }
}

fn is_free(function: &Function) -> bool {
    matches!(function.kind, FunctionKind::Freestanding | FunctionKind::AsyncFreestanding)
}

fn core_type(ty: &WasmType) -> &'static str {
    match ty {
        WasmType::I64 | WasmType::PointerOrI64 => "i64",
        WasmType::F32 => "f32",
        WasmType::F64 => "f64",
        WasmType::I32 | WasmType::Pointer | WasmType::Length => "i32",
    }
}

/// The functions that can be imported from an interface or, without one, a world.
pub fn functions_of<'r>(resolve: &'r Resolve, module: &str) -> Vec<&'r Function> {
    let mut found: Vec<&Function> = Vec::new();
    if module == ROOT {
        let items = resolve.worlds.iter().flat_map(|(_, world)| world.imports.values());
        for item in items {
            if let WorldItem::Function(function) = item
                && found.iter().all(|known| known.name != function.name)
            {
                found.push(function);
            }
        }
    } else {
        let is_same = |id| resolve.id_of(id).as_deref() == Some(module);
        let interface = resolve.interfaces.iter().find(|(id, _)| is_same(*id));
        found.extend(interface.iter().flat_map(|(_, interface)| interface.functions.values()));
    }
    found
}

/// The module of a resource, and the name of the function there that drops one.
fn drop_function(resolve: &Resolve, mut id: TypeId) -> Option<(String, String)> {
    while let TypeDefKind::Type(Type::Id(other)) = resolve.types[id].kind {
        id = other;
    }
    let def = &resolve.types[id];
    let TypeOwner::Interface(interface) = def.owner else { return None };
    Some((resolve.id_of(interface)?, format!("[resource-drop]{}", def.name.as_ref()?)))
}

/// Drops what the arguments of a call own if it was cancelled before it started.
struct Dropper<'a> {
    resolve: &'a Resolve,
    sizes: &'a SizeAlign,
    /// The module and name of the function that is called.
    function: (&'a str, &'a str),
    /// The functions that drop something.
    drops: &'a mut Vec<(String, String)>,
    /// How many streams and futures came before, which are numbered.
    channels: usize,
    /// What the addresses are relative to, if the arguments are in memory. Otherwise each of
    /// the flat ones has eight bytes.
    in_memory: bool,
    code: String,
}

/// Returns the number of a function, which is new or known.
fn number_of(drops: &mut Vec<(String, String)>, drop: (String, String)) -> usize {
    drops.iter().position(|known| *known == drop).unwrap_or_else(|| {
        drops.push(drop);
        drops.len() - 1
    })
}

impl Dropper<'_> {
    fn flat_size(&self, ty: &Type) -> usize {
        let mut storage = [WasmType::I32; 64];
        let mut parts = FlatTypes::new(&mut storage);
        match self.resolve.push_flat(ty, &mut parts) {
            true => 8 * parts.to_vec().len(),
            false => 0,
        }
    }

    fn fields(&mut self, types: &[Type], mut at: usize) {
        let offsets: Vec<_> = self.sizes.field_offsets(types).into_iter().map(|(o, _)| o).collect();
        for (ty, offset) in types.iter().zip(offsets) {
            if self.in_memory {
                self.add(ty, at + offset.size_wasm32());
            } else {
                self.add(ty, at);
                at += self.flat_size(ty);
            }
        }
    }

    fn cases(&mut self, tag: Int, cases: &[Option<Type>], at: usize) {
        let payload = match self.in_memory {
            true => {
                at + self.sizes.payload_offset(tag, cases.iter().map(Option::as_ref)).size_wasm32()
            }
            false => at + 8,
        };
        let load = match (self.in_memory, tag) {
            (true, Int::U8) => "i32.load8_u",
            (true, Int::U16) => "i32.load16_u",
            _ => "i32.load",
        };
        for (index, ty) in cases.iter().enumerate() {
            let Some(ty) = ty else { continue };
            let before = std::mem::take(&mut self.code);
            self.add(ty, payload);
            let inside = std::mem::replace(&mut self.code, before);
            if !inside.is_empty() {
                self.code += &format!(
                    "(if (i32.eq ({load} offset={at} (local.get $args)) (i32.const {index}))
                       (then {inside}))"
                );
            }
        }
    }

    fn drop(&mut self, function: (String, String), at: usize) {
        let number = number_of(self.drops, function);
        self.code += &format!("(call $drop{number} (i32.load offset={at} (local.get $args)))");
    }

    /// Adds the code for a value at an address.
    fn add(&mut self, ty: &Type, at: usize) {
        let Type::Id(id) = ty else { return };
        let resolve = self.resolve;
        match &resolve.types[*id].kind {
            TypeDefKind::Type(ty) => self.add(ty, at),
            TypeDefKind::Handle(Handle::Own(id)) => {
                if let Some(function) = drop_function(resolve, *id) {
                    self.drop(function, at);
                }
            }
            kind @ (TypeDefKind::Stream(_) | TypeDefKind::Future(_)) => {
                let kind = if matches!(kind, TypeDefKind::Stream(_)) { "stream" } else { "future" };
                let (module, name) = self.function;
                let name = format!("[{kind}-drop-readable-{}]{name}", self.channels);
                self.channels += 1;
                self.drop((module.to_owned(), name), at);
            }
            TypeDefKind::Record(record) => {
                self.fields(&record.fields.iter().map(|field| field.ty).collect::<Vec<_>>(), at);
            }
            TypeDefKind::Tuple(tuple) => self.fields(&tuple.types, at),
            TypeDefKind::Variant(variant) => {
                let cases: Vec<_> = variant.cases.iter().map(|case| case.ty).collect();
                self.cases(variant.tag(), &cases, at);
            }
            TypeDefKind::Option(ty) => self.cases(Int::U8, &[None, Some(*ty)], at),
            TypeDefKind::Result(result) => self.cases(Int::U8, &[result.ok, result.err], at),
            // Abel supports no others with something that must be dropped.
            _ => {}
        }
    }
}

/// The resource that a parameter borrows, as the module and name of the function to drop it.
fn borrowed(resolve: &Resolve, ty: &Type) -> Option<(String, String)> {
    let Type::Id(id) = ty else { return None };
    match &resolve.types[*id].kind {
        TypeDefKind::Type(ty) => borrowed(resolve, ty),
        TypeDefKind::Handle(Handle::Borrow(id)) => drop_function(resolve, *id),
        _ => None,
    }
}

/// Makes the component for some functions of an interface, either the async ones or the
/// others, unless it has none of them. `number` tells it from others.
pub fn caller(
    packages: &Packages,
    module: &str,
    number: usize,
    is_async: bool,
    is_wanted: impl Fn(&str) -> bool,
) -> Result<Option<Caller>> {
    let resolve = packages.resolve();
    let own = format!("{}{number}", if is_async { "calls" } else { "forwards" });
    let interface = format!("abel:caller/{own}");
    let mut sizes = SizeAlign::default();
    sizes.fill(resolve);
    let (mut names, mut shapes) = (Names::default(), BTreeMap::new());
    let (mut signatures, mut imported, mut code) = (String::new(), String::new(), String::new());
    let mut imports = String::new();
    let all = functions_of(resolve, module).into_iter();
    let mut drops: Vec<(String, String)> = Vec::new();
    let all = all.filter(|f| f.kind.is_async() == is_async && (module != ROOT || is_free(f)));
    for function in all.filter(|f| is_wanted(&f.name)) {
        let name = &function.name;
        let params = function.params.iter().map(|param| names.show(resolve, &param.ty));
        let params: Option<Vec<_>> = params.collect();
        let result = function.result.as_ref().map(|ty| names.show(resolve, ty));
        let (Some(params), false) = (params, result == Some(None)) else { continue };
        let result = result.flatten();
        let variant = match is_async {
            true => AbiVariant::GuestImportAsync,
            false => AbiVariant::GuestImport,
        };
        let abi = resolve.wasm_signature(variant, function);
        let shape = Shape {
            number: shapes.len(),
            in_memory: is_async && abi.indirect_params,
            has_result: result.is_some(),
        };
        let own_name = shape.name();
        let own_params = match shape.in_memory {
            true => format!("all: list<tuple<{}>>", params.join(", ")),
            false => {
                let params = params.iter().enumerate();
                params.map(|(i, ty)| format!("p{i}: {ty}")).collect::<Vec<_>>().join(", ")
            }
        };
        let item = result.as_deref().unwrap_or("u8");
        match (is_async, &result) {
            (true, _) => writeln!(
                signatures,
                "  {own_name}: async func(ticket: u32, {own_params}) -> list<{item}>;"
            )?,
            (false, Some(ty)) => writeln!(signatures, "  {own_name}: func({own_params}) -> {ty};")?,
            (false, None) => writeln!(signatures, "  {own_name}: func({own_params});")?,
        }
        if module == ROOT {
            let params = params.iter().enumerate().map(|(i, ty)| format!("p{i}: {ty}"));
            let result = result.iter().map(|ty| format!(" -> {ty}")).collect::<String>();
            let params = params.collect::<Vec<_>>().join(", ");
            let kind = if is_async { "async func" } else { "func" };
            writeln!(imports, "  import %{name}: {kind}({params}){result};")?;
        }
        let index = shape.number;
        let mut core: Vec<_> = abi.params.iter().map(core_type).collect();
        let core_params = core.join(" ");
        if is_async {
            writeln!(
                imported,
                r#"(import "{module}" "[async-lower]{name}"
                  (func $call{index} (param {core_params}) (result i32)))
                (import "[export]{interface}" "[task-return]{own_name}"
                  (func $return{index} (param i32 i32)))"#,
            )?;
        }
        if abi.retptr {
            core.pop();
        }
        let mut passed = String::new();
        for i in 0..core.len() {
            write!(passed, "(local.get $p{i}) ")?;
        }
        if abi.retptr {
            passed += "(i32.add (local.get $call) (i32.const 16))";
        }
        let mut params = String::new();
        for (i, ty) in core.iter().enumerate() {
            write!(params, "(param $p{i} {ty}) ")?;
        }
        if shape.in_memory {
            params += "(param $length i32)";
        }
        let size = function.result.as_ref().map_or(0, |ty| sizes.size(ty).size_wasm32());
        // Handles that are borrowed must be dropped before the function returns. Until then,
        // they are kept after the result.
        let kept = 16 + size.next_multiple_of(4);
        let (mut keep, mut give_back, mut count) = (String::new(), String::new(), 0);
        let types: Vec<_> = function.params.iter().map(|param| param.ty).collect();
        let offsets = sizes.field_offsets(&types);
        let mut flat = 0;
        for (ty, (offset, _)) in types.iter().zip(offsets) {
            let mut storage = [WasmType::I32; 64];
            let mut parts = FlatTypes::new(&mut storage);
            let is_flat = resolve.push_flat(ty, &mut parts);
            let at = flat;
            flat += if is_flat { parts.to_vec().len() } else { 0 };
            let Some(drop) = borrowed(resolve, ty) else { continue };
            let known = number_of(&mut drops, drop);
            let handle = match abi.indirect_params {
                true => format!("(i32.load offset={} (local.get $p0))", offset.size_wasm32()),
                false => format!("(local.get $p{at})"),
            };
            let place = kept + 4 * count;
            count += 1;
            write!(keep, "(i32.store offset={place} (local.get $call) {handle})")?;
            write!(give_back, "(call $drop{known} (i32.load offset={place} (local.get $call)))")?;
        }
        // The others are the callee's once it has started.
        let args = (kept + 4 * count).next_multiple_of(8);
        let mut dropper = Dropper {
            resolve,
            sizes: &sizes,
            function: (module, name),
            drops: &mut drops,
            channels: 0,
            in_memory: abi.indirect_params,
            code: String::new(),
        };
        dropper.fields(&types, if abi.indirect_params { 0 } else { args });
        let mut end = args;
        let mut drop_args = String::new();
        if is_async && !dropper.code.is_empty() {
            for (i, ty) in core.iter().enumerate() {
                write!(keep, "({ty}.store offset={end} (local.get $call) (local.get $p{i}))")?;
                end += 8;
            }
            let base = match abi.indirect_params {
                true => format!("(i32.load offset={args} (local.get $call))"),
                false => "(local.get $call)".to_owned(),
            };
            drop_args = format!(
                "(if (i32.load offset=12 (local.get $call))
                   (then (local.set $args {base}) {}))",
                dropper.code
            );
        }
        let size = end - 16;
        if !is_async {
            let (results, returned) = match (&abi.results[..], abi.retptr) {
                ([ty], _) => {
                    (format!("(result {})", core_type(ty)), format!("(result {})", core_type(ty)))
                }
                (_, true) => (String::new(), "(result i32)".to_owned()),
                _ => (String::new(), String::new()),
            };
            writeln!(
                imported,
                r#"(import "{module}" "{name}" (func $call{index} (param {core_params}) {results}))"#
            )?;
            // A result in memory is there until the caller has read it.
            let (last, post) = match abi.retptr {
                true => (
                    "(i32.add (local.get $call) (i32.const 16))",
                    format!(
                        r#"(func (export "cabi_post_{interface}#{own_name}") (param i32)
                          (drop (call $end)))"#
                    ),
                ),
                false => ("(drop (call $end))", String::new()),
            };
            writeln!(
                code,
                r#"(func (export "{interface}#{own_name}") {params} {returned}
                  (local $call i32)
                  (local.set $call (call $begin (i32.const {size})))
                  {keep}
                  (call $call{index} {passed})
                  {give_back}
                  {last})
                {post}"#
            )?;
            shapes.insert(name.clone(), shape);
            continue;
        }
        writeln!(
            code,
            r#"(func (export "[async-lift]{interface}#{own_name}")
              (param $ticket i32) {params} (result i32)
              (local $call i32) (local $status i32)
              (local.set $call (call $begin (i32.const {size})))
              {keep}
              (local.set $status (call $call{index} {passed}))
              (if (i32.eq (i32.and (local.get $status) (i32.const 15)) (i32.const 2))
                (then
                  {give_back}
                  (call $return{index}
                    (i32.add (local.get $call) (i32.const 16)) (i32.const 1))
                  (return (call $end))))
              (call $wait (local.get $call)
                (i32.shr_u (local.get $status) (i32.const 4)) (local.get $ticket)))
            (func (export "[callback][async-lift]{interface}#{own_name}")
              (param $event i32) (param $index i32) (param $state i32) (result i32)
              (local $call i32) (local $count i32) (local $args i32)
              (local.set $call (call $context-get))
              (if (i32.ne (local.get $state) (i32.const 2))
                (then (return (call $keep-waiting (local.get $call)))))
              (local.set $count (call $finish (local.get $call) (local.get $index)))
              {drop_args}
              {give_back}
              (call $return{index}
                (i32.add (local.get $call) (i32.const 16)) (local.get $count))
              (call $end))"#,
        )?;
        shapes.insert(name.clone(), shape);
    }
    if shapes.is_empty() {
        return Ok(None);
    }
    for (index, (module, name)) in drops.iter().enumerate() {
        writeln!(imported, r#"(import "{module}" "{name}" (func $drop{index} (param i32)))"#)?;
    }
    if module != ROOT {
        writeln!(imports, "  import {module};")?;
    }
    let uses = names.uses();
    let world_uses = if module == ROOT { &uses[..] } else { "" };
    let wit = format!(
        "package abel:caller;
interface signal {{ stop: async func(ticket: u32); }}
interface {own} {{\n{uses}{signatures}}}
world caller {{\n  import signal;\n{world_uses}{imports}  export {own};\n}}"
    );
    let wat = format!("(module\n{imported}\n{SHARED}\n{code})");
    let fail = |what: &str, error: String| {
        format_err!("can't make a caller for `{module}`: {what}: {error}")
    };
    let mut resolve = resolve.clone();
    let package =
        resolve.push_source("caller.wit", &wit).map_err(|e| fail("its WIT", format!("{e:?}")))?;
    let world = resolve
        .select_world(&[package], Some("caller"))
        .map_err(|e| fail("its world", format!("{e:#}")))?;
    let mut wasm = wat::parse_str(&wat).map_err(|e| fail("its code", e.to_string()))?;
    let bytes = embed_component_metadata(&mut wasm, &resolve, world, StringEncoding::UTF8)
        .and_then(|()| ComponentEncoder::default().validate(true).module(&wasm)?.encode())
        .map_err(|e| fail("encoding", format!("{e:#}")))?;
    Ok(Some(Caller { bytes, interface, functions: shapes }))
}

/// What the functions have in common. Memory is free again when no call is active, which
/// suits a prompt.
///
/// For each call there are the set of what it waits for, the call and `stop`, whether it was
/// cancelled before it started, and from byte 16 the result.
pub const SHARED: &str = r#"
  (import "abel:caller/signal" "[async-lower]stop" (func $stop (param i32) (result i32)))
  (import "$root" "[waitable-set-new]" (func $set-new (result i32)))
  (import "$root" "[waitable-set-drop]" (func $set-drop (param i32)))
  (import "$root" "[waitable-join]" (func $join (param i32 i32)))
  (import "$root" "[subtask-cancel]" (func $cancel (param i32) (result i32)))
  (import "$root" "[subtask-drop]" (func $drop (param i32)))
  (import "$root" "[context-get-0]" (func $context-get (result i32)))
  (import "$root" "[context-set-0]" (func $context-set (param i32)))
  (memory (export "memory") 1)
  (global $top (mut i32) (i32.const 1024))
  (global $active (mut i32) (i32.const 0))
  (global $base (mut i32) (i32.const 1024))
  (func $allocate (export "cabi_realloc")
    (param $old i32) (param $old-size i32) (param $align i32) (param $size i32) (result i32)
    (local $at i32) (local $end i64)
    (local.set $at (i32.and
      (i32.add (global.get $top) (i32.sub (local.get $align) (i32.const 1)))
      (i32.sub (i32.const 0) (local.get $align))))
    (local.set $end
      (i64.add (i64.extend_i32_u (local.get $at)) (i64.extend_i32_u (local.get $size))))
    (if (i64.gt_u (local.get $end) (i64.shl (i64.extend_i32_u (memory.size)) (i64.const 16)))
      (then
        (if (i32.eq (i32.const -1)
              (memory.grow (i32.wrap_i64 (i64.shr_u
                (i64.sub (i64.add (local.get $end) (i64.const 65535))
                  (i64.shl (i64.extend_i32_u (memory.size)) (i64.const 16)))
                (i64.const 16)))))
          (then (unreachable)))))
    (global.set $top (i32.wrap_i64 (local.get $end)))
    (memory.copy (local.get $at) (local.get $old) (local.get $old-size))
    (local.get $at))
  (func $begin (param $size i32) (result i32)
    (global.set $active (i32.add (global.get $active) (i32.const 1)))
    (call $allocate (i32.const 0) (i32.const 0) (i32.const 8)
      (i32.add (local.get $size) (i32.const 16))))
  (func $end (result i32)
    (global.set $active (i32.sub (global.get $active) (i32.const 1)))
    (if (i32.eqz (global.get $active)) (then (global.set $top (global.get $base))))
    (i32.const 0))
  (func $keep-waiting (param $call i32) (result i32)
    (i32.or (i32.const 2) (i32.shl (i32.load (local.get $call)) (i32.const 4))))
  (func $wait (param $call i32) (param $task i32) (param $ticket i32) (result i32)
    (call $context-set (local.get $call))
    (i32.store (local.get $call) (call $set-new))
    (i32.store offset=4 (local.get $call) (local.get $task))
    ;; The host never returns from `stop` at once.
    (i32.store offset=8 (local.get $call)
      (i32.shr_u (call $stop (local.get $ticket)) (i32.const 4)))
    (call $join (i32.load offset=4 (local.get $call)) (i32.load (local.get $call)))
    (call $join (i32.load offset=8 (local.get $call)) (i32.load (local.get $call)))
    (call $keep-waiting (local.get $call)))
  ;; Ends both, given which one has returned. Returns whether there is a result.
  (func $finish (param $call i32) (param $done i32) (result i32)
    (local $other i32) (local $is-stopped i32) (local $state i32)
    (local.set $is-stopped
      (i32.eq (local.get $done) (i32.load offset=8 (local.get $call))))
    (local.set $other
      (select (i32.load offset=4 (local.get $call)) (i32.load offset=8 (local.get $call))
        (local.get $is-stopped)))
    (call $join (local.get $other) (i32.const 0))
    (local.set $state (call $cancel (local.get $other)))
    (call $join (local.get $done) (i32.const 0))
    (call $drop (local.get $done))
    (call $drop (local.get $other))
    (i32.store offset=12 (local.get $call)
      (i32.and (local.get $is-stopped) (i32.eq (local.get $state) (i32.const 3))))
    (call $set-drop (i32.load (local.get $call)))
    ;; The call can have returned before it was cancelled.
    (i32.or (i32.eqz (local.get $is-stopped)) (i32.eq (local.get $state) (i32.const 2))))
"#;
