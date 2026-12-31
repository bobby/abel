//! Components that hold the ends of streams and futures for a session.
//!
//! The host could read and write a stream only if it knew the type of its items when it was
//! compiled. So for each type there is a small component that does it instead, and
//! exchanges lists with the host. A list and what a stream's operations use have the same
//! layout, so it only needs the size of an item.
//!
//! A session's code calls the same operations as a component's, but knows each end by a
//! number of the session. An operation never returns at once. Until it is done it is a call
//! like those of async imports, and it is cancelled in the same way (see `caller.rs`).

use crate::bridge::{Layout, Memory, Part, Signature};
use crate::caller::{Names, SHARED, functions_of};
use crate::calls::{Expected, New, Signal};
use crate::host::{Host, Running};
use crate::prelude;
use abel_compiler::wit::Import;
use abel_wit::Packages;
use std::collections::HashSet;
use std::sync::Arc;
use wasmtime::component::{Func, Val};
use wasmtime::{Result, format_err};
use wit_component::{ComponentEncoder, StringEncoding, embed_component_metadata};
use wit_parser::{SizeAlign, TypeDefKind};

/// The operations for one type.
pub struct Flow {
    pub is_future: bool,
    /// How an item is laid out, if it has data.
    item: Option<Layout>,
    adopt: Func,
    release: Func,
    make: Func,
    read: Func,
    write: Func,
    drops: [Func; 2],
}

/// An end that the session has.
pub struct End {
    pub flow: Arc<Flow>,
    /// Its number in the component.
    pub handle: u32,
    pub is_writer: bool,
}

/// The results of operations, as the canonical ABI has them.
pub const CANCELLED: u32 = 2;
/// The events for the end of an operation: those for futures are higher by 2.
const EVENT_READ: i32 = 2;
const EVENT_WRITE: i32 = 3;

/// What an operation that is done leaves behind.
pub struct Done {
    pub event: i32,
    pub code: u32,
    items: Vec<Val>,
}

impl Done {
    pub fn new(is_future: bool, value: &mut Val) -> Self {
        let kind = 2 * i32::from(is_future);
        match value {
            Val::Tuple(parts) => {
                let [Val::List(items), Val::U32(code)] = &mut parts[..] else { unreachable!() };
                Self { event: EVENT_READ + kind, code: *code, items: std::mem::take(items) }
            }
            Val::U32(code) => Self { event: EVENT_WRITE + kind, code: *code, items: Vec::new() },
            _ => unreachable!("the component returns nothing else"),
        }
    }
}

/// A component's text for a kind of stream or future, which also identifies it.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Source {
    is_future: bool,
    /// The type of the items in WIT, if they have data, and where its names are from.
    item: Option<String>,
    uses: String,
    size: u32,
    /// Whether items have resources, which only the components that share them can pass on.
    pub has_resources: bool,
}

/// The streams and futures in the type of a function, in the order of their numbers.
pub fn sources(packages: &Packages, import: &Import) -> Vec<Source> {
    let resolve = packages.resolve();
    let mut sizes = SizeAlign::default();
    sizes.fill(resolve);
    let functions = functions_of(resolve, &import.module);
    let Some(function) = functions.into_iter().find(|f| f.name == import.name) else {
        return Vec::new();
    };
    let source = |id| {
        let (is_future, item) = match &resolve.types[id].kind {
            TypeDefKind::Stream(item) => (false, item),
            TypeDefKind::Future(item) => (true, item),
            _ => unreachable!("only those are asked for"),
        };
        let mut names = Names::default();
        let size = item.as_ref().map_or(0, |ty| sizes.size(ty).size_wasm32() as u32);
        let item = match item {
            Some(ty) => Some(names.show(resolve, ty)?),
            None => None,
        };
        let has_resources = names.has_resources;
        Some(Source { is_future, item, uses: names.uses(), size, has_resources })
    };
    function.find_futures_and_streams(resolve).into_iter().filter_map(source).collect()
}

pub fn component(packages: &Packages, source: &Source, interface: &str) -> Result<Vec<u8>> {
    let Source { is_future, item, uses, size, .. } = source;
    let kind = if *is_future { "future" } else { "stream" };
    let ty = item.as_ref().map_or(kind.to_owned(), |item| format!("{kind}<{item}>"));
    let list = item.as_deref().unwrap_or("u8");
    let own = interface.rsplit('/').next().unwrap();
    let wit = format!(
        "package abel:caller;
interface signal {{ stop: async func(ticket: u32); }}
interface {own} {{
{uses}
  adopt: func(end: {ty}) -> u32;
  release: func(handle: u32) -> {ty};
  make: func() -> u64;
  read: async func(ticket: u32, handle: u32, max: u32) -> tuple<list<{list}>, u32>;
  write: async func(ticket: u32, handle: u32, count: u32, items: list<{list}>)
    -> tuple<list<{list}>, u32>;
  drop-reader: func(handle: u32);
  drop-writer: func(handle: u32);
}}
world flow {{ import signal; export {own}; }}"
    );
    let module = format!("[export]{interface}");
    let number = if item.is_some() { "0" } else { "unit" };
    // Reads use blocks of one size, which are used again: a stream can be read for a long
    // time while another read of the same component waits.
    let room = 24 + (*size).max(1 << 16);
    let (count_param, max, count, read_count) = match is_future {
        true => ("", "", "", "(i32.eqz (i32.and (local.get $code) (i32.const 15)))"),
        false => (
            "i32",
            "(local.get $max)",
            "(local.get $count)",
            "(i32.shr_u (local.get $code) (i32.const 4))",
        ),
    };
    // What nobody took can have resources, which the session keeps.
    let given = match *is_future {
        true => "(i32.eqz (i32.and (local.get $code) (i32.const 15)))",
        false => "(i32.shr_u (local.get $code) (i32.const 4))",
    };
    let kept = match source.has_resources {
        true => format!("(i32.sub (i32.load offset=20 (local.get $call)) {given})"),
        false => "(i32.const 0)".to_owned(),
    };
    let given = if source.has_resources { given } else { "(i32.const 0)" };
    // Items without data are only counted.
    let read_count = if item.is_some() { read_count } else { "(i32.const 0)" };
    let lift = |name: &str, params: &str, start: &str, finish: &str, cancel: &str| {
        format!(
            r#"(func (export "[async-lift]{interface}#{name}")
              (param $ticket i32) (param $handle i32) {params} (result i32)
              (local $call i32) (local $code i32)
              {start}
              (if (i32.ne (local.get $code) (i32.const -1))
                (then {finish} (return (i32.const 0))))
              (call $wait (local.get $call) (local.get $handle) (local.get $ticket)))
            (func (export "[callback][async-lift]{interface}#{name}")
              (param $event i32) (param $index i32) (param $code i32) (result i32)
              (local $call i32) (local $stop i32)
              (local.set $call (call $context-get))
              (local.set $stop (i32.load offset=8 (local.get $call)))
              (if (i32.eq (local.get $event) (i32.const 1))
                (then
                  (if (i32.ne (local.get $code) (i32.const 2))
                    (then (return (call $keep-waiting (local.get $call)))))
                  (call $join (i32.load offset=4 (local.get $call)) (i32.const 0))
                  (call $join (local.get $stop) (i32.const 0))
                  (local.set $code
                    (call {cancel} (i32.load offset=4 (local.get $call)))))
                (else
                  (call $join (i32.load offset=4 (local.get $call)) (i32.const 0))
                  (call $join (local.get $stop) (i32.const 0))
                  (drop (call $cancel (local.get $stop)))))
              (call $drop (local.get $stop))
              (call $set-drop (i32.load (local.get $call)))
              {finish}
              (i32.const 0))"#
        )
    };
    let read_function = lift(
        "read",
        "(param $max i32)",
        &format!(
            "(local.set $call (call $block))
             (local.set $code (call $read (local.get $handle)
               (i32.add (local.get $call) (i32.const 24)) {max}))"
        ),
        &format!(
            "(call $return-read (i32.add (local.get $call) (i32.const 24))
               {read_count} (local.get $code))
             (i32.store (local.get $call) (global.get $free))
             (global.set $free (local.get $call))"
        ),
        "$cancel-read",
    );
    let write_function = lift(
        "write",
        "(param $count i32) (param $items i32) (param $length i32)",
        &format!(
            "(local.set $call (call $begin (i32.const 8)))
             (i32.store offset=16 (local.get $call) (local.get $items))
             (i32.store offset=20 (local.get $call) (local.get $length))
             (local.set $code (call $write (local.get $handle) (local.get $items) {count}))"
        ),
        &format!(
            "(call $return-write
               (i32.add (i32.load offset=16 (local.get $call))
                 (i32.mul {given} (i32.const {size})))
               {kept} (local.get $code))
             (drop (call $end))"
        ),
        "$cancel-write",
    );
    let wat = format!(
        r#"(module
  (import "{module}" "[{kind}-new-{number}]adopt" (func $new (result i64)))
  (import "{module}" "[async-lower][{kind}-read-{number}]adopt"
    (func $read (param i32 i32 {count_param}) (result i32)))
  (import "{module}" "[async-lower][{kind}-write-{number}]adopt"
    (func $write (param i32 i32 {count_param}) (result i32)))
  (import "{module}" "[{kind}-cancel-read-{number}]adopt"
    (func $cancel-read (param i32) (result i32)))
  (import "{module}" "[{kind}-cancel-write-{number}]adopt"
    (func $cancel-write (param i32) (result i32)))
  (import "{module}" "[{kind}-drop-readable-{number}]adopt" (func $drop-reader (param i32)))
  (import "{module}" "[{kind}-drop-writable-{number}]adopt" (func $drop-writer (param i32)))
  (import "{module}" "[task-return]read" (func $return-read (param i32 i32 i32)))
  (import "{module}" "[task-return]write" (func $return-write (param i32 i32 i32)))
  {SHARED}
  ;; The calls of `read` that are over.
  (global $free (mut i32) (i32.const 0))
  ;; Such blocks stay, and the others come after them.
  (func $block (result i32)
    (local $block i32)
    (local.set $block (global.get $free))
    (if (local.get $block)
      (then (global.set $free (i32.load (local.get $block))) (return (local.get $block))))
    (local.set $block
      (call $allocate (i32.const 0) (i32.const 0) (i32.const 8) (i32.const {room})))
    (global.set $base (global.get $top))
    (local.get $block))
  (func (export "{interface}#adopt") (param i32) (result i32) (local.get 0))
  (func (export "{interface}#release") (param i32) (result i32) (local.get 0))
  (func (export "{interface}#make") (result i64) (call $new))
  (func (export "{interface}#drop-reader") (param i32) (call $drop-reader (local.get 0)))
  (func (export "{interface}#drop-writer") (param i32) (call $drop-writer (local.get 0)))
  {read_function}
  {write_function})"#
    );
    let fail = |what: &str, error: String| format_err!("can't make a `{ty}`: {what}: {error}");
    let mut resolve = packages.resolve().clone();
    let package =
        resolve.push_source("flow.wit", &wit).map_err(|e| fail("its WIT", format!("{e:?}")))?;
    let world = resolve
        .select_world(&[package], Some("flow"))
        .map_err(|e| fail("its world", format!("{e:#}")))?;
    let mut wasm = wat::parse_str(&wat).map_err(|e| fail("its code", e.to_string()))?;
    embed_component_metadata(&mut wasm, &resolve, world, StringEncoding::UTF8)
        .and_then(|()| ComponentEncoder::default().validate(true).module(&wasm)?.encode())
        .map_err(|e| fail("encoding", format!("{e:#}")))
}

/// The interface of a component for one kind of stream or future.
const FLOW: &str = "abel:caller/channel";

impl Host {
    /// The operations for each stream and future in the type of an import.
    pub fn flows(
        &mut self,
        running: &mut Running,
        import: &Import,
        packages: &Packages,
    ) -> Result<Vec<Arc<Flow>>> {
        let all = sources(packages, import).into_iter();
        all.map(|source| self.flow(running, source, packages)).collect()
    }

    fn flow(
        &mut self,
        running: &mut Running,
        source: Source,
        packages: &Packages,
    ) -> Result<Arc<Flow>> {
        let is_future = source.is_future;
        let joined = self.joined.as_ref();
        let joined = joined.and_then(|joined| joined.flows.iter().find(|(s, _)| *s == source));
        let joined = joined.map(|(_, interface)| interface.clone());
        if let Some(flow) = running.flows.get(&source) {
            return Ok(flow.clone());
        }
        if joined.is_none() && !self.flows.contains_key(&source) {
            let bytes = component(packages, &source, FLOW)?;
            let component = prelude::component(&self.engine, &bytes)?;
            self.flows.insert(source.clone(), (component, bytes));
        }
        let (instance, interface) = match joined {
            Some(interface) => (running.instance.expect("it has started"), interface),
            None => {
                let (component, _) = &self.flows[&source];
                (self.instantiate(&mut running.store, component)?, FLOW.to_owned())
            }
        };
        let mut find = |name: &str| {
            let name = name.to_owned();
            let own = Import { module: interface.clone(), name, suspends: false };
            running.function(&instance, &own).expect("the component exports it")
        };
        let names = ["adopt", "release", "make", "read", "write", "drop-reader", "drop-writer"];
        let [adopt, release, make, read, write, drop_reader, drop_writer] = names.map(&mut find);
        let item = Signature::item_of_list(&read.ty(&running.store))?;
        let item = item.filter(|_| source.item.is_some());
        let drops = [drop_reader, drop_writer];
        let flow = Arc::new(Flow { is_future, item, adopt, release, make, read, write, drops });
        running.flows.insert(source, flow.clone());
        Ok(flow)
    }

    fn ask(&self, running: &mut Running, func: Func, arg: Option<Val>) -> Result<Val> {
        running.store.set_epoch_deadline(1);
        let mut results = [Val::Bool(false)];
        self.call(&mut running.store, func, arg.as_slice(), &mut results)?;
        let [result] = results;
        Ok(result)
    }

    /// Makes both ends of a stream or future. Returns their numbers.
    pub fn new_ends(&self, running: &mut Running, flow: &Arc<Flow>) -> Result<[u32; 2]> {
        let Val::U64(ends) = self.ask(running, flow.make, None)? else { unreachable!() };
        let reader = running.add_end(flow, ends as u32, false);
        Ok([reader, running.add_end(flow, (ends >> 32) as u32, true)])
    }

    /// Replaces the numbers of ends in a value by the ends, which the session no longer has.
    pub fn give(
        &self,
        running: &mut Running,
        signature: &Signature,
        args: &mut [Val],
    ) -> Result<()> {
        // If one is lost, the others stay.
        signature.in_args(args, &mut |value, part| match (value, part) {
            (Val::U32(id), Part::End(_)) if running.ends.contains_key(id) => Ok(()),
            (_, Part::End(_)) => Err(Lost::End.into()),
            (value, _) => running.resource(value).map(|_| ()),
        })?;
        signature.in_args(args, &mut |value, part| {
            let Val::U32(id) = *value else { unreachable!("numbers were read") };
            *value = match part {
                Part::End(_) => {
                    let end = running.ends.remove(&id).expect("this was checked");
                    self.ask(running, end.flow.release, Some(Val::U32(end.handle)))?
                }
                Part::Own | Part::Borrow => {
                    let resource = running.resource(value)?;
                    if let Part::Own = part {
                        running.resources.remove(&id);
                    }
                    Val::Resource(resource)
                }
            };
            Ok(())
        })
    }

    /// Takes over the ends and resources in a result, which become numbers.
    pub fn take(
        &self,
        running: &mut Running,
        signature: &Signature,
        result: &mut Val,
    ) -> Result<()> {
        signature.in_result(result, &mut |value, part| {
            let Part::End(flow) = part else {
                running.add_resource(value);
                return Ok(());
            };
            let end = std::mem::replace(value, Val::Bool(false));
            let Val::U32(handle) = self.ask(running, flow.adopt, Some(end))? else {
                unreachable!("it returns a number")
            };
            *value = Val::U32(running.add_end(flow, handle, false));
            Ok(())
        })
    }

    /// Drops an end. One that was lost with the components needs nothing.
    pub fn drop_end(&self, running: &mut Running, id: u32, is_writer: bool) -> Result<()> {
        let Some(end) = running.ends.remove(&id) else { return Ok(()) };
        running.store.set_epoch_deadline(1);
        let func = end.flow.drops[is_writer as usize];
        self.call(&mut running.store, func, &[Val::U32(end.handle)], &mut [])
    }

    /// Drops a resource, unless it was lost.
    pub fn drop_resource(&self, running: &mut Running, id: u32) -> Result<()> {
        let Some(Some(resource)) = running.resources.remove(&id) else { return Ok(()) };
        running.store.set_epoch_deadline(1);
        self.runtime.block_on(resource.resource_drop_async(&mut running.store))
    }

    /// Drops all ends and resources except those with the given numbers, and stops all
    /// operations except those that something is waiting for.
    pub fn keep_ends(
        &self,
        running: &mut Running,
        links: &HashSet<u32>,
        waiting: &HashSet<u32>,
        signal: (&Signal, u64),
    ) -> Result<()> {
        let stopped = running.calls.iter().filter(|(id, call)| {
            matches!(call.expected, Expected::Items(_)) && !waiting.contains(id)
        });
        for id in stopped.map(|(id, _)| *id).collect::<Vec<_>>() {
            self.cancel(running, id, signal)?;
            running.calls.remove(&id);
        }
        for id in running.unused_ends(links).collect::<Vec<_>>() {
            let is_writer = running.ends[&id].is_writer;
            self.drop_end(running, id, is_writer)?;
        }
        for id in running.unused_resources(links).collect::<Vec<_>>() {
            self.drop_resource(running, id)?;
        }
        Ok(())
    }

    /// Starts to read or, given the items, to write. The operation has the number of the end.
    pub fn transfer(
        &self,
        running: &mut Running,
        id: u32,
        to: u32,
        count: u32,
        items: Option<Vec<Val>>,
    ) -> Result<()> {
        let end = running.ends.get(&id).ok_or(Lost::End)?;
        let (flow, handle) = (end.flow.clone(), Val::U32(end.handle));
        let mut lent = None;
        let (func, mut args) = match items {
            None => (flow.read, vec![handle, Val::U32(count)]),
            Some(mut items) => {
                let mut all = Vec::new();
                flow.resources(&mut items, &mut |value| {
                    let Val::U32(id) = *value else { unreachable!("numbers were read") };
                    *value = Val::Resource(running.resource(value)?);
                    running.resources.insert(id, None);
                    all.push(id);
                    Ok(())
                })?;
                lent = Some(all);
                (flow.write, vec![handle, Val::U32(count), Val::List(items)])
            }
        };
        let ticket = running.next_ticket();
        args.insert(0, Val::U32(ticket));
        let kind = if flow.is_future { "future" } else { "stream" };
        let import = Import { module: "abel".into(), name: kind.into(), suspends: true };
        self.spawn(
            running,
            New { id, ticket, import, expected: Expected::Items(flow), to, lent },
            func,
            args,
        )
    }
}

/// Why an operation fails after the components were started again. This does no harm to them.
#[derive(Debug)]
pub enum Lost {
    End,
    Resource,
}

impl std::fmt::Display for Lost {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Lost::End => "the other end of this stream or future is gone",
            Lost::Resource => "this resource is gone, because its component was started again",
        })
    }
}

impl std::error::Error for Lost {}

impl Flow {
    /// Writes the items that a read got to where they were wanted.
    pub fn store(&self, memory: &mut dyn Memory, to: u32, done: &Done) -> Result<()> {
        self.item.as_ref().map_or(Ok(()), |item| item.store_all(memory, to, &done.items))
    }

    /// Calls `convert` with each resource in some items.
    fn resources(
        &self,
        items: &mut [Val],
        convert: &mut dyn FnMut(&mut Val) -> Result<()>,
    ) -> Result<()> {
        let Some(layout) = &self.item else { return Ok(()) };
        items
            .iter_mut()
            .try_for_each(|item| layout.parts(&[], item, &mut |value, _| convert(value)))
    }

    /// Makes the result of an operation what the session expects: the resources in what was
    /// read get numbers, and those that nobody took from a write, which `lent` has, are the
    /// session's again.
    pub fn finish(
        &self,
        running: &mut Running,
        lent: Option<Vec<u32>>,
        mut value: Val,
    ) -> Result<Val> {
        let Val::Tuple(parts) = &mut value else { unreachable!("the component returns this") };
        let [Val::List(items), code] = &mut parts[..] else { unreachable!("as above") };
        let Some(lent) = lent else {
            self.resources(items, &mut |value| {
                running.add_resource(value);
                Ok(())
            })?;
            return Ok(value);
        };
        lent.iter().for_each(|id| _ = running.resources.remove(id));
        let mut kept = 0;
        self.resources(items, &mut |_| {
            kept += 1;
            Ok(())
        })?;
        // They are the last ones.
        let mut ids = lent[lent.len() - kept..].iter().copied();
        self.resources(items, &mut |value| {
            let Val::Resource(resource) = value else { unreachable!("its type says so") };
            running.resources.insert(ids.next().unwrap(), Some(*resource));
            Ok(())
        })?;
        Ok(code.clone())
    }

    /// Reads the items for a write.
    pub fn load(&self, memory: &[u8], from: u32, count: u32) -> Result<Vec<Val>> {
        self.item.as_ref().map_or(Ok(Vec::new()), |item| item.load_all(memory, from, count))
    }
}
