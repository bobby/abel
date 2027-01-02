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

use crate::asm::{self, Code, Local, Module};
use crate::bridge::{Layout, Memory, Part, Signature};
use crate::caller::{self, Names, Shared, functions_of};
use crate::calls::{Expected, New, Signal};
use crate::host::{Host, Running};
use crate::prelude;
use abel_compiler::wit::Import;
use abel_wit::Packages;
use std::collections::HashSet;
use std::sync::Arc;
use wasm_encoder::ValType::{I32, I64};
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
    let Source { is_future, item, uses, .. } = source;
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
    let mut wasm = core_module(source, interface);
    let fail = |what: &str, error: String| format_err!("can't make a `{ty}`: {what}: {error}");
    let mut resolve = packages.resolve().clone();
    let package =
        resolve.push_source("flow.wit", &wit).map_err(|e| fail("its WIT", format!("{e:?}")))?;
    let world = resolve
        .select_world(&[package], Some("flow"))
        .map_err(|e| fail("its world", format!("{e:#}")))?;
    embed_component_metadata(&mut wasm, &resolve, world, StringEncoding::UTF8)
        .and_then(|()| ComponentEncoder::default().validate(true).module(&wasm)?.encode())
        .map_err(|e| fail("encoding", format!("{e:#}")))
}

/// What a call's block has after the first parts, which are those of `Shared`.
mod block {
    /// Where the items of a read start.
    pub const ITEMS: u32 = 24;
    /// The address and number of the items to write.
    pub const FROM: u32 = 16;
    pub const COUNT: u32 = 20;
    /// While the block is free, the next free one.
    pub const NEXT: u32 = 0;
}

/// The operations return this if they must wait.
const BLOCKED: i32 = -1;
/// The event for a change of a call, which here is that of `stop`.
const EVENT_SUBTASK: i32 = 1;

/// The component's code. Its functions have the names that `component` declares.
fn core_module(source: &Source, interface: &str) -> Vec<u8> {
    let &Source { is_future, has_resources, size, .. } = source;
    let mut core = Module::default();
    let shared = &Shared::new(&mut core);
    let has_items = source.item.is_some();
    let kind = if is_future { "future" } else { "stream" };
    let number = if has_items { "0" } else { "unit" };
    let module = format!("[export]{interface}");
    let new = core.import(&module, &format!("[{kind}-new-{number}]adopt"), &[], &[I64]);
    // A future has only one item, so its operations don't take a number.
    let transfer: &[_] = if is_future { &[I32; 2] } else { &[I32; 3] };
    let mut operation = |name: &str| {
        let own = core.import(
            &module,
            &format!("[async-lower][{kind}-{name}-{number}]adopt"),
            transfer,
            &[I32],
        );
        let cancel = format!("[{kind}-cancel-{name}-{number}]adopt");
        let cancel = core.import(&module, &cancel, &[I32], &[I32]);
        let end = core.import(&module, &format!("[task-return]{name}"), &[I32; 3], &[]);
        (own, cancel, end)
    };
    let (read, cancel_read, return_read) = operation("read");
    let (write, cancel_write, return_write) = operation("write");
    for (name, end) in [("drop-reader", "readable"), ("drop-writer", "writable")] {
        let drop = format!("[{kind}-drop-{end}-{number}]adopt");
        let drop = core.import(&module, &drop, &[I32], &[]);
        let own = core.function([I32], &[], |code, [handle]| _ = code.get(handle).call(drop));
        core.export(format!("{interface}#{name}"), own);
    }
    for name in ["adopt", "release"] {
        let own = core.function([I32], &[I32], |code, [handle]| _ = code.get(handle));
        core.export(format!("{interface}#{name}"), own);
    }
    let make = core.function([], &[I64], |code, []| _ = code.call(new));
    core.export(format!("{interface}#make"), make);

    // Reads use blocks of one size, which are used again: a stream can be read for a long
    // time while another read of the same component waits.
    let free = core.global(0);
    let room = block::ITEMS + size.max(1 << 16);
    let new_block = core.function([], &[I32], |code, []| {
        let block = code.local();
        code.get_global(free).set(block);
        code.get(block).when(|code| {
            code.load(block, block::NEXT).set_global(free);
            code.get(block).ret();
        });
        code.number(0).number(0).number(8).number(room as i32).call(shared.allocate).set(block);
        // Such blocks stay, and the others come after them.
        code.get_global(shared.top).set_global(shared.base);
        code.get(block);
    });
    // How many items an operation passed on, given its result.
    let passed = |code: &mut Code, result: Local| {
        match is_future {
            true => code.get(result).number(15).and().is_zero(),
            false => code.get(result).shift_right(4),
        };
    };

    let own = Operation { name: "read", params: 1, cancel: cancel_read };
    own.add(
        &mut core,
        shared,
        interface,
        |code, call, handle, params| {
            code.call(new_block).set(call);
            code.get(handle).get(call).number(block::ITEMS as i32).add();
            if !is_future {
                code.get(params[0]);
            }
            code.call(read);
        },
        |code, call, result| {
            code.get(call).number(block::ITEMS as i32).add();
            // Items without data are only counted.
            match has_items {
                true => passed(code, result),
                false => _ = code.number(0),
            }
            code.get(result).call(return_read);
            code.store(call, block::NEXT, |code| code.get_global(free));
            code.get(call).set_global(free);
        },
    );
    let own = Operation { name: "write", params: 3, cancel: cancel_write };
    own.add(
        &mut core,
        shared,
        interface,
        |code, call, handle, params| {
            let [count, items, length] = params[..] else { unreachable!("it has these") };
            code.number(8).call(shared.begin).set(call);
            code.store(call, block::FROM, |code| code.get(items));
            code.store(call, block::COUNT, |code| code.get(length));
            code.get(handle).get(items);
            if !is_future {
                code.get(count);
            }
            code.call(write);
        },
        |code, call, result| {
            // What nobody took can have resources, which the session keeps.
            code.load(call, block::FROM);
            if has_resources {
                passed(code, result);
                code.number(size as i32).mul().add();
                code.load(call, block::COUNT);
                passed(code, result);
                code.sub();
            } else {
                code.number(0);
            }
            code.get(result).call(return_write);
            code.call(shared.end).drop();
        },
    );
    core.finish()
}

/// An operation that can wait and be cancelled.
struct Operation {
    name: &'static str,
    /// How many parameters it has besides the number of the call and the end.
    params: usize,
    cancel: asm::Func,
}

impl Operation {
    /// Adds its functions. `start` sets the block of the call and puts the first result on the
    /// stack, and `finish` returns the last one.
    fn add(
        &self,
        core: &mut Module,
        shared: &Shared,
        interface: &str,
        start: impl FnOnce(&mut Code, Local, Local, &[Local]),
        finish: impl Fn(&mut Code, Local, Local),
    ) {
        let params = vec![I32; 2 + self.params];
        let function = core.function_of(&params, &[I32], |code, locals| {
            let (ticket, handle) = (locals[0], locals[1]);
            let (call, result) = (code.local(), code.local());
            start(code, call, handle, &locals[2..]);
            code.set(result);
            code.get(result).number(BLOCKED).differs().when(|code| {
                finish(code, call, result);
                code.number(0).ret();
            });
            code.get(call).get(handle).get(ticket).call(shared.wait);
        });
        core.export(format!("[async-lift]{interface}#{}", self.name), function);
        let callback = core.function([I32; 3], &[I32], |code, [event, _, result]| {
            let (call, stop) = (code.local(), code.local());
            code.call(shared.context_get).set(call);
            code.load(call, caller::block::STOP).set(stop);
            let leave_set = |code: &mut Code| {
                code.load(call, caller::block::TASK).number(0).call(shared.join);
                code.get(stop).number(0).call(shared.join);
            };
            code.get(event).number(EVENT_SUBTASK).equals().when_else(
                |code| {
                    code.get(result).number(caller::RETURNED).differs().when(|code| {
                        code.get(call).call(shared.keep_waiting).ret();
                    });
                    leave_set(code);
                    code.load(call, caller::block::TASK).call(self.cancel).set(result);
                },
                |code| {
                    leave_set(code);
                    code.get(stop).call(shared.cancel).drop();
                },
            );
            code.get(stop).call(shared.drop);
            code.load(call, caller::block::SET).call(shared.set_drop);
            finish(code, call, result);
            code.number(0);
        });
        core.export(format!("[callback][async-lift]{interface}#{}", self.name), callback);
    }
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
            Lost::Resource => {
                "this resource is gone, because its component was started again or this is a copy"
            }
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
