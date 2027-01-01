//! Makes the component that calls functions for a host which knows only bytes.
//!
//! This is what would replace the changed part of `caller.rs`. All functions of one kind have the
//! same type, so the host can call them without `Val`. The adapter itself has the streams and
//! resources of the session, which are only numbers for the host.

use crate::asm::{Code, Func, Local, Module};
use crate::caller::{self, RETURNED, Shared, block, core_type, functions_of};
use abel_wit::Packages;
use std::collections::BTreeMap;
use std::fmt::Write;
use wasm_encoder::ValType::{self, F32, F64, I32, I64};
use wasm_encoder::{Instruction, MemArg};
use wasmtime::{Result, format_err};
use wit_component::{ComponentEncoder, StringEncoding, embed_component_metadata};
use wit_parser::abi::AbiVariant;
use wit_parser::{Function, Resolve, SizeAlign, Type, TypeDefKind};

pub const INTERFACE: &str = "abel:caller/adapter";

pub struct Adapter {
    pub bytes: Vec<u8>,
    /// The functions by name. The one for the function with number 3 is `call3`.
    pub functions: BTreeMap<String, usize>,
}

/// What the adapter returns in place of an address for a call that was cancelled.
pub const CANCELLED: u32 = 0;
/// The same if what the arguments own is still the adapter's, because it never started.
pub const UNSTARTED: u32 = 1;

/// The functions that all calls use.
struct Common {
    shared: Shared,
    /// Gives up the results of some calls, and returns where the arguments are now.
    enter: Func,
    /// Adds the address of what was passed to the addresses in it.
    correct: Func,
    /// Makes the answer from an address, with the size of memory in its upper half.
    answer: Func,
}

fn op(code: &mut Code, all: &[Instruction<'static>]) {
    all.iter().for_each(|one| _ = code.op(one.clone()));
}

impl Common {
    fn new(core: &mut Module) -> Self {
        let shared = Shared::new(core);
        let (top, base) = (shared.top, shared.base);
        let enter = core.function([I32; 3], &[I32], |code, [passed, words, finished]| {
            let size = code.local();
            code.get(finished).is_zero().when(|code| _ = code.get(passed).ret());
            code.op(Instruction::Loop(wasm_encoder::BlockType::Empty));
            code.call(shared.end).drop();
            code.get(finished).number(1).sub().op(Instruction::LocalTee(finished.0));
            op(code, &[Instruction::BrIf(0), Instruction::End]);
            code.get_global(top).get_global(base).differs().when(|code| _ = code.get(passed).ret());
            // Everything else is free, so the arguments go to the start.
            code.get(words).shift_left(3).set(size);
            code.get_global(base).get(passed).get(size);
            code.op(Instruction::MemoryCopy { src_mem: 0, dst_mem: 0 });
            code.get_global(base).get(size).add().set_global(top);
            code.get_global(base);
        });
        let correct = core.function([I32; 3], &[], |code, [passed, from, count]| {
            let (next, end, at) = (code.local(), code.local(), code.local());
            code.get(passed).get(from).add().set(next);
            code.get(next).get(count).shift_left(2).add().set(end);
            code.op(Instruction::Block(wasm_encoder::BlockType::Empty));
            code.op(Instruction::Loop(wasm_encoder::BlockType::Empty));
            code.get(next).get(end).equals().op(Instruction::BrIf(1));
            code.load(next, 0).get(passed).add().set(at);
            code.store(at, 0, |code| code.load(at, 0).get(passed).add());
            code.get(next).number(4).add().set(next);
            op(code, &[Instruction::Br(0), Instruction::End, Instruction::End]);
        });
        let answer = core.function([I32], &[I64], |code, [address]| {
            use Instruction::*;
            op(code, &[MemorySize(0), I64ExtendI32U, I64Const(32), I64Shl]);
            code.get(address);
            op(code, &[I64ExtendI32U, I64Or]);
        });
        let memory = core.function([], &[I32], |code, []| {
            // Nothing else uses the first addresses.
            let at = code.local();
            code.number(8).set(at);
            code.store(at, 0, |code| code.number(0));
            code.store(at, 4, |code| code.op(Instruction::MemorySize(0)).shift_left(16));
            code.get(at);
        });
        core.export(format!("{INTERFACE}#memory"), memory);
        Self { shared, enter, correct, answer }
    }

    /// Ends the wait for something and returns to the host.
    fn finish(&self, code: &mut Code, call: Local, task_return: Func) {
        code.get(call).number(block::RESULT as i32).add().call(self.answer).call(task_return);
    }
}

pub fn adapter(packages: &Packages, module: &str) -> Result<Adapter> {
    let resolve = packages.resolve();
    let mut sizes = SizeAlign::default();
    sizes.fill(resolve);
    let mut core = Module::default();
    let common = Common::new(&mut core);
    let mut functions = BTreeMap::new();
    let mut signatures = String::new();
    for (number, function) in functions_of(resolve, module).into_iter().enumerate() {
        functions.insert(function.name.clone(), number);
        let size = function.result.map_or(0, |ty| sizes.size(&ty).size_wasm32() as u32);
        let passed = "passed: list<u64>, pointers: u32, count: u32, finished: u32";
        if function.kind.is_async() {
            writeln!(signatures, "  call{number}: async func(ticket: u32, {passed}) -> u64;")?;
            call(&mut core, &common, resolve, module, function, number, size);
        } else {
            writeln!(signatures, "  call{number}: func({passed}) -> u64;")?;
            forward(&mut core, &common, resolve, module, function, number, size);
        }
        for (i, id) in function.find_futures_and_streams(resolve).into_iter().enumerate() {
            let TypeDefKind::Stream(Some(item)) = &resolve.types[id].kind else {
                // The prototype has no futures.
                continue;
            };
            writeln!(
                signatures,
                "  make{number}x{i}: func() -> u64;
  read{number}x{i}: async func(ticket: u32, handle: u32, count: u32, finished: u32) -> u64;
  write{number}x{i}: async func(ticket: u32, {passed}, handle: u32, items: u32) -> u64;
  drop-reader{number}x{i}: func(handle: u32);
  drop-writer{number}x{i}: func(handle: u32);"
            )?;
            let size = sizes.size(item).size_wasm32() as u32;
            stream(&mut core, &common, (module, &function.name), (number, i), size);
        }
    }
    let interfaces = resolve.interfaces.iter();
    let interface = interfaces.filter(|(id, _)| resolve.id_of(*id).as_deref() == Some(module));
    for (name, id) in interface.flat_map(|(_, interface)| &interface.types) {
        if let TypeDefKind::Resource = resolve.types[*id].kind {
            let drop = core.import(module, &format!("[resource-drop]{name}"), &[I32], &[]);
            pass_on(&mut core, &format!("drop-{name}"), drop);
            writeln!(signatures, "  drop-{name}: func(handle: u32);")?;
        }
    }
    let wit = format!(
        "package abel:caller;
interface signal {{ stop: async func(ticket: u32); }}
interface adapter {{
  memory: func() -> list<u8>;
{signatures}}}
world adapting {{ import signal; import {module}; export adapter; }}"
    );
    let fail = |error: String| format_err!("can't make an adapter for `{module}`: {error}");
    let mut resolve = resolve.clone();
    let package = resolve.push_source("adapter.wit", &wit).map_err(|e| fail(format!("{e:?}")))?;
    let world = resolve.select_world(&[package], Some("adapting"));
    let world = world.map_err(|e| fail(format!("{e:#}")))?;
    let mut wasm = core.finish();
    let bytes = embed_component_metadata(&mut wasm, &resolve, world, StringEncoding::UTF8)
        .and_then(|()| ComponentEncoder::default().validate(true).module(&wasm)?.encode())
        .map_err(|e| fail(format!("{e:#}")))?;
    Ok(Adapter { bytes, functions })
}

/// Exports an import that takes a handle.
fn pass_on(core: &mut Module, name: &str, import: Func) {
    let own = core.function([I32], &[], |code, [handle]| _ = code.get(handle).call(import));
    core.export(format!("{INTERFACE}#{name}"), own);
}

/// Puts the flat arguments on the stack.
fn arguments(code: &mut Code, passed: Local, types: &[ValType]) {
    for (i, ty) in types.iter().enumerate() {
        let memory = MemArg { offset: 8 * i as u64, align: 2, memory_index: 0 };
        code.get(passed).op(match ty {
            ValType::I64 => Instruction::I64Load(memory),
            ValType::F32 => Instruction::F32Load(memory),
            ValType::F64 => Instruction::F64Load(memory),
            _ => Instruction::I32Load(memory),
        });
    }
}

/// Adds the function for one that isn't async. A result that isn't in memory is the answer itself.
fn forward(
    core: &mut Module,
    common: &Common,
    resolve: &Resolve,
    module: &str,
    function: &Function,
    number: usize,
    size: u32,
) {
    let abi = resolve.wasm_signature(AbiVariant::GuestImport, function);
    let mut params: Vec<_> = abi.params.iter().map(core_type).collect();
    let results: Vec<_> = abi.results.iter().map(core_type).collect();
    let callee = core.import(module, &function.name, &params, &results);
    if abi.retptr {
        params.pop();
    }
    let shared = &common.shared;
    let own = core.function([I32; 5], &[I64], |code, [passed, words, from, count, finished]| {
        let call = code.local();
        code.get(passed).get(words).get(finished).call(common.enter).set(passed);
        code.number(size as i32).call(shared.begin).set(call);
        code.get(passed).get(from).get(count).call(common.correct);
        arguments(code, passed, &params);
        if abi.retptr {
            code.get(call).number(block::RESULT as i32).add().call(callee);
            code.get(call).number(block::RESULT as i32).add().call(common.answer);
            return;
        }
        code.call(callee);
        match results.first() {
            None => _ = code.op(Instruction::I64Const(0)),
            Some(&I64) => {}
            Some(&F32) => op(code, &[Instruction::I32ReinterpretF32, Instruction::I64ExtendI32U]),
            Some(&F64) => _ = code.op(Instruction::I64ReinterpretF64),
            Some(_) => _ = code.op(Instruction::I64ExtendI32U),
        }
        code.call(shared.end).drop();
    });
    core.export(format!("{INTERFACE}#call{number}"), own);
}

/// Adds the function for an async one. It also waits for `stop`, as in `caller.rs`.
fn call(
    core: &mut Module,
    common: &Common,
    resolve: &Resolve,
    module: &str,
    function: &Function,
    number: usize,
    size: u32,
) {
    let abi = resolve.wasm_signature(AbiVariant::GuestImportAsync, function);
    let mut params: Vec<_> = abi.params.iter().map(core_type).collect();
    let callee = core.import(module, &format!("[async-lower]{}", function.name), &params, &[I32]);
    if abi.retptr {
        params.pop();
    }
    let task_return = task_return(core, &format!("call{number}"));
    let shared = &common.shared;
    let start = core.function([I32; 6], &[I32], |code, all| {
        let [ticket, passed, words, from, count, finished] = all;
        let (call, status) = (code.local(), code.local());
        code.get(passed).get(words).get(finished).call(common.enter).set(passed);
        code.number(size as i32).call(shared.begin).set(call);
        code.get(passed).get(from).get(count).call(common.correct);
        arguments(code, passed, &params);
        if abi.retptr {
            code.get(call).number(block::RESULT as i32).add();
        }
        code.call(callee).set(status);
        code.get(status).number(15).and().number(RETURNED).equals().when(|code| {
            common.finish(code, call, task_return);
            code.number(0).ret();
        });
        code.get(call).get(status).shift_right(4).get(ticket).call(shared.wait);
    });
    core.export(format!("[async-lift]{INTERFACE}#call{number}"), start);
    let callback = core.function([I32; 3], &[I32], |code, [_, index, state]| {
        let call = code.local();
        code.call(shared.context_get).set(call);
        code.get(state).number(RETURNED).differs().when(|code| {
            code.get(call).call(shared.keep_waiting).ret();
        });
        code.get(call).get(index).call(shared.finish).when_else(
            |code| common.finish(code, call, task_return),
            |code| {
                code.load(call, block::IS_UNSTARTED).call(common.answer).call(task_return);
            },
        );
        code.number(0);
    });
    core.export(format!("[callback][async-lift]{INTERFACE}#call{number}"), callback);
}

fn task_return(core: &mut Module, name: &str) -> Func {
    core.import(&format!("[export]{INTERFACE}"), &format!("[task-return]{name}"), &[I64], &[])
}

/// The operations return this if they must wait.
const BLOCKED: i32 = -1;
/// The event for a change of a call, which here is that of `stop`.
const EVENT_SUBTASK: i32 = 1;
/// Where the items of a read are, after the code of its result.
pub const ITEMS: u32 = 8;

/// Calls an operation, given it, the parameters and where its block goes. Returns the handle.
type Start<'a> = dyn Fn(&mut Code, Func, &[Local], Local) -> Local + 'a;

/// Adds the operations of a stream in the type of a function.
fn stream(
    core: &mut Module,
    common: &Common,
    (module, function): (&str, &str),
    (number, i): (usize, usize),
    size: u32,
) {
    let shared = &common.shared;
    let new = core.import(module, &format!("[stream-new-{i}]{function}"), &[], &[I64]);
    let make = core.function([], &[I64], |code, []| _ = code.call(new));
    core.export(format!("{INTERFACE}#make{number}x{i}"), make);
    for (name, end) in [("reader", "readable"), ("writer", "writable")] {
        let drop = core.import(module, &format!("[stream-drop-{end}-{i}]{function}"), &[I32], &[]);
        pass_on(core, &format!("drop-{name}{number}x{i}"), drop);
    }
    let mut add = |kind: &str, params: &[ValType], start: &Start| {
        let name = format!("{kind}{number}x{i}");
        let lowered = format!("[async-lower][stream-{kind}-{i}]{function}");
        let operation = core.import(module, &lowered, &[I32; 3], &[I32]);
        let cancel = format!("[stream-cancel-{kind}-{i}]{function}");
        let cancel = core.import(module, &cancel, &[I32], &[I32]);
        let task_return = task_return(core, &name);
        let finish = |code: &mut Code, call: Local, result: Local| {
            code.store(call, block::RESULT, |code| code.get(result));
            common.finish(code, call, task_return);
            code.number(0);
        };
        let own = core.function_of(params, &[I32], |code, params| {
            let (call, result) = (code.local(), code.local());
            let handle = start(code, operation, params, call);
            code.set(result);
            code.get(result).number(BLOCKED).differs().when(|code| {
                finish(code, call, result);
                code.ret();
            });
            code.get(call).get(handle).get(params[0]).call(shared.wait);
        });
        core.export(format!("[async-lift]{INTERFACE}#{name}"), own);
        let callback = core.function([I32; 3], &[I32], |code, [event, _, result]| {
            let (call, stop) = (code.local(), code.local());
            code.call(shared.context_get).set(call);
            code.load(call, block::STOP).set(stop);
            let leave_set = |code: &mut Code| {
                code.load(call, block::TASK).number(0).call(shared.join);
                code.get(stop).number(0).call(shared.join);
            };
            code.get(event).number(EVENT_SUBTASK).equals().when_else(
                |code| {
                    code.get(result).number(RETURNED).differs().when(|code| {
                        code.get(call).call(shared.keep_waiting).ret();
                    });
                    leave_set(code);
                    code.load(call, block::TASK).call(cancel).set(result);
                },
                |code| {
                    leave_set(code);
                    code.get(stop).call(shared.cancel).drop();
                },
            );
            code.get(stop).call(shared.drop);
            code.load(call, block::SET).call(shared.set_drop);
            finish(code, call, result);
        });
        core.export(format!("[callback][async-lift]{INTERFACE}#{name}"), callback);
    };
    add("read", &[I32; 4], &|code, read, params, call| {
        let (handle, count, finished) = (params[1], params[2], params[3]);
        code.number(0).number(0).get(finished).call(common.enter).drop();
        code.get(count).number(size as i32).mul().number(ITEMS as i32).add();
        code.call(shared.begin).set(call);
        code.get(handle).get(call).number((block::RESULT + ITEMS) as i32).add();
        code.get(count).call(read);
        handle
    });
    add("write", &[I32; 8], &|code, write, params, call| {
        let [_, passed, words, from, count, finished, handle, items] = params[..] else {
            unreachable!()
        };
        code.get(passed).get(words).get(finished).call(common.enter).set(passed);
        code.number(4).call(shared.begin).set(call);
        code.get(passed).get(from).get(count).call(common.correct);
        code.get(handle).get(passed).get(items).call(write);
        handle
    });
}

/// The layouts of the arguments and result of a function.
pub fn types(function: &Function) -> (Vec<Type>, Option<Type>) {
    (function.params.iter().map(|param| param.ty).collect(), function.result)
}

pub use caller::SIGNAL;
