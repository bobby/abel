//! Async exports, which return to the host to wait.
//!
//! The canonical ABI calls an async export once to start it, and then its callback for
//! each event. In between, everything the function still needs is in a counted block,
//! the frame. Each call that may suspend has a frame of its own, with room for the
//! call's arguments and result, because both must stay in place until it is done. The
//! code after the call is a function that takes the frame.

use super::data::{At, Slots, parameters};
use super::{Body, Emitter, Fault, Key};
use crate::ir::{Callee, Code, Expr, ExprKind};
use crate::suspend::{LIFT, needs, next};
use crate::types::{Con, Prim, Type};
use crate::wit::Import;
use crate::{DefId, LocalId};
use std::sync::Arc;
use wasm_encoder::{BlockType, Instruction as I, MemArg, ValType};

/// More flat parameters than this are passed in memory to an async import.
const MAX_IMPORT_PARAMS: usize = 4;
/// The same for an async export's parameters, and for its result.
const MAX_FLAT: usize = 16;

// Where a frame has what all frames have.
/// Which call the function waits for.
const POINT: u32 = 0;
const SET: u32 = 4;
const SUBTASK: u32 = 8;

// What the callback can be told.
const EVENT_SUBTASK: i32 = 1;
const EVENT_CANCELLED: i32 = 6;
/// The state of a subtask that has a result.
const RETURNED: i32 = 2;
// What the export and its callback return.
const EXIT: i32 = 0;
const WAIT: i32 = 2;

/// The module of the canonical ABI's own functions.
const ROOT: &str = "$root";
const EXPORT_ROOT: &str = "[export]$root";

struct Frame {
    ty: Type,
    args: (u32, Type),
    ret: (u32, Type),
    live: Vec<(u32, LocalId, Type)>,
}

fn word(offset: u32) -> MemArg {
    MemArg { offset: offset.into(), align: 2, memory_index: 0 }
}

impl Emitter<'_> {
    /// Calls a function of the canonical ABI itself.
    fn builtin(
        &mut self,
        body: &mut Body,
        module: &str,
        name: &str,
        params: &[ValType],
        returns: bool,
    ) {
        let results = if returns { vec![ValType::I32] } else { Vec::new() };
        let ty = self.type_index(params.to_vec(), results);
        let import = Import { module: module.into(), name: name.into(), suspends: false };
        let function = self.imported_function(&import, ty);
        body.push(I::Call(function));
    }

    fn frame(&self, code: &Code, call: &Expr, local: LocalId, rest: &Expr) -> Frame {
        let ExprKind::Call(_, args) = &call.kind else { unreachable!() };
        let args = Type::new(Con::Tuple, args.iter().map(|arg| arg.ty.clone()));
        let mut live = needs(rest);
        live.remove(&local);
        let live: Vec<_> =
            live.into_iter().map(|l| (l, code.locals[l.0 as usize].clone())).collect();
        let word = || Type::from(Prim::U32);
        let fields = [word(), word(), word(), args.clone(), call.ty.clone()];
        let ty = Type::new(Con::Tuple, fields.into_iter().chain(live.iter().map(|l| l.1.clone())));
        let offsets = self.layouts().offsets(&self.layouts().cases(&ty).unwrap(), 0);
        let live = live.into_iter().zip(&offsets[5..]).map(|((l, ty), at)| (*at, l, ty)).collect();
        Frame { ty, args: (offsets[3], args), ret: (offsets[4], call.ty.clone()), live }
    }

    /// The parts of a function around one of the calls it waits for.
    fn point<'c>(&self, code: &'c Code, point: usize) -> (LocalId, &'c Expr, &'c Expr, Frame) {
        let mut rest = &code.functions[0].body;
        let mut found = None;
        for _ in 0..=point {
            let (local, call, after) = next(self.state, rest).unwrap();
            found = Some((local, call, after));
            rest = after;
        }
        let (local, call, rest) = found.unwrap();
        (local, call, rest, self.frame(code, call, local, rest))
    }

    fn point_count(&self, code: &Code) -> usize {
        let mut rest = &code.functions[0].body;
        let mut count = 0;
        while let Some((_, _, after)) = next(self.state, rest) {
            rest = after;
            count += 1;
        }
        count
    }

    pub(super) fn async_export(&mut self, name: &str, id: DefId) -> Vec<(String, u32)> {
        let signature = self.state.signature(id);
        self.uses_realloc |= signature.params.iter().any(|ty| self.layouts().is_counted(ty))
            || self.flat_params(signature).len() > MAX_FLAT;
        vec![
            (name.to_owned(), self.function(Key::Start(id))),
            (format!("[callback]{name}"), self.function(Key::Callback(id))),
        ]
    }

    pub(super) fn start(&mut self, id: DefId) -> (u32, Body) {
        let code = self.code(id).clone();
        let flat = self.flat_params(self.state.signature(id));
        let has_many = flat.len() > MAX_FLAT;
        let params = if has_many { vec![ValType::I32] } else { flat.clone() };
        let (index, mut body) = self.new_function(params, vec![ValType::I32]);
        body.task = Some(id);
        body.owner = Some(id);
        let mut slots = parameters(&flat, 0);
        if has_many {
            let ty = super::wit::tuple(self.state.signature(id));
            self.load(&mut body, &At::Memory(0, 0), &ty);
            slots = body.pop(&flat);
            self.free_area(&mut body, 0);
        }
        for local in &code.functions[0].params {
            let ty = &code.locals[local.0 as usize];
            let rest = slots.split_off(self.flat(ty).len());
            body.names.insert(*local, std::mem::replace(&mut slots, rest));
            body.types.insert(*local, ty.clone());
        }
        self.steps(&mut body, &code, &code.functions[0].body, 0);
        (index, body)
    }

    /// Emits code up to the next call that may suspend, or to the end.
    fn steps(&mut self, body: &mut Body, code: &Arc<Code>, mut expr: &Expr, point: usize) {
        while next(self.state, expr).is_some() {
            expr = match &expr.kind {
                ExprKind::Let(local, value, rest) => {
                    if next(self.state, expr).is_some_and(|(l, ..)| l == *local) {
                        return self.suspend(body, code, point);
                    }
                    self.expr(body, value, false);
                    self.bind(body, *local, &value.ty);
                    rest
                }
                ExprKind::Do(first, rest) => {
                    first.iter().for_each(|expr| self.effect(body, expr));
                    rest
                }
                ExprKind::Drop(locals, rest) => {
                    self.drop_locals(body, locals);
                    rest
                }
                _ => unreachable!("`next` looks no further"),
            };
        }
        self.expr(body, expr, false);
        self.finish_task(body, &expr.ty);
    }

    /// Hands the value on the stack to the caller of an async export, leaving what the
    /// export or its callback must return.
    pub(super) fn finish_task(&mut self, body: &mut Body, ty: &Type) {
        let flat = self.flat(ty);
        let slots = body.pop(&flat);
        let name = self.state.def(body.task.unwrap()).export_name.clone().unwrap();
        let name = name.strip_prefix(LIFT).unwrap();
        let (module, name) = match name.split_once('#') {
            Some((interface, name)) => (format!("[export]{interface}"), name),
            None => (EXPORT_ROOT.to_owned(), name),
        };
        let name = format!("[task-return]{name}");
        if flat.len() > MAX_FLAT {
            let area = self.area(body, ty);
            self.store(body, (area, 0), &slots, ty);
            body.push(I::LocalGet(area));
            self.builtin(body, &module, &name, &[ValType::I32], false);
            self.free_area(body, area);
        } else {
            body.push_slots(&slots, &flat);
            self.builtin(body, &module, &name, &flat, false);
        }
        self.drop(body, &slots, ty);
        body.push(I::I32Const(EXIT));
    }

    /// Starts a call. If it isn't done at once, arranges for the callback to be called.
    fn suspend(&mut self, body: &mut Body, code: &Arc<Code>, point: usize) {
        let (_, call, _, frame) = self.point(code, point);
        let ExprKind::Call(Callee::Def(callee), args) = &call.kind else { unreachable!() };
        let import = self.state.import(*callee).unwrap().clone();
        self.args(body, args);
        let flat = self.flat(&frame.args.1);
        let slots = body.pop(&flat);
        let address = self.area(body, &frame.ty);
        body.extend([I::LocalGet(address), I::I32Const(point as i32), I::I32Store(word(POINT))]);
        self.store(body, (address, frame.args.0), &slots, &frame.args.1);
        for (offset, local, ty) in &frame.live {
            let slots = body.names[local].clone();
            self.store(body, (address, *offset), &slots, ty);
        }

        let mut params = flat;
        if params.len() > MAX_IMPORT_PARAMS {
            params = vec![ValType::I32];
            body.extend([I::LocalGet(address), I::I32Const(frame.args.0 as i32), I::I32Add]);
        } else {
            body.push_slots(&slots, &params);
        }
        if !self.flat(&frame.ret.1).is_empty() {
            params.push(ValType::I32);
            body.extend([I::LocalGet(address), I::I32Const(frame.ret.0 as i32), I::I32Add]);
        }
        self.uses_realloc |= self.layouts().is_counted(&frame.ret.1);
        let ty = self.type_index(params, vec![ValType::I32]);
        let function = self.imported_function(&import, ty);
        let status = body.temp(ValType::I32);
        body.extend([I::Call(function), I::LocalTee(status)]);
        body.extend([I::I32Const(15), I::I32And, I::I32Const(RETURNED), I::I32Eq]);
        body.push(I::If(BlockType::Empty));
        let resume = self.function(Key::Resume(body.task.unwrap(), point));
        body.extend([I::LocalGet(address), I::ReturnCall(resume), I::End]);

        body.extend([I::LocalGet(address), I::LocalGet(status), I::I32Const(4), I::I32ShrU]);
        body.extend([I::I32Store(word(SUBTASK)), I::LocalGet(address)]);
        self.builtin(body, ROOT, "[waitable-set-new]", &[], true);
        body.push(I::I32Store(word(SET)));
        body.extend([I::LocalGet(address), I::I32Load(word(SUBTASK))]);
        body.extend([I::LocalGet(address), I::I32Load(word(SET))]);
        self.builtin(body, ROOT, "[waitable-join]", &[ValType::I32; 2], false);
        body.push(I::LocalGet(address));
        self.builtin(body, ROOT, "[context-set-0]", &[ValType::I32], false);
        wait(body, address);
    }

    /// Continues with what follows a call, given the frame with its result.
    pub(super) fn resume(&mut self, id: DefId, point: usize) -> (u32, Body) {
        let code = self.code(id).clone();
        let (local, _, rest, frame) = self.point(&code, point);
        let (index, mut body) = self.new_function(vec![ValType::I32], vec![ValType::I32]);
        body.task = Some(id);
        body.owner = Some(id);
        self.drop_at(&mut body, frame.args.0, &frame.args.1);
        self.load(&mut body, &At::Memory(0, frame.ret.0), &frame.ret.1);
        self.bind(&mut body, local, &frame.ret.1);
        for (offset, local, ty) in &frame.live {
            self.load(&mut body, &At::Memory(0, *offset), ty);
            self.bind(&mut body, *local, ty);
        }
        self.free_area(&mut body, 0);
        self.steps(&mut body, &code, rest, point + 1);
        (index, body)
    }

    /// Drops a value in the frame, which is the first parameter.
    fn drop_at(&mut self, body: &mut Body, offset: u32, ty: &Type) {
        if self.layouts().is_counted(ty) {
            self.load(body, &At::Memory(0, offset), ty);
            let slots: Slots = body.pop(&self.flat(ty));
            self.drop(body, &slots, ty);
            body.free_slots(slots);
        }
    }

    /// The function that is told about events.
    pub(super) fn callback(&mut self, id: DefId) -> (u32, Body) {
        let code = self.code(id).clone();
        let count = self.point_count(&code);
        let (index, mut body) = self.new_function(vec![ValType::I32; 3], vec![ValType::I32]);
        let (event, state) = (0, 2);
        if count == 0 {
            // It never waits.
            body.push(I::Unreachable);
            return (index, body);
        }
        self.builtin(&mut body, ROOT, "[context-get-0]", &[], true);
        let frame = body.temp(ValType::I32);
        body.push(I::LocalSet(frame));
        body.extend([I::LocalGet(event), I::I32Const(EVENT_CANCELLED), I::I32Eq]);
        body.push(I::If(BlockType::Empty));
        self.dispatch(&mut body, frame, count, |point| Key::Cancel(id, point));
        body.push(I::End);
        // A call that has only started changes nothing.
        body.extend([I::LocalGet(event), I::I32Const(EVENT_SUBTASK), I::I32Ne]);
        body.extend([I::LocalGet(state), I::I32Const(RETURNED), I::I32Ne, I::I32Or]);
        body.push(I::If(BlockType::Empty));
        wait(&mut body, frame);
        body.extend([I::Return, I::End]);
        self.leave_set(&mut body, frame);
        self.end_subtask(&mut body, frame);
        self.dispatch(&mut body, frame, count, |point| Key::Resume(id, point));
        (index, body)
    }

    /// Continues with the function for the call that a frame waits for.
    fn dispatch(&mut self, body: &mut Body, frame: u32, count: usize, key: impl Fn(usize) -> Key) {
        for point in 0..count {
            let function = self.function(key(point));
            if point + 1 < count {
                body.extend([I::LocalGet(frame), I::I32Load(word(POINT))]);
                body.extend([I::I32Const(point as i32), I::I32Eq, I::If(BlockType::Empty)]);
            }
            body.extend([I::LocalGet(frame), I::ReturnCall(function)]);
            if point + 1 < count {
                body.push(I::End);
            }
        }
    }

    /// Takes the subtask out of its set, without which it can't be cancelled or dropped.
    fn leave_set(&mut self, body: &mut Body, frame: u32) {
        body.extend([I::LocalGet(frame), I::I32Load(word(SUBTASK)), I::I32Const(0)]);
        self.builtin(body, ROOT, "[waitable-join]", &[ValType::I32; 2], false);
    }

    fn end_subtask(&mut self, body: &mut Body, frame: u32) {
        body.extend([I::LocalGet(frame), I::I32Load(word(SUBTASK))]);
        self.builtin(body, ROOT, "[subtask-drop]", &[ValType::I32], false);
        body.extend([I::LocalGet(frame), I::I32Load(word(SET))]);
        self.builtin(body, ROOT, "[waitable-set-drop]", &[ValType::I32], false);
    }

    /// Cancels the call that a frame waits for and drops everything in it.
    pub(super) fn cancel(&mut self, id: DefId, point: usize) -> (u32, Body) {
        let code = self.code(id).clone();
        let (.., frame) = self.point(&code, point);
        let (index, mut body) = self.new_function(vec![ValType::I32], vec![ValType::I32]);
        self.leave_set(&mut body, 0);
        body.extend([I::LocalGet(0), I::I32Load(word(SUBTASK))]);
        self.builtin(&mut body, ROOT, "[subtask-cancel]", &[ValType::I32], true);
        let state = body.temp(ValType::I32);
        body.push(I::LocalSet(state));
        self.end_subtask(&mut body, 0);
        if self.layouts().is_counted(&frame.ret.1) {
            // The call was done before it could be cancelled.
            body.extend([I::LocalGet(state), I::I32Const(RETURNED), I::I32Eq]);
            body.push(I::If(BlockType::Empty));
            self.drop_at(&mut body, frame.ret.0, &frame.ret.1);
            body.push(I::End);
        }
        self.drop_at(&mut body, frame.args.0, &frame.args.1);
        if self.options.fault != Some(Fault::Leak) {
            for (offset, _, ty) in &frame.live {
                self.drop_at(&mut body, *offset, ty);
            }
        }
        self.free_area(&mut body, 0);
        self.builtin(&mut body, EXPORT_ROOT, "[task-cancel]", &[], false);
        body.push(I::I32Const(EXIT));
        (index, body)
    }
}

/// Pushes the code that asks for the next event of a frame's set.
fn wait(body: &mut Body, frame: u32) {
    body.extend([I::LocalGet(frame), I::I32Load(word(SET)), I::I32Const(4), I::I32Shl]);
    body.extend([I::I32Const(WAIT), I::I32Or]);
}
