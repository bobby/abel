//! Functions that may suspend, and the tasks that run them.
//!
//! Such a function takes the address of its caller's frame after its parameters, and
//! returns zero once it is done, with its result in that frame. If it has to wait, it
//! returns the frame of the import that it waits for instead, and its callers return the
//! same, each after saving what it still needs in a frame of its own. A function allocates
//! its frame when it first calls something that may suspend, and uses it for all such
//! calls. A tail call passes the caller's frame on, so it needs none.
//!
//! To continue, a function is called again with its frame. It skips the code before the
//! place where it left, loads what it saved, and goes on as if the call had just returned.
//! All other code is therefore the same for the first call and the later ones.
//!
//! The canonical ABI calls an async export once to start it, and then its callback for
//! each event. When an import is done, the callback continues its caller, then that
//! function's caller, and so on, until one waits again or the task is done. This part is
//! the same for all programs and is in `runtime.wat`, as are the tasks of `spawn`.

use super::data::{At, Slots, parameters};
use super::wit::{Convert, export_module, tuple};
use super::{Body, Emitter, Fault, Key, Trap};
use crate::ir::{Await, Callee, Expr, ExprKind, Function};
use crate::layout::align_to;
use crate::lower::suspend::{first_point, points};
use crate::op::Op;
use crate::runtime::{FINISHED, Runtime};
use crate::state::DefKind;
use crate::types::{Con, Type};
use crate::wit::Import;
use crate::{DefId, LocalId};
use std::sync::Arc;
use wasm_encoder::{BlockType, Instruction as I, MemArg, ValType};

/// More flat parameters than this are passed in memory to an async import.
const MAX_IMPORT_PARAMS: usize = 4;
/// The same for an async export's parameters, and for its result.
const MAX_FLAT: usize = 16;

// The first words of a frame. What follows is room for the result of the call that the
// function makes, and then what it saves.
/// The functions in the table that continue and that cancel it.
const RESUME: u32 = 0;
const CANCEL: u32 = 4;
/// The caller's frame.
const PARENT: u32 = 8;
/// Where to continue.
const POINT: u32 = 12;
const RESULT: u32 = 16;

// For an import, the frame ends with its arguments, and has these instead.
/// The function in the table that drops the arguments, or zero once that is done. If the call
/// borrows some, another one takes its place, which drops them at the end.
const DROP_ARGS: u32 = 0;
/// The function that drops the result, or zero if nothing has to be dropped.
const DROP_RESULT: u32 = 4;
const SUBTASK: u32 = 12;
/// The function that takes over the streams and futures in the result, or zero.
const TAKE_RESULT: u32 = 16;
/// Whether the call was cancelled before it took over those in the arguments.
const NOT_STARTED: u32 = 20;
pub const ARGS: u32 = 24;

/// Where the frame that a fiber's code returns to is in the fiber's block. `runtime.wat`
/// describes fibers.
const FIBER_FRAME: u32 = 32;

// The states of a subtask. The first is the only one in which its arguments are in use.
const STARTING: i32 = 0;
const RETURNED: i32 = 2;

const WORD: ValType = ValType::I32;

/// What the code of a function that may suspend needs to know.
#[derive(Clone)]
pub(super) struct Waiting {
    name: String,
    /// Locals with the caller's frame, its own or zero, and where to continue or zero.
    parent: u32,
    frame: u32,
    resume: u32,
    /// A local for what the function returns while it waits, and the block to leave then.
    leaf: u32,
    exit: u32,
    /// `None` if the function has nothing to do after a call that may suspend.
    layout: Option<Arc<Frame>>,
    /// The functions in the table for `RESUME` and `CANCEL`.
    slots: [I<'static>; 2],
}

struct Frame {
    size: u32,
    saved: Vec<(LocalId, Type, u32)>,
}

impl Frame {
    fn find(&self, local: LocalId) -> &(LocalId, Type, u32) {
        self.saved.iter().find(|(l, ..)| *l == local).unwrap()
    }
}

pub(super) fn load(offset: u32) -> I<'static> {
    I::I32Load(MemArg { offset: offset.into(), align: 2, memory_index: 0 })
}

pub(super) fn store(offset: u32) -> I<'static> {
    I::I32Store(MemArg { offset: offset.into(), align: 2, memory_index: 0 })
}

/// Something to do before the rest of an expression.
enum Step<'a> {
    Let(LocalId, &'a Expr),
    Effect(&'a Expr),
    Drop(&'a [LocalId]),
}

impl Step<'_> {
    fn first_point(&self) -> Option<u32> {
        match self {
            Step::Let(_, expr) | Step::Effect(expr) => first_point(expr),
            Step::Drop(_) => None,
        }
    }
}

impl Emitter<'_> {
    /// Calls a function of the canonical ABI itself.
    fn builtin(&mut self, body: &mut Body, module: &str, name: &str, params: &[ValType]) {
        let ty = self.type_index(params.to_vec(), Vec::new());
        let import = Import { module: module.into(), name: name.into(), suspends: false };
        let function = self.imported_function(&import, ty);
        body.push(I::Call(function));
    }

    /// Whether a definition is called as a function that may suspend.
    pub(super) fn suspends(&self, id: DefId) -> bool {
        if self.direct {
            return false;
        }
        match &self.state.def(id).kind {
            // A broken one has no code.
            Some(DefKind::Function { signature, .. }) => signature.suspends(),
            _ => self.lowering.code(Some(id)).functions[0].suspends,
        }
    }

    fn callee_suspends(&self, body: &Body, callee: Callee) -> bool {
        match callee {
            Callee::Def(id) => self.suspends(id),
            Callee::Local(i) => {
                !self.direct && self.lowering.code(body.owner).functions[i].suspends
            }
        }
    }

    /// Allocates a frame, leaving its address in a local.
    fn new_frame(&mut self, body: &mut Body, size: u32, name: String, to: u32) {
        let tag = self.tag_named(name);
        body.extend([I::I32Const(size as i32), I::I32Const(tag)]);
        self.runtime_call(body, "alloc");
        body.push(I::LocalSet(to));
    }

    fn frame_layout(&self, owner: Option<DefId>, index: usize) -> Option<Arc<Frame>> {
        let code = self.lowering.code(owner);
        let mut all = Vec::new();
        points(&code.functions[index].body, &mut all);
        let result = all.iter().map(|wait| self.layouts().size_align(&wait.call.ty).0).max()?;
        let mut size = RESULT + result;
        let mut saved: Vec<(LocalId, Type, u32)> = Vec::new();
        for local in all.iter().flat_map(|wait| &wait.kept) {
            if saved.iter().any(|(known, ..)| known == local) {
                continue;
            }
            let ty = &code.locals[local.0 as usize];
            let (own, align) = self.layouts().size_align(ty);
            size = size.next_multiple_of(align);
            saved.push((*local, ty.clone(), size));
            size += own;
        }
        Some(Arc::new(Frame { size, saved }))
    }

    /// Compiles a function that may suspend. `first` is the parameter after its own.
    pub(super) fn suspending_body(
        &mut self,
        body: &mut Body,
        index: usize,
        function: &Function,
        first: u32,
    ) {
        let (parent, frame) = (first, first + 1);
        self.uses_memory = true;
        if let ExprKind::Import(import, borrows) = &function.body.kind {
            return self.async_import(body, (import, borrows), function, parent);
        }
        let owner = body.owner;
        let layout = self.frame_layout(owner, index);
        let (mut resume, mut leaf, mut slots) = (0, 0, [I::Nop, I::Nop]);
        if let Some(layout) = &layout {
            slots =
                [Key::Resume(owner, index), Key::Cancel(owner, index)].map(|k| self.table_slot(k));
            resume = body.new_local(WORD);
            leaf = body.new_local(WORD);
            // All places where the function waits share the code that loads and saves its
            // locals, so that also does this for those that aren't needed at the place.
            for (local, ty, _) in &layout.saved {
                if !body.names.contains_key(local) {
                    let flat = self.flat(ty);
                    let slots = flat.iter().map(|ty| (I::LocalGet(body.new_local(*ty)), *ty));
                    let slots = slots.collect();
                    body.names.insert(*local, slots);
                    body.types.insert(*local, ty.clone());
                }
            }
            body.extend([I::LocalGet(frame), I::If(BlockType::Empty)]);
            body.extend([I::LocalGet(frame), load(POINT), I::LocalSet(resume)]);
            for (local, ty, offset) in &layout.saved {
                self.load(body, &At::Memory(frame, *offset), ty);
                for (get, _) in body.names[local].clone().iter().rev() {
                    let I::LocalGet(slot) = get else { unreachable!("each has its own locals") };
                    body.push(I::LocalSet(*slot));
                }
            }
            body.extend([I::End, I::Block(BlockType::Empty)]);
        }
        let name = self.function_name(&self.key(body, Callee::Local(index)));
        let exit = body.depth;
        body.waiting = Some(Waiting { name, parent, frame, resume, leaf, exit, layout, slots });
        self.expr(body, &function.body, true);
        self.leave(body, &function.ret);
        let layout = body.waiting.as_ref().and_then(|waiting| waiting.layout.clone());
        if let Some(layout) = layout {
            body.extend([I::Return, I::End]);
            for (local, ty, offset) in &layout.saved {
                let slots = body.names[local].clone();
                self.store(body, (frame, *offset), &slots, ty);
            }
            body.push(I::LocalGet(leaf));
        }
    }

    /// Hands the value on the stack to the caller, leaving what the function returns then.
    pub(super) fn leave(&mut self, body: &mut Body, ty: &Type) {
        let waiting = body.waiting.clone().unwrap();
        self.store_popped(body, (waiting.parent, RESULT), ty);
        self.free_frame(body, &waiting);
        body.push(I::I32Const(0));
    }

    fn store_popped(&mut self, body: &mut Body, at: (u32, u32), ty: &Type) {
        let slots = body.pop(&self.flat(ty));
        self.store(body, at, &slots, ty);
        body.free_slots(slots);
    }

    /// Frees a function's own frame if it has one.
    fn free_frame(&mut self, body: &mut Body, waiting: &Waiting) {
        if waiting.layout.is_some() {
            body.extend([I::LocalGet(waiting.frame), I::If(BlockType::Empty)]);
            self.free_area(body, waiting.frame);
            body.push(I::End);
        }
    }

    /// Calls something that may suspend.
    pub(super) fn wait(&mut self, body: &mut Body, wait: &Await, tail: bool) {
        // A method can be declared to suspend when an implementation doesn't.
        let suspends = match &wait.call.kind {
            ExprKind::Call(callee, _) => self.callee_suspends(body, *callee),
            _ => !self.direct,
        };
        if !suspends {
            return self.expr(body, &wait.call, tail);
        }
        let waiting = body.waiting.clone().expect("only such functions call others");
        let Waiting { parent, frame, resume, leaf, exit, .. } = waiting;
        let ty = &wait.call.ty;
        let Some(point) = wait.point else {
            // The callee returns to this function's caller.
            let call = self.push_args(body, &wait.call);
            self.free_frame(body, &waiting);
            body.push(I::LocalGet(parent));
            return self.enter(body, call, true);
        };
        let layout = waiting.layout.clone().unwrap();
        body.extend([I::LocalGet(resume), I::I32Eqz, I::If(BlockType::Empty)]);
        let call = self.push_args(body, &wait.call);
        body.extend([I::LocalGet(frame), I::I32Eqz, I::If(BlockType::Empty)]);
        let name = format!("frame of {}", waiting.name);
        self.new_frame(body, layout.size, name, frame);
        for (offset, slot) in [RESUME, CANCEL].into_iter().zip(&waiting.slots) {
            body.extend([I::LocalGet(frame), slot.clone(), store(offset)]);
        }
        body.extend([I::LocalGet(frame), I::LocalGet(parent), store(PARENT), I::End]);
        body.push(I::LocalGet(frame));
        if let Call::Function(callee) = call
            && self.enters_library(body, *callee)
        {
            // As for other calls. The next instruction is the callee's own frame.
            body.sites.push((body.instructions.len() + 1, Some(wait.call.span), Trap::Inside));
        }
        self.enter(body, call, false);
        body.extend([I::LocalTee(leaf), I::If(BlockType::Empty)]);
        body.extend([I::LocalGet(frame), I::I32Const(point as i32), store(POINT)]);
        body.push(I::Br(body.depth - exit));
        body.extend([I::End, I::Else, I::I32Const(0), I::LocalSet(resume), I::End]);
        self.load(body, &At::Memory(frame, RESULT), ty);
    }

    /// Pushes the arguments of a call. For a function value, returns the types of the
    /// parameters.
    fn push_args<'c>(&mut self, body: &mut Body, call: &'c Expr) -> Call<'c> {
        match &call.kind {
            ExprKind::Call(callee, args) => {
                self.args(body, args);
                Call::Function(callee)
            }
            ExprKind::CallValue(parts) => {
                // The index of the function comes last on the stack.
                let params = self.value_args(body, parts);
                let index = body.temp(WORD);
                body.push(I::LocalSet(index));
                Call::Value(params, index)
            }
            ExprKind::Op(op, args) => {
                self.args(body, args);
                Call::Op(*op, &call.ty)
            }
            _ => unreachable!("only calls suspend"),
        }
    }

    /// Calls a function that may suspend, with its arguments and a frame on the stack.
    fn enter(&mut self, body: &mut Body, call: Call, tail: bool) {
        match call {
            Call::Function(callee) => {
                body.push(I::I32Const(0));
                if let (Callee::Def(id), true) = (*callee, self.session) {
                    let mut params = self.flat_params(self.state.signature(id));
                    params.extend([WORD; 2]);
                    let slot = self.slot(id);
                    body.push(slot);
                    return self.call_indirect(body, params, vec![WORD], tail);
                }
                let function = self.function(self.key(body, *callee));
                body.push(if tail { I::ReturnCall(function) } else { I::Call(function) });
            }
            Call::Value(mut params, index) => {
                params.push(WORD);
                body.push(I::LocalGet(index));
                self.call_indirect(body, params, vec![WORD], tail);
                body.free.push((WORD, index));
            }
            Call::Op(op, ty) => {
                if op == Op::Finally {
                    let size = self.layouts().size_align(ty).0;
                    let slots = ["fiber_guard_resume", "fiber_guard_cancel"]
                        .map(|name| self.table_slot(Key::Runtime(Runtime::named(name))));
                    body.push(I::I32Const(size as i32));
                    body.extend(slots);
                }
                self.runtime_call(body, op.of_tasks().expect("it waits"));
                if tail {
                    body.push(I::Return);
                }
            }
        }
    }

    /// Ends a function that is called as one that may suspend: calls another, whose
    /// arguments are on the stack, with the frame in a local.
    pub(super) fn call_waiting(
        &mut self,
        body: &mut Body,
        callee: Callee,
        parent: u32,
        ret: &Type,
    ) {
        if self.callee_suspends(body, callee) {
            body.push(I::LocalGet(parent));
            return self.enter(body, Call::Function(&callee), true);
        }
        self.call_function(body, callee, false);
        self.uses_memory = true;
        self.store_popped(body, (parent, RESULT), ret);
        body.push(I::I32Const(0));
    }

    /// Emits an expression with places where the function can continue so that they are
    /// reached then, without repeating what comes before. Returns whether it has any.
    pub(super) fn expr_around_points(&mut self, body: &mut Body, expr: &Expr, tail: bool) -> bool {
        let Waiting { resume, layout: Some(_), .. } = *body.waiting.as_ref().unwrap() else {
            return false;
        };
        // On the way to a place, only what comes before it is skipped.
        let before = |point: u32| [I::LocalGet(resume), I::I32Const(point as i32), I::I32LtU];
        match &expr.kind {
            ExprKind::Let(..) | ExprKind::Do(..) | ExprKind::Drop(..) => {
                let (mut steps, mut rest) = (Vec::new(), expr);
                loop {
                    rest = match &rest.kind {
                        ExprKind::Let(local, value, rest) => {
                            steps.push(Step::Let(*local, value));
                            rest
                        }
                        ExprKind::Do(first, rest) => {
                            steps.extend(first.iter().map(Step::Effect));
                            rest
                        }
                        ExprKind::Drop(locals, rest) => {
                            steps.push(Step::Drop(locals));
                            rest
                        }
                        _ => break,
                    };
                }
                self.steps(body, &steps, first_point(rest));
                self.expr(body, rest, tail);
            }
            ExprKind::If(condition, then, other) => {
                let [in_then, in_other] = [then, other].map(|expr| first_point(expr));
                let Some(first) = in_then.or(in_other) else { return false };
                body.extend(before(first));
                body.push(I::If(BlockType::Result(WORD)));
                self.expr(body, condition, false);
                body.push(I::Else);
                match (in_then, in_other) {
                    (Some(_), Some(other)) => body.extend(before(other)),
                    (in_then, _) => body.push(I::I32Const(in_then.is_some() as i32)),
                }
                body.push(I::End);
                let block = self.block_type(&expr.ty);
                body.push(I::If(block));
                self.expr(body, then, tail);
                body.push(I::Else);
                self.expr(body, other, tail);
                body.push(I::End);
            }
            ExprKind::Loop(l) => {
                let steps: Vec<_> =
                    l.params.iter().zip(&l.values).map(|(l, v)| Step::Let(*l, v)).collect();
                self.steps(body, &steps, first_point(&l.body));
                let block = self.block_type(&expr.ty);
                body.push(I::Loop(block));
                body.loops.insert(l.id, body.depth);
                self.expr(body, &l.body, tail);
                body.push(I::End);
            }
            _ => return false,
        }
        true
    }

    /// Does one thing after another, skipping what comes before the place to continue at.
    /// `next` is the first place in what follows.
    fn steps(&mut self, body: &mut Body, steps: &[Step], mut next: Option<u32>) {
        let resume = body.waiting.as_ref().unwrap().resume;
        let mut guards = Vec::new();
        for step in steps.iter().rev() {
            guards.push(next);
            next = step.first_point().or(next);
        }
        // One check is enough for several steps.
        let mut open = None;
        for (step, guard) in steps.iter().zip(guards.into_iter().rev()) {
            if open != guard {
                if open.is_some() {
                    body.push(I::End);
                }
                if let Some(point) = guard {
                    body.extend([I::LocalGet(resume), I::I32Const(point as i32), I::I32LtU]);
                    body.push(I::If(BlockType::Empty));
                }
                open = guard;
            }
            match step {
                Step::Let(local, value) => {
                    self.expr(body, value, false);
                    self.bind(body, *local, &value.ty);
                }
                Step::Effect(expr) => self.effect(body, expr),
                Step::Drop(locals) => self.drop_locals(body, locals),
            }
        }
        if open.is_some() {
            body.push(I::End);
        }
    }

    /// Calls a function again that waited.
    pub(super) fn resume(&mut self, owner: Option<DefId>, index: usize) -> (u32, Body) {
        let code = self.lowering.code(owner);
        let (ty, mut body) = self.new_function(vec![WORD], vec![WORD]);
        body.owner = owner;
        for local in &code.functions[index].params {
            // It saved those that it needs.
            let flat = self.flat(&code.locals[local.0 as usize]);
            body.extend(flat.into_iter().map(super::data::zero));
        }
        body.extend([I::LocalGet(0), load(PARENT), I::LocalGet(0)]);
        let function = self.function(self.key(&body, Callee::Local(index)));
        body.push(I::ReturnCall(function));
        (ty, body)
    }

    /// What a function's frame holds at each place where it can wait.
    pub(super) fn saved(&self, owner: Option<DefId>, index: usize) -> Vec<(u32, Vec<(u32, Type)>)> {
        let code = self.lowering.code(owner);
        let layout = self.frame_layout(owner, index).expect("it has a frame");
        let mut all = Vec::new();
        points(&code.functions[index].body, &mut all);
        let saved = |local: &LocalId| {
            let (_, ty, offset) = layout.find(*local);
            self.layouts().is_counted(ty).then(|| (*offset, ty.clone()))
        };
        all.iter()
            .map(|wait| (wait.point.unwrap(), wait.kept.iter().filter_map(saved).collect()))
            .collect()
    }

    /// Drops what a function saved when it waited.
    pub(super) fn cancel(&mut self, owner: Option<DefId>, index: usize) -> (u32, Body) {
        let code = self.lowering.code(owner);
        let layout = self.frame_layout(owner, index).unwrap();
        let (ty, mut body) = self.new_function(vec![WORD], Vec::new());
        let mut all = Vec::new();
        points(&code.functions[index].body, &mut all);
        if self.options.fault == Some(Fault::Leak) {
            all.clear();
        }
        for wait in all {
            let saved: Vec<_> = (wait.kept.iter().map(|local| layout.find(*local)))
                .filter(|(_, ty, _)| self.layouts().is_counted(ty))
                .collect();
            if saved.is_empty() {
                continue;
            }
            body.extend([I::LocalGet(0), load(POINT), I::I32Const(wait.point.unwrap() as i32)]);
            body.extend([I::I32Eq, I::If(BlockType::Empty)]);
            for (_, ty, offset) in saved {
                self.drop_at(&mut body, (0, *offset), ty);
            }
            body.push(I::End);
        }
        self.free_area(&mut body, 0);
        (ty, body)
    }

    /// Drops a value in memory.
    pub(super) fn drop_at(&mut self, body: &mut Body, (base, offset): (u32, u32), ty: &Type) {
        self.load(body, &At::Memory(base, offset), ty);
        let slots: Slots = body.pop(&self.flat(ty));
        self.drop(body, &slots, ty);
        body.free_slots(slots);
    }

    /// Drops the arguments of a call that has started or was cancelled before that. What it
    /// only borrows is dropped when it is over.
    pub(super) fn drop_args(&mut self, ty: &Type, borrows: &[bool]) -> (u32, Body) {
        let (index, mut body) = self.new_function(vec![WORD], Vec::new());
        if self.state.has_handle(ty) {
            body.extend([I::LocalGet(0), load(NOT_STARTED), I::If(BlockType::Empty)]);
            self.convert_args(&mut body, (0, ARGS), ty, borrows, Convert::Take);
            body.push(I::Else);
            self.convert_args(&mut body, (0, ARGS), ty, borrows, Convert::Forget);
            body.push(I::End);
        }
        self.drop_at(&mut body, (0, ARGS), ty);
        if let Some(lent) = self.lent(ty, borrows) {
            let next = self.table_slot(Key::DropLent(lent.0, lent.1));
            body.extend([I::LocalGet(0), next, store(DROP_ARGS)]);
        }
        (index, body)
    }

    pub(super) fn drop_lent(&mut self, ty: &Type, offset: u32) -> (u32, Body) {
        let (index, mut body) = self.new_function(vec![WORD], Vec::new());
        self.drop_at(&mut body, (0, offset), ty);
        (index, body)
    }

    /// The resources that a call borrows, and where its frame keeps them: after the arguments,
    /// which have their numbers.
    fn lent(&self, args: &Type, borrows: &[bool]) -> Option<(Type, u32)> {
        let Type::Con(_, parts) = args else { unreachable!("it is a tuple") };
        let lent = parts.iter().zip(borrows).filter(|(_, borrows)| **borrows);
        let lent = Type::new(Con::Tuple, lent.map(|(ty, _)| ty.clone()));
        let offset = align_to(ARGS + self.layouts().size_align(args).0, 4);
        borrows.contains(&true).then_some((lent, offset))
    }

    /// Takes over the streams and futures in the result of an import.
    pub(super) fn take_result(&mut self, ty: &Type) -> (u32, Body) {
        let (index, mut body) = self.new_function(vec![WORD], Vec::new());
        let parent = body.new_local(WORD);
        body.extend([I::LocalGet(0), load(PARENT), I::LocalSet(parent)]);
        self.convert(&mut body, (parent, RESULT), ty, Convert::Take);
        (index, body)
    }

    pub(super) fn drop_result(&mut self, ty: &Type) -> (u32, Body) {
        let (index, mut body) = self.new_function(vec![WORD], Vec::new());
        let parent = body.new_local(WORD);
        body.extend([I::LocalGet(0), load(PARENT), I::LocalSet(parent)]);
        self.drop_at(&mut body, (parent, RESULT), ty);
        (index, body)
    }

    /// The body of a function that stands for an async import. The import reads its
    /// arguments when it starts, which can be later, and writes its result to the caller's
    /// frame.
    fn async_import(
        &mut self,
        body: &mut Body,
        (import, borrows): (&Import, &Arc<[bool]>),
        function: &Function,
        parent: u32,
    ) {
        let types: Vec<_> = function.params.iter().map(|l| body.types[l].clone()).collect();
        let slots: Slots = function.params.iter().flat_map(|l| body.names[l].clone()).collect();
        self.replaced_async_import(body, &slots, &types, parent);
        let args = Type::new(crate::types::Con::Tuple, types);
        let is_counted = self.layouts().is_counted(&args);
        let lent = self.lent(&args, borrows);
        let size = match &lent {
            Some((ty, offset)) => offset + self.layouts().size_align(ty).0,
            None => ARGS + self.layouts().size_align(&args).0,
        };
        let name = format!("call of {}", import.name);
        let leaf = body.new_local(WORD);
        let status = body.new_local(WORD);
        let mut params = self.flat(&args);
        let has_many = params.len() > MAX_IMPORT_PARAMS;
        let gives = self.state.has_handle(&args);
        let takes = self.state.has_handle(&function.ret);
        let in_memory = has_many || gives;
        if in_memory {
            self.new_frame(body, size, name.clone(), leaf);
            self.store(body, (leaf, ARGS), &slots, &args);
        }
        if gives {
            self.convert_args(body, (leaf, ARGS), &args, borrows, Convert::Give);
        }
        if let Some((ty, offset)) = &lent {
            let params = function.params.iter().zip(&**borrows).filter(|(_, borrows)| **borrows);
            let slots: Slots = params.flat_map(|(l, _)| body.names[l].clone()).collect();
            self.store(body, (leaf, *offset), &slots, ty);
        }
        if has_many {
            params = vec![WORD];
            body.extend([I::LocalGet(leaf), I::I32Const(ARGS as i32), I::I32Add]);
        } else if gives {
            self.load(body, &At::Memory(leaf, ARGS), &args);
        } else {
            body.push_slots(&slots, &params);
        }
        if !self.flat(&function.ret).is_empty() {
            params.push(WORD);
            body.extend([I::LocalGet(parent), I::I32Const(RESULT as i32), I::I32Add]);
        }
        let has_result = self.layouts().is_counted(&function.ret);
        self.uses_realloc |= has_result;
        let ty = self.type_index(params, vec![WORD]);
        let index = self.imported_function(import, ty);
        body.extend([I::Call(index), I::LocalTee(status), I::I32Const(15), I::I32And]);
        let state = body.new_local(WORD);
        body.push(I::LocalSet(state));
        if is_counted {
            body.extend([I::LocalGet(state), I::I32Const(STARTING), I::I32Ne]);
            body.push(I::If(BlockType::Empty));
            if gives {
                self.convert_args(body, (leaf, ARGS), &args, borrows, Convert::Forget);
                self.drop_at(body, (leaf, ARGS), &args);
            } else {
                self.drop(body, &slots, &args);
            }
            body.push(I::End);
        }
        body.extend([I::LocalGet(state), I::I32Const(RETURNED), I::I32Eq]);
        body.push(I::If(BlockType::Empty));
        if let Some((ty, offset)) = &lent {
            self.drop_at(body, (leaf, *offset), ty);
        }
        if in_memory {
            self.free_area(body, leaf);
        }
        if takes {
            self.convert(body, (parent, RESULT), &function.ret, Convert::Take);
        }
        body.extend([I::I32Const(0), I::Return, I::End]);
        if !in_memory {
            let size = if is_counted { size } else { ARGS };
            self.new_frame(body, size, name, leaf);
            if is_counted {
                self.store(body, (leaf, ARGS), &slots, &args);
            }
        }
        body.push(I::LocalGet(leaf));
        if is_counted {
            let drop = self.table_slot(Key::DropArgs(args, borrows.clone()));
            let later = match lent {
                Some((ty, offset)) => self.table_slot(Key::DropLent(ty, offset)),
                None => I::I32Const(0),
            };
            body.extend([drop, later, I::LocalGet(state)]);
            body.extend([I::I32Const(STARTING), I::I32Eq, I::Select]);
        } else {
            body.push(I::I32Const(0));
        }
        body.extend([store(DROP_ARGS), I::LocalGet(leaf)]);
        body.push(match has_result {
            true => self.table_slot(Key::DropResult(function.ret.clone())),
            false => I::I32Const(0),
        });
        body.extend([store(DROP_RESULT), I::LocalGet(leaf)]);
        body.push(match takes {
            true => self.table_slot(Key::TakeResult(function.ret.clone())),
            false => I::I32Const(0),
        });
        body.extend([store(TAKE_RESULT), I::LocalGet(leaf), I::I32Const(0), store(NOT_STARTED)]);
        body.extend([I::LocalGet(leaf), I::LocalGet(parent), store(PARENT)]);
        body.extend([I::LocalGet(leaf), I::LocalGet(status), I::I32Const(4), I::I32ShrU]);
        body.extend([store(SUBTASK), I::LocalGet(leaf)]);
    }

    /// Calls what `with-redefs` has replaced an async import with, if anything.
    fn replaced_async_import(
        &mut self,
        body: &mut Body,
        params: &Slots,
        types: &[Type],
        parent: u32,
    ) {
        let Some(held) = self.replacement(body) else { return };
        let [is_some, index, environment] = &self.global(held)[..] else {
            unreachable!("a function has two parts")
        };
        body.extend([is_some.0.clone(), I::If(BlockType::Empty)]);
        let slots = [is_some, index, environment].map(Clone::clone);
        self.retain(body, &slots, self.type_of(held));
        let mut flat: Vec<_> = types.iter().flat_map(|ty| self.flat(ty)).collect();
        body.push_slots(params, &flat);
        flat.extend([WORD; 2]);
        body.extend([environment.0.clone(), I::LocalGet(parent), index.0.clone()]);
        self.call_indirect(body, flat, vec![WORD], true);
        body.push(I::End);
    }

    pub(super) fn async_export(&mut self, name: &str, id: DefId) -> Vec<(String, u32)> {
        let signature = self.state.signature(id);
        self.uses_realloc |= signature.params.iter().any(|ty| self.layouts().is_counted(ty))
            || self.flat_params(signature).len() > MAX_FLAT;
        self.lifted.insert(id, name.to_owned());
        vec![
            (name.to_owned(), self.function(Key::Start(id))),
            (format!("[callback]{name}"), self.runtime_function("fiber_deliver")),
        ]
    }

    /// Starts a fiber for a call of an async export, or for a form of a session, returning a
    /// local with its address and one with the frame that its code returns to.
    fn new_fiber(&mut self, body: &mut Body, ret: &Type, done: I<'static>) -> (u32, u32) {
        let [fiber, base] = [(); 2].map(|()| body.new_local(WORD));
        let size = self.layouts().size_align(ret).0;
        body.extend([I::I32Const(size as i32), done, I::I32Const(self.session as i32)]);
        self.runtime_call(body, "fiber_start");
        body.extend([I::LocalTee(fiber), I::I32Const(FIBER_FRAME as i32), I::I32Add]);
        body.push(I::LocalSet(base));
        (fiber, base)
    }

    /// The type of a value or of the expression being evaluated.
    fn type_of_one(&self, owner: Option<DefId>) -> Type {
        self.lowering.code(owner).functions[0].ret.clone()
    }

    /// Starts something in a session that can wait. Returns what an export's callback does.
    pub(super) fn start_one(&mut self, owner: Option<DefId>) -> (u32, Body) {
        let (index, mut body) = self.new_function(Vec::new(), vec![WORD]);
        body.owner = owner;
        let ret = self.type_of_one(owner);
        // Its result stays in the fiber until `finish_one`.
        let (fiber, base) = self.new_fiber(&mut body, &ret, I::I32Const(0));
        let function = self.function(self.key(&body, Callee::Local(0)));
        body.extend([I::LocalGet(fiber), I::LocalGet(base), I::I32Const(0), I::Call(function)]);
        self.runtime_call(&mut body, "fiber_started");
        (index, body)
    }

    /// Takes the result once that is done.
    pub(super) fn finish_one(&mut self, owner: Option<DefId>) -> (u32, Body) {
        let ret = self.type_of_one(owner);
        let results = if owner.is_none() { self.flat(&ret) } else { Vec::new() };
        let (index, mut body) = self.new_function(Vec::new(), results);
        let fiber = body.new_local(WORD);
        self.finished(&mut body, fiber, &ret);
        if let Some(id) = owner {
            self.set_global(&mut body, id);
        }
        (index, body)
    }

    /// Takes the result of the fiber that `fiber_started` left.
    fn finished(&mut self, body: &mut Body, fiber: u32, ret: &Type) {
        body.extend([I::I32Const(0), load(FINISHED), I::LocalSet(fiber)]);
        body.extend([I::I32Const(0), I::I32Const(0), store(FINISHED)]);
        self.load(body, &At::Memory(fiber, FIBER_FRAME + RESULT), ret);
        self.free_area(body, fiber);
    }

    /// Drops the values that are given to it.
    pub(super) fn drop_all(&mut self, types: &[Type]) -> (u32, Body) {
        let params: Vec<_> = types.iter().flat_map(|ty| self.flat(ty)).collect();
        let (index, mut body) = self.new_function(params.clone(), Vec::new());
        let mut rest = parameters(&params, 0);
        for ty in types {
            let after = rest.split_off(self.flat(ty).len());
            self.drop(&mut body, &rest, ty);
            rest = after;
        }
        (index, body)
    }

    /// Starts an async export.
    pub(super) fn start(&mut self, id: DefId) -> (u32, Body) {
        let signature = self.state.signature(id);
        let flat = self.flat_params(signature);
        let has_many = flat.len() > MAX_FLAT;
        let params = if has_many { vec![WORD] } else { flat.clone() };
        let (index, mut body) = self.new_function(params, vec![WORD]);
        body.owner = Some(id);
        let done = self.table_slot(Key::Done(id));
        let (fiber, base) = self.new_fiber(&mut body, &signature.ret, done);
        body.push(I::LocalGet(fiber));
        if has_many {
            self.load(&mut body, &At::Memory(0, 0), &tuple(signature));
            self.free_area(&mut body, 0);
        } else {
            body.push_slots(&parameters(&flat, 0), &flat);
        }
        self.take_params(&mut body, id);
        if self.suspends(id) {
            body.push(I::LocalGet(base));
            self.enter(&mut body, Call::Function(&Callee::Def(id)), false);
        } else {
            self.call_function(&mut body, Callee::Def(id), false);
            self.store_popped(&mut body, (base, RESULT), &signature.ret);
            body.push(I::I32Const(0));
        }
        self.runtime_call(&mut body, "fiber_started");
        (index, body)
    }

    /// Hands the result in a fiber to the caller of the export.
    pub(super) fn done(&mut self, id: DefId) -> (u32, Body) {
        let (index, mut body) = self.new_function(vec![WORD], Vec::new());
        let ret = &self.state.signature(id).ret;
        let lifted = self.lifted[&id].clone();
        let (module, name) = export_module(&lifted);
        let name = format!("[task-return]{name}");
        let mut flat = self.flat(ret);
        let gives = self.state.has_handle(ret);
        if gives {
            self.convert(&mut body, (0, FIBER_FRAME + RESULT), ret, Convert::Give);
        }
        if flat.len() > MAX_FLAT {
            flat = vec![WORD];
            let offset = (FIBER_FRAME + RESULT) as i32;
            body.extend([I::LocalGet(0), I::I32Const(offset), I::I32Add]);
        } else {
            self.load(&mut body, &At::Memory(0, FIBER_FRAME + RESULT), ret);
        }
        self.builtin(&mut body, &module, &name, &flat);
        if gives {
            self.convert(&mut body, (0, FIBER_FRAME + RESULT), ret, Convert::Forget);
        }
        if self.layouts().is_counted(ret) {
            self.drop_at(&mut body, (0, FIBER_FRAME + RESULT), ret);
        }
        (index, body)
    }

    /// Calls a function that may suspend but doesn't.
    pub(super) fn run(&mut self, id: DefId) -> (u32, Body) {
        let signature = self.state.signature(id);
        let (params, results) = (self.flat_params(signature), self.flat(&signature.ret));
        let (index, mut body) = self.new_function(params.clone(), results);
        body.owner = Some(id);
        let (fiber, base) = self.new_fiber(&mut body, &signature.ret, I::I32Const(0));
        body.push(I::LocalGet(fiber));
        body.push_slots(&parameters(&params, 0), &params);
        body.push(I::LocalGet(base));
        self.enter(&mut body, Call::Function(&Callee::Def(id)), false);
        self.runtime_call(&mut body, "fiber_started");
        body.trap_if(self.state.def(id).span, Trap::Suspends(id));
        self.finished(&mut body, fiber, &signature.ret);
        (index, body)
    }
}

/// How to call what the arguments on the stack are for.
enum Call<'a> {
    Function(&'a Callee),
    /// The types of the parameters, and a local with the index of the function.
    Value(Vec<ValType>, u32),
    /// An operation that waits, with the type of its result.
    Op(Op, &'a Type),
}
