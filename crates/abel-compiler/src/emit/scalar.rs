//! Code for numbers, characters and booleans.

use super::{Body, Emitter, Key, Trap, val_type};
use crate::ir::Expr;
use crate::op::Op;
use crate::types::Prim;
use abel_syntax::Span;
use wasm_encoder::{BlockType, Instruction as I, ValType};

/// The unchecked result of an operation, and what is needed to check it.
struct Raw {
    result: u32,
    /// Operands of a 64-bit operation.
    operands: Option<(u32, u32)>,
    ty: ValType,
}

impl Emitter<'_> {
    /// Operands that agree in sign and fit in 32 bits never reach this function.
    pub(super) fn mul_overflows(&mut self, signed: bool) -> (u32, Body) {
        let (ty, mut body) = self.new_function(vec![ValType::I64; 3], vec![ValType::I32]);
        let [a, b, r] = [0, 1, 2];
        let block = BlockType::Result(ValType::I32);
        body.extend([I::LocalGet(a), I::I64Eqz, I::If(block), I::I32Const(0), I::Else]);
        if signed {
            // Dividing by -1 could itself overflow.
            body.extend([I::LocalGet(a), I::I64Const(-1), I::I64Eq, I::If(block)]);
            body.extend([I::LocalGet(b), I::I64Const(i64::MIN), I::I64Eq, I::Else]);
        }
        let divide = if signed { I::I64DivS } else { I::I64DivU };
        body.extend([I::LocalGet(r), I::LocalGet(a), divide, I::LocalGet(b), I::I64Ne, I::End]);
        if signed {
            body.push(I::End);
        }
        (ty, body)
    }

    pub(super) fn scalar_op(&mut self, body: &mut Body, op: Op, args: &[Expr], expr: &Expr) {
        let (ty, span) = (args[0].ty.prim(), expr.span);
        let wide = val_type(ty) == Some(ValType::I64);
        match op {
            Op::Add | Op::Sub | Op::Mul if ty.is_float() => {
                self.args(body, args);
                body.push(match (op, ty) {
                    (Op::Add, Prim::F32) => I::F32Add,
                    (Op::Sub, Prim::F32) => I::F32Sub,
                    (Op::Mul, Prim::F32) => I::F32Mul,
                    (Op::Add, _) => I::F64Add,
                    (Op::Sub, _) => I::F64Sub,
                    (_, _) => I::F64Mul,
                });
            }
            Op::Add | Op::Sub | Op::Mul => {
                self.args(body, args);
                let raw = body.raw(op, ty);
                self.overflowed(body, op, ty, &raw);
                body.trap_if(span, Trap::Overflow);
                body.push(I::LocalGet(raw.result));
                body.release(raw);
                if matches!(ty, Prim::S32 | Prim::U32) {
                    body.push(I::I32WrapI64);
                }
            }
            Op::Assert => {
                self.args(body, args);
                body.push(I::I32Eqz);
                body.trap_if(expr.span, Trap::Assert);
            }
            Op::BitCount => {
                self.args(body, args);
                body.extend([I::I32Popcnt, I::I64ExtendI32U]);
            }
            Op::FloatBits(from) => {
                self.args(body, args);
                body.push(match from {
                    Prim::F32 => I::I32ReinterpretF32,
                    _ => I::I64ReinterpretF64,
                });
            }
            Op::BitsFloat(to) => {
                self.args(body, args);
                body.push(match to {
                    Prim::F32 => I::F32ReinterpretI32,
                    _ => I::F64ReinterpretI64,
                });
            }
            Op::CheckIndex | Op::CheckRange | Op::CheckItems | Op::CheckArgument => {
                self.args(body, args);
                let types = vec![ValType::I64; args.len()];
                let slots = body.pop(&types);
                let get = |i: usize| slots[i].0.clone();
                match op {
                    Op::CheckIndex => body.extend([get(0), get(1), I::I64GeU]),
                    Op::CheckItems | Op::CheckArgument => body.extend([get(0), I::I64Eqz]),
                    _ => {
                        body.extend([get(0), get(1), I::I64GtU]);
                        body.extend([get(1), get(2), I::I64GtU, I::I32Or]);
                    }
                }
                let trap = match op {
                    Op::CheckItems => Trap::NoItems,
                    Op::CheckArgument => Trap::Argument,
                    _ => Trap::Index,
                };
                body.trap_if(span, trap);
                body.push(get(0));
                body.free_slots(slots);
            }
            Op::AddOverflows | Op::SubOverflows | Op::MulOverflows => {
                let op = match op {
                    Op::AddOverflows => Op::Add,
                    Op::SubOverflows => Op::Sub,
                    _ => Op::Mul,
                };
                self.args(body, args);
                let raw = body.raw(op, ty);
                self.overflowed(body, op, ty, &raw);
                body.release(raw);
            }
            Op::CheckedAdd | Op::CheckedSub | Op::CheckedMul => {
                let op = match op {
                    Op::CheckedAdd => Op::Add,
                    Op::CheckedSub => Op::Sub,
                    _ => Op::Mul,
                };
                self.args(body, args);
                let raw = body.raw(op, ty);
                self.overflowed(body, op, ty, &raw);
                body.extend([I::I32Eqz, I::LocalGet(raw.result)]);
                body.release(raw);
                if matches!(ty, Prim::S32 | Prim::U32) {
                    body.push(I::I32WrapI64);
                }
            }
            Op::WrappingAdd | Op::WrappingSub | Op::WrappingMul => {
                self.args(body, args);
                body.push(match (op, wide) {
                    (Op::WrappingAdd, true) => I::I64Add,
                    (Op::WrappingSub, true) => I::I64Sub,
                    (_, true) => I::I64Mul,
                    (Op::WrappingAdd, _) => I::I32Add,
                    (Op::WrappingSub, _) => I::I32Sub,
                    (_, _) => I::I32Mul,
                });
                body.normalize(ty);
            }
            Op::Neg if ty.is_float() => {
                self.args(body, args);
                body.push(if ty == Prim::F32 { I::F32Neg } else { I::F64Neg });
            }
            Op::Neg => {
                self.args(body, args);
                body.negate(ty, span);
            }
            Op::Abs if ty.is_float() => {
                self.args(body, args);
                body.push(if ty == Prim::F32 { I::F32Abs } else { I::F64Abs });
            }
            Op::Abs => {
                self.args(body, args);
                let value = body.temp(val_type(ty).unwrap());
                body.extend([I::LocalTee(value), zero(ty)]);
                body.push(if wide { I::I64LtS } else { I::I32LtS });
                body.push(I::If(BlockType::Result(val_type(ty).unwrap())));
                body.push(I::LocalGet(value));
                body.negate(ty, span);
                body.extend([I::Else, I::LocalGet(value), I::End]);
                body.free.push((val_type(ty).unwrap(), value));
            }
            Op::Min | Op::Max if ty.is_float() => {
                self.args(body, args);
                body.push(match (op, ty) {
                    (Op::Min, Prim::F32) => I::F32Min,
                    (Op::Max, Prim::F32) => I::F32Max,
                    (Op::Min, _) => I::F64Min,
                    (_, _) => I::F64Max,
                });
            }
            Op::Min | Op::Max => {
                self.args(body, args);
                let (a, b) = body.save_pair(val_type(ty).unwrap());
                body.extend([I::LocalGet(a), I::LocalGet(b), I::LocalGet(a), I::LocalGet(b)]);
                body.push(compare(if op == Op::Min { Op::Lt } else { Op::Gt }, ty));
                body.push(I::Select);
                body.free_pair(val_type(ty).unwrap(), (a, b));
            }
            Op::Div => {
                self.args(body, args);
                body.push(if ty == Prim::F32 { I::F32Div } else { I::F64Div });
            }
            Op::Quot | Op::Rem | Op::Mod => {
                self.args(body, args);
                let val = val_type(ty).unwrap();
                let (a, b) = body.save_pair(val);
                body.extend([I::LocalGet(b), if wide { I::I64Eqz } else { I::I32Eqz }]);
                body.trap_if(span, Trap::DivideByZero);
                if op == Op::Quot && ty.is_signed() {
                    // The most negative value has no positive counterpart.
                    let min = ty.range().0;
                    body.extend([I::LocalGet(a), int_constant(min, ty)]);
                    body.push(if wide { I::I64Eq } else { I::I32Eq });
                    body.extend([I::LocalGet(b), int_constant(-1, ty)]);
                    body.push(if wide { I::I64Eq } else { I::I32Eq });
                    body.push(I::I32And);
                    body.trap_if(span, Trap::Overflow);
                }
                body.extend([I::LocalGet(a), I::LocalGet(b)]);
                body.push(match (op, ty.is_signed(), wide) {
                    (Op::Quot, true, true) => I::I64DivS,
                    (Op::Quot, false, true) => I::I64DivU,
                    (Op::Quot, true, false) => I::I32DivS,
                    (Op::Quot, false, false) => I::I32DivU,
                    (_, true, true) => I::I64RemS,
                    (_, false, true) => I::I64RemU,
                    (_, true, false) => I::I32RemS,
                    (_, false, false) => I::I32RemU,
                });
                if op == Op::Mod && ty.is_signed() {
                    // Move a nonzero remainder to the divisor's sign.
                    let (xor, add, lt, eqz) = match wide {
                        true => (I::I64Xor, I::I64Add, I::I64LtS, I::I64Eqz),
                        false => (I::I32Xor, I::I32Add, I::I32LtS, I::I32Eqz),
                    };
                    body.extend([I::LocalSet(a), I::LocalGet(a), I::LocalGet(b), add]);
                    body.push(I::LocalGet(a));
                    body.extend([I::LocalGet(a), I::LocalGet(b), xor, zero(ty), lt]);
                    body.extend([I::LocalGet(a), eqz, I::I32Eqz, I::I32And, I::Select]);
                }
                body.free_pair(val, (a, b));
            }
            Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge => {
                self.args(body, args);
                body.push(compare(op, ty));
            }
            Op::BitAnd | Op::BitOr | Op::BitXor => {
                self.args(body, args);
                body.push(match (op, wide) {
                    (Op::BitAnd, true) => I::I64And,
                    (Op::BitOr, true) => I::I64Or,
                    (_, true) => I::I64Xor,
                    (Op::BitAnd, false) => I::I32And,
                    (Op::BitOr, false) => I::I32Or,
                    (_, false) => I::I32Xor,
                });
            }
            Op::BitNot => {
                self.args(body, args);
                match wide {
                    true => body.extend([I::I64Const(-1), I::I64Xor]),
                    false => body.extend([I::I32Const(-1), I::I32Xor]),
                }
                body.normalize(ty);
            }
            Op::Shl | Op::Shr => {
                self.args(body, args);
                let amount_type = val_type(args[1].ty.prim()).unwrap();
                let amount = body.temp(amount_type);
                body.push(I::LocalTee(amount));
                // Compared as unsigned, a negative amount is too large as well.
                match amount_type {
                    ValType::I64 => body.extend([I::I64Const(ty.bits() as i64), I::I64GeU]),
                    _ => body.extend([I::I32Const(ty.bits() as i32), I::I32GeU]),
                }
                body.trap_if(span, Trap::ShiftAmount);
                body.push(I::LocalGet(amount));
                body.free.push((amount_type, amount));
                match (wide, amount_type == ValType::I64) {
                    (true, false) => body.push(I::I64ExtendI32U),
                    (false, true) => body.push(I::I32WrapI64),
                    _ => {}
                }
                body.push(match (op, ty.is_signed(), wide) {
                    (Op::Shl, _, true) => I::I64Shl,
                    (Op::Shl, _, false) => I::I32Shl,
                    (_, true, true) => I::I64ShrS,
                    (_, false, true) => I::I64ShrU,
                    (_, true, false) => I::I32ShrS,
                    (_, false, false) => I::I32ShrU,
                });
                body.normalize(ty);
            }
            Op::Sqrt | Op::Floor | Op::Ceil | Op::Trunc => {
                self.args(body, args);
                body.push(match (op, ty) {
                    (Op::Sqrt, Prim::F32) => I::F32Sqrt,
                    (Op::Floor, Prim::F32) => I::F32Floor,
                    (Op::Ceil, Prim::F32) => I::F32Ceil,
                    (_, Prim::F32) => I::F32Trunc,
                    (Op::Sqrt, _) => I::F64Sqrt,
                    (Op::Floor, _) => I::F64Floor,
                    (Op::Ceil, _) => I::F64Ceil,
                    (_, _) => I::F64Trunc,
                });
            }
            Op::Convert(to) => {
                self.args(body, args);
                body.convert(ty, to, span);
            }
            Op::Wrap(to) => {
                self.args(body, args);
                match (wide, val_type(to) == Some(ValType::I64)) {
                    (true, false) => body.push(I::I32WrapI64),
                    (false, true) => body.widen(ty),
                    _ => {}
                }
                body.normalize(to);
            }
            _ => unreachable!("{op:?} works on data"),
        }
    }

    /// Leaves whether an operation's true result doesn't fit in `ty`.
    fn overflowed(&mut self, body: &mut Body, op: Op, ty: Prim, raw: &Raw) {
        let r = raw.result;
        let Some((a, b)) = raw.operands else {
            // The result is exact in a wider type, so check its range.
            let (narrow, max) = (raw.ty == ValType::I32, ty.range().1 as i64);
            body.push(I::LocalGet(r));
            match (ty.is_signed(), narrow) {
                (true, true) => {
                    body.push(if ty == Prim::S8 { I::I32Extend8S } else { I::I32Extend16S });
                    body.extend([I::LocalGet(r), I::I32Ne]);
                }
                (false, true) => body.extend([I::I32Const(max as i32), I::I32GtU]),
                (true, false) => body.extend([I::I64Extend32S, I::LocalGet(r), I::I64Ne]),
                (false, false) => body.extend([I::I64Const(max), I::I64GtU]),
            }
            return;
        };
        let sign_of = |x: (u32, u32), y: (u32, u32)| {
            [
                I::LocalGet(x.0),
                I::LocalGet(x.1),
                I::I64Xor,
                I::LocalGet(y.0),
                I::LocalGet(y.1),
                I::I64Xor,
                I::I64And,
                I::I64Const(0),
                I::I64LtS,
            ]
        };
        match (op, ty.is_signed()) {
            (Op::Add, true) => body.extend(sign_of((a, r), (b, r))),
            (Op::Sub, true) => body.extend(sign_of((a, b), (a, r))),
            (Op::Add, false) => body.extend([I::LocalGet(r), I::LocalGet(a), I::I64LtU]),
            (Op::Sub, false) => body.extend([I::LocalGet(a), I::LocalGet(b), I::I64LtU]),
            (_, signed) => {
                // Two 32-bit operands can't overflow, and need no division.
                if signed {
                    for x in [a, b] {
                        body.extend([I::LocalGet(x), I::I64Extend32S, I::LocalGet(x), I::I64Eq]);
                    }
                    body.push(I::I32And);
                } else {
                    body.extend([I::LocalGet(a), I::LocalGet(b), I::I64Or]);
                    body.extend([I::I64Const(32), I::I64ShrU, I::I64Eqz]);
                }
                body.extend([I::If(BlockType::Result(ValType::I32)), I::I32Const(0), I::Else]);
                body.extend([I::LocalGet(a), I::LocalGet(b), I::LocalGet(r)]);
                let function = self.function(Key::MulOverflows { signed });
                body.extend([I::Call(function), I::End]);
            }
        }
    }
}

pub(super) fn int_constant(value: i128, ty: Prim) -> I<'static> {
    match val_type(ty) {
        Some(ValType::I64) => I::I64Const(value as i64),
        _ => I::I32Const(value as i32),
    }
}

fn zero(ty: Prim) -> I<'static> {
    int_constant(0, ty)
}

pub(super) fn compare(op: Op, ty: Prim) -> I<'static> {
    let unsigned = !ty.is_signed();
    match (val_type(ty).unwrap(), op) {
        (ValType::I32, Op::Eq) => I::I32Eq,
        (ValType::I32, Op::Ne) => I::I32Ne,
        (ValType::I32, Op::Lt) => {
            if unsigned {
                I::I32LtU
            } else {
                I::I32LtS
            }
        }
        (ValType::I32, Op::Le) => {
            if unsigned {
                I::I32LeU
            } else {
                I::I32LeS
            }
        }
        (ValType::I32, Op::Gt) => {
            if unsigned {
                I::I32GtU
            } else {
                I::I32GtS
            }
        }
        (ValType::I32, _) => {
            if unsigned {
                I::I32GeU
            } else {
                I::I32GeS
            }
        }
        (ValType::I64, Op::Eq) => I::I64Eq,
        (ValType::I64, Op::Ne) => I::I64Ne,
        (ValType::I64, Op::Lt) => {
            if unsigned {
                I::I64LtU
            } else {
                I::I64LtS
            }
        }
        (ValType::I64, Op::Le) => {
            if unsigned {
                I::I64LeU
            } else {
                I::I64LeS
            }
        }
        (ValType::I64, Op::Gt) => {
            if unsigned {
                I::I64GtU
            } else {
                I::I64GtS
            }
        }
        (ValType::I64, _) => {
            if unsigned {
                I::I64GeU
            } else {
                I::I64GeS
            }
        }
        (ValType::F32, Op::Eq) => I::F32Eq,
        (ValType::F32, Op::Ne) => I::F32Ne,
        (ValType::F32, Op::Lt) => I::F32Lt,
        (ValType::F32, Op::Le) => I::F32Le,
        (ValType::F32, Op::Gt) => I::F32Gt,
        (ValType::F32, _) => I::F32Ge,
        (_, Op::Eq) => I::F64Eq,
        (_, Op::Ne) => I::F64Ne,
        (_, Op::Lt) => I::F64Lt,
        (_, Op::Le) => I::F64Le,
        (_, Op::Gt) => I::F64Gt,
        (_, _) => I::F64Ge,
    }
}

impl Body {
    fn save_pair(&mut self, ty: ValType) -> (u32, u32) {
        let (a, b) = (self.temp(ty), self.temp(ty));
        self.extend([I::LocalSet(b), I::LocalSet(a)]);
        (a, b)
    }

    fn free_pair(&mut self, ty: ValType, (a, b): (u32, u32)) {
        self.free.extend([(ty, a), (ty, b)]);
    }

    fn release(&mut self, raw: Raw) {
        self.free.push((raw.ty, raw.result));
        if let Some(pair) = raw.operands {
            self.free_pair(raw.ty, pair);
        }
    }

    /// Extends an `i32` to an `i64` with the same value.
    fn widen(&mut self, ty: Prim) {
        if val_type(ty) == Some(ValType::I32) {
            self.push(if ty.is_signed() { I::I64ExtendI32S } else { I::I64ExtendI32U });
        }
    }

    /// Restores the representation of a small integer after its high bits changed.
    fn normalize(&mut self, ty: Prim) {
        match ty {
            Prim::S8 => self.push(I::I32Extend8S),
            Prim::S16 => self.push(I::I32Extend16S),
            Prim::U8 => self.extend([I::I32Const(0xff), I::I32And]),
            Prim::U16 => self.extend([I::I32Const(0xffff), I::I32And]),
            _ => {}
        }
    }

    /// Computes with the two integers on the stack, without checking the result.
    /// Operands under 64 bits use a type wide enough for any result.
    fn raw(&mut self, op: Op, ty: Prim) -> Raw {
        let instruction = |wide: bool| match (op, wide) {
            (Op::Add, true) => I::I64Add,
            (Op::Sub, true) => I::I64Sub,
            (_, true) => I::I64Mul,
            (Op::Add, false) => I::I32Add,
            (Op::Sub, false) => I::I32Sub,
            (_, false) => I::I32Mul,
        };
        match ty.bits() {
            8 | 16 => {
                let result = self.temp(ValType::I32);
                self.extend([instruction(false), I::LocalSet(result)]);
                Raw { result, operands: None, ty: ValType::I32 }
            }
            32 => {
                let b = self.temp(ValType::I32);
                self.push(I::LocalSet(b));
                self.widen(ty);
                self.push(I::LocalGet(b));
                self.widen(ty);
                self.free.push((ValType::I32, b));
                let result = self.temp(ValType::I64);
                self.extend([instruction(true), I::LocalSet(result)]);
                Raw { result, operands: None, ty: ValType::I64 }
            }
            _ => {
                let (a, b) = self.save_pair(ValType::I64);
                let result = self.temp(ValType::I64);
                self.extend([
                    I::LocalGet(a),
                    I::LocalGet(b),
                    instruction(true),
                    I::LocalSet(result),
                ]);
                Raw { result, operands: Some((a, b)), ty: ValType::I64 }
            }
        }
    }

    /// Negates a signed integer, trapping for the most negative one.
    fn negate(&mut self, ty: Prim, span: Span) {
        let val = val_type(ty).unwrap();
        let wide = val == ValType::I64;
        let value = self.temp(val);
        self.extend([I::LocalTee(value), int_constant(ty.range().0, ty)]);
        self.push(if wide { I::I64Eq } else { I::I32Eq });
        self.trap_if(span, Trap::Overflow);
        self.extend([zero(ty), I::LocalGet(value)]);
        self.push(if wide { I::I64Sub } else { I::I32Sub });
        self.free.push((val, value));
    }

    /// Converts the value on the stack, trapping if it doesn't fit.
    fn convert(&mut self, from: Prim, to: Prim, span: Span) {
        let trap = Trap::Conversion(to);
        if from == to {
            return;
        }
        match (from.is_float(), to.is_float()) {
            (true, true) => self.push(match to {
                Prim::F32 => I::F32DemoteF64,
                _ => I::F64PromoteF32,
            }),
            (false, true) => {
                self.widen(from);
                self.push(match (to, from.is_signed()) {
                    (Prim::F32, true) => I::F32ConvertI64S,
                    (Prim::F32, false) => I::F32ConvertI64U,
                    (_, true) => I::F64ConvertI64S,
                    (_, false) => I::F64ConvertI64U,
                });
            }
            (true, false) => {
                // Check first, since Wasm's own trap has no source position. After
                // rounding toward zero, the bounds are exact in both float types,
                // except that `max` may round up to a power of two.
                let val = val_type(from).unwrap();
                let value = self.temp(val);
                let (min, max) = to.range();
                let constant = |x: f64| match from {
                    Prim::F32 => I::F32Const((x as f32).into()),
                    _ => I::F64Const(x.into()),
                };
                let f32 = from == Prim::F32;
                self.push(if f32 { I::F32Trunc } else { I::F64Trunc });
                self.extend([I::LocalTee(value), constant(min as f64)]);
                self.push(if f32 { I::F32Ge } else { I::F64Ge });
                self.extend([I::LocalGet(value), constant((max + 1) as f64)]);
                self.push(if f32 { I::F32Lt } else { I::F64Lt });
                // NaN fails both comparisons.
                self.extend([I::I32And, I::I32Eqz]);
                self.trap_if(span, trap);
                self.push(I::LocalGet(value));
                self.free.push((val, value));
                self.push(match (f32, to == Prim::U64) {
                    (true, true) => I::I64TruncF32U,
                    (true, false) => I::I64TruncF32S,
                    (false, true) => I::I64TruncF64U,
                    (false, false) => I::I64TruncF64S,
                });
                if val_type(to) == Some(ValType::I32) {
                    self.push(I::I32WrapI64);
                }
            }
            (false, false) => {
                self.widen(from);
                let range = |ty: Prim| if ty == Prim::Char { (0, 0x10ffff) } else { ty.range() };
                let ((from_min, from_max), (min, max)) = (range(from), range(to));
                let value = self.temp(ValType::I64);
                self.push(I::LocalSet(value));
                if from_max > max {
                    self.extend([I::LocalGet(value), I::I64Const(max as i64)]);
                    self.push(if from == Prim::U64 { I::I64GtU } else { I::I64GtS });
                    self.trap_if(span, trap);
                }
                if from_min < min {
                    self.extend([I::LocalGet(value), I::I64Const(min as i64), I::I64LtS]);
                    self.trap_if(span, trap);
                }
                if to == Prim::Char {
                    // Surrogates aren't characters.
                    self.extend([I::LocalGet(value), I::I64Const(11), I::I64ShrU]);
                    self.extend([I::I64Const(0xd800 >> 11), I::I64Eq]);
                    self.trap_if(span, trap);
                }
                self.push(I::LocalGet(value));
                self.free.push((ValType::I64, value));
                if val_type(to) == Some(ValType::I32) {
                    self.push(I::I32WrapI64);
                }
            }
        }
    }
}
