//! Operations on values with parts, and comparisons of them.

use super::*;

impl Emitter<'_> {
    /// Pushes an index of an array with so many items, or traps.
    pub(in crate::emit) fn index(
        &mut self,
        body: &mut Body,
        index: &I<'static>,
        count: u32,
        span: Span,
    ) {
        body.extend([index.clone(), I::LocalGet(count), I::I64ExtendI32U, I::I64GeU]);
        body.trap_if(span, Trap::Index);
        body.extend([index.clone(), I::I32WrapI64]);
    }

    /// The parts of an operand, and whether the operation must drop it.
    pub(in crate::emit) fn operand(&mut self, body: &mut Body, arg: &Expr) -> (Slots, bool) {
        let counted = self.layouts().is_counted(&arg.ty);
        if let ExprKind::Local(local, usage) = &arg.kind
            && (*usage == Use::Borrow || !counted)
        {
            return (body.names[local].clone(), false);
        }
        self.expr(body, arg, false);
        let slots = body.pop(&self.flat(&arg.ty));
        body.owned_temps.extend(slots.iter().cloned());
        let borrowed = match &arg.kind {
            ExprKind::Project(place) => place.borrowed,
            ExprKind::Value(_, usage) => *usage == Use::Borrow,
            // It is part of the module.
            ExprKind::String(_) => !self.session,
            _ => false,
        };
        (slots, counted && !borrowed)
    }

    /// Operations on values with parts, and comparisons of them.
    pub(in crate::emit) fn data_op(&mut self, body: &mut Body, op: Op, args: &[Expr], expr: &Expr) {
        let outer = std::mem::take(&mut body.owned_temps);
        let operands: Vec<_> = args.iter().map(|arg| self.operand(body, arg)).collect();
        let slots: Vec<&Slots> = operands.iter().map(|(slots, _)| slots).collect();
        let span = expr.span;
        let word = |body: &mut Body, slot: &(I<'static>, ValType)| {
            body.push_slots(std::slice::from_ref(slot), &[ValType::I32]);
        };
        // What refers to memory must still be there.
        for (arg, slots) in args.iter().zip(&slots) {
            if matches!(arg.ty, Type::Con(Con::String | Con::Array | Con::Atom | Con::Weak, _)) {
                self.check(body, slots[0].0.clone());
            }
        }
        let item = args.iter().find_map(|arg| is_array(&arg.ty)).cloned();
        let item_size = item.as_ref().map_or(1, |item| self.layouts().size_align(item).0);
        match op {
            Op::Hash => {
                body.push(I::I64Const(0));
                self.hash(body, &At::Slots(slots[0].clone()), &args[0].ty, false);
                body.push(I::I32WrapI64);
            }
            Op::SetNodes => slots[0]
                .iter()
                .for_each(|slot| body.push_slots(std::slice::from_ref(slot), &[ValType::I32])),
            Op::Eq | Op::Ne | Op::SameKey => {
                let [a, b] = [0, 1].map(|i: usize| At::Slots(slots[i].clone()));
                let how = Equality { as_keys: op == Op::SameKey, tail: false };
                self.equal(body, &a, &b, &args[0].ty, how);
                if op == Op::Ne {
                    body.push(I::I32Eqz);
                }
            }
            Op::Lt | Op::Le | Op::Gt | Op::Ge => {
                slots[0].iter().chain(slots[1]).for_each(|slot| word(body, slot));
                self.runtime_call(body, "bytes_compare");
                body.push(I::I32Const(0));
                body.push(crate::emit::scalar::compare(op, Prim::S32));
            }
            Op::Str => {
                body.push(I::I32Const(0));
                for (i, slots) in slots.iter().enumerate() {
                    word(body, &slots[1]);
                    match i {
                        0 => body.push(I::I32Add),
                        _ => self.runtime_call(body, "add_sizes"),
                    }
                }
                let size = body.temp(ValType::I32);
                body.push(I::LocalSet(size));
                let address = self.new_items(body, &expr.ty, size, 1);
                let at = body.temp(ValType::I32);
                body.extend([I::LocalGet(address), I::LocalSet(at)]);
                for (i, slots) in slots.iter().enumerate() {
                    body.push(I::LocalGet(at));
                    word(body, &slots[0]);
                    word(body, &slots[1]);
                    body.push(I::MemoryCopy { src_mem: 0, dst_mem: 0 });
                    if i + 1 < args.len() {
                        body.push(I::LocalGet(at));
                        word(body, &slots[1]);
                        body.extend([I::I32Add, I::LocalSet(at)]);
                    }
                }
                body.extend([I::LocalGet(address), I::LocalGet(size)]);
                [size, address, at].into_iter().for_each(|temp| body.free_word(temp));
            }
            Op::OnDrop => {
                body.push_slots(slots[0], &self.flat(&args[0].ty));
                let drop = self.table_slot(Key::DropGuard(args[0].ty.clone()));
                self.environment(body, std::slice::from_ref(&args[0].ty), drop);
                let environment = body.temp(ValType::I32);
                body.extend([I::LocalSet(environment), I::I32Const(0)]);
                body.push(I::LocalGet(environment));
                body.free_word(environment);
            }
            Op::ArrayFits => {
                let size = self.layouts().size_align(item.as_ref().unwrap()).0;
                body.push(slots[1][0].0.clone());
                if size > 0 {
                    body.extend([I::I64Const(size.into()), I::I64DivS]);
                }
            }
            Op::ArrayRoom => {
                let size = self.layouts().size_align(item.as_ref().unwrap()).0;
                let count = body.temp(ValType::I32);
                body.extend([slots[1][0].0.clone(), I::I32WrapI64, I::LocalSet(count)]);
                let address = self.new_items(body, &expr.ty, count, size);
                body.extend([I::LocalGet(address), I::I32Const(0)]);
                [count, address].into_iter().for_each(|temp| body.free_word(temp));
            }
            Op::ArrayFilled => {
                body.extend([slots[0][0].0.clone(), slots[1][0].0.clone(), I::I32WrapI64]);
            }
            Op::ChannelLend => {
                let item = item.as_ref().unwrap();
                if self.state.has_handle(item) {
                    let count = body.new_local(ValType::I32);
                    word(body, &slots[0][1]);
                    body.push(I::LocalSet(count));
                    let address = self.new_items(body, &expr.ty, count, item_size);
                    body.push(I::LocalGet(address));
                    word(body, &slots[0][0]);
                    body.extend([I::LocalGet(count), I::I32Const(item_size as i32), I::I32Mul]);
                    body.push(I::MemoryCopy { src_mem: 0, dst_mem: 0 });
                    self.each_item(body, (address, count, item_size), |this, body, at| {
                        this.convert(body, (at, 0), item, Convert::Lend);
                    });
                    self.drop(body, slots[0], &args[0].ty);
                    body.extend([I::LocalGet(address), I::I32Const(0)]);
                    body.free_word(address);
                } else {
                    slots[0].iter().for_each(|slot| word(body, slot));
                }
            }
            Op::ChannelGiven | Op::ChannelReturned | Op::ChannelTaken => {
                let item = item.as_ref().unwrap();
                let is_taken = op == Op::ChannelTaken;
                let (how, converts) = match op {
                    Op::ChannelReturned => (Convert::Return, self.state.has_map(item)),
                    _ if is_taken => (Convert::Take, self.state.has_handle(item)),
                    _ => (Convert::Given, self.state.has_handle(item)),
                };
                if converts {
                    let [array, count] = [(); 2].map(|()| body.new_local(ValType::I32));
                    word(body, &slots[0][0]);
                    body.push(I::LocalSet(array));
                    body.extend([slots[1][0].0.clone(), I::I32WrapI64, I::LocalSet(count)]);
                    self.each_item(body, (array, count, item_size), |this, body, address| {
                        this.convert(body, (address, 0), item, how);
                    });
                }
                if is_taken {
                    body.extend([slots[0][0].0.clone(), slots[1][0].0.clone(), I::I32WrapI64]);
                }
            }
            Op::Standard(which) => {
                for slot in slots.iter().flat_map(|slots| slots.iter()) {
                    body.push_slots(std::slice::from_ref(slot), &[slot.1]);
                }
                if self.session {
                    let source = Runtime::named(which.name()).source();
                    let ty = self.type_index(source.params.clone(), source.results.clone());
                    let import = Import {
                        module: crate::emit::STANDARD.into(),
                        name: which.name().into(),
                        suspends: false,
                    };
                    let function = self.imported_function(&import, ty);
                    body.push(I::Call(function));
                } else {
                    self.runtime_call(body, which.name());
                }
            }
            Op::WaitableWatch => {
                body.extend([slots[0][0].0.clone(), slots[1][0].0.clone()]);
                self.runtime_call(body, "fiber_watch");
            }
            op if op.is_channel() => self.channel(body, op, item.as_ref().unwrap(), &slots),
            Op::ByteCount | Op::ArrayCount => {
                word(body, &slots[0][1]);
                body.push(I::I64ExtendI32U);
            }
            Op::StringBytes => slots[0].iter().for_each(|slot| word(body, slot)),
            Op::StringChars | Op::CharsString => {
                let decode = op == Op::StringChars;
                slots[0].iter().for_each(|slot| word(body, slot));
                self.runtime_call(body, if decode { "count_characters" } else { "encoded_size" });
                let count = body.temp(ValType::I32);
                body.push(I::LocalSet(count));
                let address = self.new_items(body, &expr.ty, count, if decode { 4 } else { 1 });
                slots[0].iter().for_each(|slot| word(body, slot));
                body.push(I::LocalGet(address));
                self.runtime_call(body, if decode { "decode" } else { "encode" });
                body.extend([I::LocalGet(address), I::LocalGet(count)]);
                body.free_word(address);
                body.free_word(count);
            }
            Op::BytesString => {
                let valid = body.temp(ValType::I32);
                slots[0].iter().for_each(|slot| word(body, slot));
                self.runtime_call(body, "is_utf8");
                body.extend([I::LocalTee(valid), I::I32Eqz, I::If(BlockType::Empty)]);
                self.drop(body, slots[0], &args[0].ty);
                body.extend([I::End, I::LocalGet(valid)]);
                slots[0].iter().for_each(|slot| word(body, slot));
                body.free_word(valid);
            }
            Op::Substring | Op::ArraySlice => {
                let [start, end] = [1, 2].map(|i: usize| slots[i][0].0.clone());
                body.extend([start.clone(), end.clone(), I::I64GtU, end.clone()]);
                word(body, &slots[0][1]);
                body.extend([I::I64ExtendI32U, I::I64GtU, I::I32Or]);
                body.trap_if(span, Trap::Index);
                if op == Op::Substring {
                    for at in [&start, &end] {
                        slots[0].iter().for_each(|slot| word(body, slot));
                        body.extend([at.clone(), I::I32WrapI64]);
                        self.runtime_call(body, "is_boundary");
                    }
                    body.extend([I::I32And, I::I32Eqz]);
                    body.trap_if(span, Trap::InsideCharacter);
                }
                let count = body.temp(ValType::I32);
                body.extend([end, start.clone(), I::I64Sub, I::I32WrapI64, I::LocalSet(count)]);
                let address = self.new_items(body, &expr.ty, count, item_size);
                body.push(I::LocalGet(address));
                word(body, &slots[0][0]);
                let size = I::I32Const(item_size as i32);
                body.extend([start, I::I32WrapI64, size.clone(), I::I32Mul, I::I32Add]);
                body.extend([I::LocalGet(count), size, I::I32Mul]);
                body.push(I::MemoryCopy { src_mem: 0, dst_mem: 0 });
                self.retain_items(body, item.as_ref(), address, count);
                body.extend([I::LocalGet(address), I::LocalGet(count)]);
                body.free_word(address);
                body.free_word(count);
            }
            Op::ArrayNth | Op::ArrayGet => {
                let item = item.as_ref().unwrap();
                let index = slots[1][0].0.clone();
                body.push(index.clone());
                word(body, &slots[0][1]);
                body.extend([I::I64ExtendI32U, I::I64GeU]);
                let types = self.flat(item);
                if op == Op::ArrayNth {
                    body.trap_if(span, Trap::Index);
                } else {
                    let block = self.block_type(&expr.ty);
                    body.push(I::If(block));
                    body.push(I::I32Const(0));
                    body.extend(types.iter().map(|ty| zero(*ty)));
                    body.extend([I::Else, I::I32Const(1)]);
                }
                let address = body.temp(ValType::I32);
                word(body, &slots[0][0]);
                body.extend([index, I::I32WrapI64, I::I32Const(item_size as i32), I::I32Mul]);
                body.extend([I::I32Add, I::LocalSet(address)]);
                self.load(body, &At::Memory(address, 0), item);
                body.free_word(address);
                if self.layouts().is_counted(item) {
                    let value = body.pop(&types);
                    self.retain(body, &value, item);
                    body.push_slots(&value, &types);
                    body.free_slots(value);
                }
                if op == Op::ArrayGet {
                    body.push(I::End);
                }
            }
            Op::ArrayConj => {
                slots[0].iter().for_each(|slot| word(body, slot));
                body.push_slots(slots[1], &self.flat(&args[1].ty));
                self.call(body, Key::Conj(args[0].ty.clone()));
            }
            Op::ArrayAssoc | Op::ArrayTake => {
                let item = item.as_ref().unwrap();
                let index = slots[1][0].0.clone();
                body.push(index.clone());
                word(body, &slots[0][1]);
                body.extend([I::I64ExtendI32U, I::I64GeU]);
                body.trap_if(span, Trap::Index);
                slots[0].iter().for_each(|slot| word(body, slot));
                self.call(body, Key::Unique(args[0].ty.clone()));
                let (array, address) = (body.temp(ValType::I32), body.temp(ValType::I32));
                body.extend([I::LocalTee(array), index, I::I32WrapI64]);
                body.extend([I::I32Const(item_size as i32), I::I32Mul, I::I32Add]);
                body.push(I::LocalSet(address));
                let is_counted = self.layouts().is_counted(item);
                let old = (is_counted || op == Op::ArrayTake).then(|| {
                    self.load(body, &At::Memory(address, 0), item);
                    body.pop(&self.flat(item))
                });
                self.store(body, (address, 0), slots[2], item);
                if let Some(old) = old.as_ref().filter(|_| op == Op::ArrayAssoc) {
                    self.drop(body, old, item);
                }
                body.push(I::LocalGet(array));
                word(body, &slots[0][1]);
                if let Some(old) = old {
                    if op == Op::ArrayTake {
                        body.push_slots(&old, &self.flat(item));
                    }
                    body.free_slots(old);
                }
                body.free_word(array);
                body.free_word(address);
            }
            Op::ArrayConcat => {
                slots[0].iter().chain(slots[1]).for_each(|slot| word(body, slot));
                self.call(body, Key::Append(args[0].ty.clone()));
            }
            Op::ArrayInsert => {
                let item = item.as_ref().unwrap();
                slots[0].iter().for_each(|slot| word(body, slot));
                body.push_slots(slots[2], &self.flat(item));
                self.call(body, Key::Conj(args[0].ty.clone()));
                let (array, count) = (body.temp(ValType::I32), body.temp(ValType::I32));
                let (index, address) = (body.temp(ValType::I32), body.temp(ValType::I32));
                body.extend([I::LocalSet(count), I::LocalSet(array)]);
                self.index(body, &slots[1][0].0, count, span);
                body.push(I::LocalSet(index));
                // The new item is at the end now. What is there is written again in its
                // place, after the others have moved.
                body.item_address(array, index, item_size);
                body.extend([I::LocalTee(address), I::I32Const(item_size as i32), I::I32Add]);
                body.extend([I::LocalGet(address), I::LocalGet(count), I::LocalGet(index)]);
                body.extend([I::I32Sub, I::I32Const(1), I::I32Sub]);
                body.extend([I::I32Const(item_size as i32), I::I32Mul]);
                body.push(I::MemoryCopy { src_mem: 0, dst_mem: 0 });
                self.store(body, (address, 0), slots[2], item);
                body.extend([I::LocalGet(array), I::LocalGet(count)]);
                [array, count, index, address].into_iter().for_each(|temp| body.free_word(temp));
            }
            Op::ArrayRemove => {
                let item = item.as_ref().unwrap();
                slots[0].iter().for_each(|slot| word(body, slot));
                self.call(body, Key::Unique(args[0].ty.clone()));
                let (array, count) = (body.temp(ValType::I32), body.temp(ValType::I32));
                let address = body.temp(ValType::I32);
                body.push(I::LocalSet(array));
                word(body, &slots[0][1]);
                body.push(I::LocalSet(count));
                self.index(body, &slots[1][0].0, count, span);
                body.push(I::LocalSet(address));
                body.item_address(array, address, item_size);
                body.push(I::LocalSet(address));
                if self.layouts().is_counted(item) {
                    self.load(body, &At::Memory(address, 0), item);
                    let old = body.pop(&self.flat(item));
                    self.drop(body, &old, item);
                    body.free_slots(old);
                }
                let size = I::I32Const(item_size as i32);
                body.extend([I::LocalGet(count), I::I32Const(1), I::I32Sub, I::LocalSet(count)]);
                body.extend([I::LocalGet(address), I::LocalGet(address), size, I::I32Add]);
                // From there to the end.
                body.item_address(array, count, item_size);
                body.extend([I::LocalGet(address), I::I32Sub]);
                body.push(I::MemoryCopy { src_mem: 0, dst_mem: 0 });
                body.extend([I::LocalGet(array), I::LocalGet(count)]);
                [array, count, address].into_iter().for_each(|temp| body.free_word(temp));
            }
            Op::ArrayPop => {
                let item = item.as_ref().unwrap();
                word(body, &slots[0][1]);
                body.push(I::I32Eqz);
                body.trap_if(span, Trap::NoItems);
                slots[0].iter().for_each(|slot| word(body, slot));
                self.call(body, Key::Unique(args[0].ty.clone()));
                let (array, count) = (body.temp(ValType::I32), body.temp(ValType::I32));
                body.push(I::LocalSet(array));
                word(body, &slots[0][1]);
                body.extend([I::I32Const(1), I::I32Sub, I::LocalSet(count)]);
                if self.layouts().is_counted(item) {
                    let address = body.temp(ValType::I32);
                    body.item_address(array, count, item_size);
                    body.push(I::LocalSet(address));
                    self.load(body, &At::Memory(address, 0), item);
                    let old = body.pop(&self.flat(item));
                    self.drop(body, &old, item);
                    body.free_slots(old);
                    body.free_word(address);
                }
                body.extend([I::LocalGet(array), I::LocalGet(count)]);
                body.free_word(array);
                body.free_word(count);
            }
            Op::AtomGet | Op::AtomTake | Op::AtomPut | Op::AtomReset | Op::AtomCompare => {
                self.atom_op(body, op, &slots, args, span);
            }
            Op::Weak => {
                let cases = self.layouts().cases(&args[0].ty).unwrap();
                let offset = self.layouts().weak_offset(&cases.cases[0][0].ty);
                let offset = offset.expect("atoms have room for it if anything uses this");
                let [atom, shared] = [(); 2].map(|()| body.temp(ValType::I32));
                word(body, &slots[0][0]);
                body.extend([I::LocalTee(atom), I::I32Load8U(mem(offset, 0)), I::I32Eqz]);
                body.push(I::If(BlockType::Empty));
                let tag = self.tag(&crate::layout::weak_block());
                body.extend([I::I32Const(4), I::I32Const(tag)]);
                self.runtime_call(body, "alloc");
                body.extend([I::LocalTee(shared), I::LocalGet(atom), store_word(0)]);
                body.extend([I::LocalGet(atom), I::LocalGet(shared), store_word(offset + 4)]);
                body.extend([I::LocalGet(atom), I::I32Const(1), I::I32Store8(mem(offset, 0))]);
                body.extend([I::End, I::LocalGet(atom), load_word(offset + 4)]);
                body.extend([I::LocalTee(shared), I::LocalGet(shared)]);
                self.counted_call(body, "retain");
                body.free_word(atom);
                body.free_word(shared);
            }
            Op::WeakTarget => {
                let atom = body.temp(ValType::I32);
                word(body, &slots[0][0]);
                body.extend([load_word(0), I::LocalTee(atom), I::If(BlockType::Empty)]);
                body.push(I::LocalGet(atom));
                self.counted_call(body, "retain");
                body.extend([I::End, I::LocalGet(atom), I::I32Const(0), I::I32Ne]);
                body.push(I::LocalGet(atom));
                body.free_word(atom);
            }
            Op::BoundKey(id) => body.push(I::I64Const(self.state.bound_key(id) as i64)),
            // `lower` has decided it, except in a session, where anything can follow.
            Op::Binds(_) => body.push(I::I32Const(1)),
            Op::BoundPlace => self.runtime_call(body, "bound_place"),
            Op::BoundHide | Op::BoundShow => body.push_slots(slots[0], &self.flat(&args[0].ty)),
            Op::Bound => {
                let all = body.temp(ValType::I32);
                word(body, &slots[0][0]);
                body.extend([load_word(0), I::LocalTee(all), I::If(BlockType::Empty)]);
                body.push(I::LocalGet(all));
                self.counted_call(body, "retain");
                body.extend([I::End, I::LocalGet(all), I::I32Const(0), I::I32Ne]);
                body.push(I::LocalGet(all));
                body.free_word(all);
            }
            Op::BoundSwap => {
                // The place has a reference of its own.
                let before = body.temp(ValType::I32);
                word(body, &slots[0][0]);
                body.extend([load_word(0), I::LocalSet(before)]);
                word(body, &slots[0][0]);
                word(body, &slots[1][1]);
                body.push(I::I32Const(0));
                word(body, &slots[1][0]);
                body.extend([I::Select, store_word(0)]);
                body.extend([I::LocalGet(before), I::I32Const(0), I::I32Ne, I::LocalGet(before)]);
                body.free_word(before);
            }
            Op::Replace(held) => {
                let held = self.global(held);
                body.push_slots(&held, &self.flat(&expr.ty));
                for ((global, _), (new, _)) in held.iter().zip(slots[0]) {
                    let I::GlobalGet(global) = global else { unreachable!() };
                    body.extend([new.clone(), I::GlobalSet(*global)]);
                }
            }
            _ => unreachable!("{op:?} works on scalars"),
        }
        for (index, ((slots, owned), arg)) in operands.iter().zip(args).enumerate() {
            if *owned && op.borrows(index) {
                self.drop(body, slots, &arg.ty);
            }
        }
        let temps = std::mem::replace(&mut body.owned_temps, outer);
        body.free_slots(temps);
    }

    /// An atom refers to an `Option` that is `none` while its value is taken out.
    pub(in crate::emit) fn atom_op(
        &mut self,
        body: &mut Body,
        op: Op,
        slots: &[&Slots],
        args: &[Expr],
        span: Span,
    ) {
        let Type::Con(Con::Atom, parts) = &args[0].ty else { unreachable!() };
        let (ty, held) = (&parts[0], Type::new(Con::Option, parts.iter().cloned()));
        let address = body.temp(ValType::I32);
        body.push_slots(slots[0], &[ValType::I32]);
        body.push(I::LocalSet(address));
        let full = [I::LocalGet(address), I::I32Load8U(mem(0, 0))];
        if op != Op::AtomReset {
            body.extend(full);
            if op != Op::AtomPut {
                body.push(I::I32Eqz);
            }
            body.trap_if(span, Trap::Atom);
        }
        let flat = self.flat(ty);
        let filled = |value: &Slots| -> Slots {
            [(I::I32Const(1), ValType::I32)].into_iter().chain(value.iter().cloned()).collect()
        };
        self.load(body, &At::Memory(address, 0), &held);
        let old = body.pop(&self.flat(&held));
        match op {
            Op::AtomGet => {
                self.retain(body, &old[1..], ty);
                body.push_slots(&old[1..], &flat);
            }
            Op::AtomTake => {
                body.extend([I::LocalGet(address), I::I32Const(0), I::I32Store8(mem(0, 0))]);
                body.push_slots(&old[1..], &flat);
            }
            Op::AtomPut | Op::AtomReset => {
                self.retain(body, slots[1], ty);
                self.store(body, (address, 0), &filled(slots[1]), &held);
                self.drop(body, &old, &held);
                body.push_slots(slots[1], &flat);
            }
            _ => {
                // Compare the bits, so that the same value is always the same.
                body.push(I::I32Const(1));
                for (a, b) in old[1..].iter().zip(slots[1]) {
                    let (bits, equal) = match a.1 {
                        ValType::I32 | ValType::F32 => (ValType::I32, I::I32Eq),
                        _ => (ValType::I64, I::I64Eq),
                    };
                    body.push_slots(&[a.clone(), b.clone()], &[bits; 2]);
                    body.extend([equal, I::I32And]);
                }
                let same = body.temp(ValType::I32);
                body.extend([I::LocalTee(same), I::If(BlockType::Empty)]);
                self.store(body, (address, 0), &filled(slots[2]), &held);
                self.drop(body, &old[1..], ty);
                body.push(I::Else);
                self.drop(body, slots[2], ty);
                body.extend([I::End, I::LocalGet(same)]);
                body.free_word(same);
            }
        }
        body.free_slots(old);
        body.free_word(address);
    }
}
