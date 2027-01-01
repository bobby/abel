//! Calls between components, as the canonical ABI defines them.
//!
//! Values have the same representation on both sides, so only their transport differs:
//! too many parameters go through memory, and so does any result of several parts.

use super::data::{At, Slots, parameters};
use super::{Body, Emitter, Key};
use crate::DefId;
use crate::ir::Callee;
use crate::layout::abi::MAX_PARAMS;
use crate::lower::suspend::LIFT;
use crate::op::Op;
use crate::types::{Con, Signature, Type};
use crate::wit::Import;
use wasm_encoder::{BlockType, Instruction as I, ValType};

/// The streams, futures and resources in a value are numbers for other components, but blocks
/// here. Maps are lists for them. A map takes as many bytes as a list, so everything stays where
/// it is.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Convert {
    /// To another component.
    Give,
    /// From one.
    Take,
    /// From one that has lent it for a call.
    Borrow,
    /// Leaves nothing where the numbers are that others have now, so that the rest of the value
    /// can be dropped.
    Forget,
    /// Puts the number of a resource where it was, which others can only borrow. What has maps is
    /// copied.
    Lend,
    /// Drops those copies.
    Return,
    /// Makes a resource whose number others have now one that need not be dropped.
    Given,
}

/// The module of the functions of the canonical ABI for an export, and its name there.
pub(super) fn export_module(name: &str) -> (String, &str) {
    let name = name.strip_prefix(LIFT).unwrap_or(name);
    match name.split_once('#') {
        Some((interface, name)) => (format!("[export]{interface}"), name),
        None => ("[export]$root".to_owned(), name),
    }
}

impl Emitter<'_> {
    /// Finds the functions that the names of those for streams and futures can refer to.
    pub(super) fn find_channels(&mut self, exports: &[(String, DefId)], imports: &[Import]) {
        for (key, all) in &self.state.channels {
            if let Some((import, index)) = all.iter().find(|(import, _)| imports.contains(import)) {
                let found = (import.module.clone(), import.name.clone(), *index);
                self.channels.insert(key.clone(), found);
            }
        }
        for (name, id) in exports {
            let (module, name) = export_module(name);
            let all = self.state.channels_of(self.state.signature(*id));
            for (index, key) in all.into_iter().enumerate() {
                self.channels.insert(key, (module.clone(), name.to_owned(), index as u32));
            }
        }
    }

    /// Converts the streams, futures, resources and maps in a value in memory.
    pub(super) fn convert(
        &mut self,
        body: &mut Body,
        (base, offset): (u32, u32),
        ty: &Type,
        how: Convert,
    ) {
        if self.state.has_handle(ty) {
            body.extend([I::LocalGet(base), I::I32Const(offset as i32), I::I32Add]);
            let function = self.function(Key::Convert(ty.clone(), how));
            body.push(I::Call(function));
        }
    }

    pub(super) fn converter(&mut self, ty: &Type, how: Convert) -> (u32, Body) {
        let (index, mut body) = self.new_function(vec![ValType::I32], Vec::new());
        if self.state.resource(ty).is_some() {
            self.convert_resource(&mut body, ty, how);
            return (index, body);
        }
        if let Some((interface, name)) = self.state.exported_resource(ty).cloned() {
            self.convert_exported(&mut body, (&interface, &name), ty, how);
            return (index, body);
        }
        if let Some(resource) = self.state.shared_resource(ty) {
            self.convert_shared(&mut body, (ty, resource), how);
            return (index, body);
        }
        if self.state.is_map(ty) {
            self.convert_map(&mut body, ty, how);
            return (index, body);
        }
        if let Type::Con(Con::Array, items) = ty {
            self.convert_items(&mut body, (ty, &items[0]), how);
            return (index, body);
        }
        let Some((is_future, item)) = self.state.channel(ty) else {
            self.each_field(&mut body, ty, |this, body, offset, ty| {
                this.convert(body, (0, offset), ty, how);
            });
            return (index, body);
        };
        let [give, take] = crate::library::converters(is_future);
        body.push(I::LocalGet(0));
        match how {
            Convert::Forget => body.push(I::I32Const(super::data::EMPTY)),
            Convert::Lend | Convert::Return | Convert::Given | Convert::Borrow => {
                unreachable!("a stream isn't lent")
            }
            Convert::Give | Convert::Take => {
                let name = if how == Convert::Give { give } else { take };
                let generic = self.state.core_def(name).expect("the library has it");
                let id = self.state.instances[&(generic, [item.clone()].into())];
                body.extend([I::LocalGet(0), super::suspend::load(0)]);
                self.call_function(&mut body, Callee::Def(id), false);
            }
        }
        body.push(super::suspend::store(0));
        (index, body)
    }

    /// A resource is a block with its number after a word that is zero once others have it.
    fn convert_resource(&mut self, body: &mut Body, ty: &Type, how: Convert) {
        if how == Convert::Return {
            return;
        }
        let block = body.new_local(ValType::I32);
        body.push(I::LocalGet(0));
        match how {
            Convert::Return => unreachable!("nothing was copied"),
            Convert::Forget => body.push(I::I32Const(super::data::EMPTY)),
            Convert::Take | Convert::Borrow => {
                let tag = self.tag(ty);
                body.extend([I::I32Const(8), I::I32Const(tag)]);
                self.runtime_call(body, "alloc");
                body.extend([I::LocalTee(block), I::I32Const(1), super::suspend::store(0)]);
                body.extend([I::LocalGet(block), I::LocalGet(0), super::suspend::load(0)]);
                body.extend([super::suspend::store(4), I::LocalGet(block)]);
            }
            Convert::Give | Convert::Lend | Convert::Given => {
                body.extend([super::suspend::load(0), I::LocalSet(block)]);
                if how != Convert::Given {
                    // This can only be so if it was shared.
                    let shared = self.state.core_def("Shared").expect("the library has it");
                    let span = self.state.def(shared).span;
                    body.extend([I::LocalGet(block), super::suspend::load(0), I::I32Eqz]);
                    body.trap_if(span, super::Trap::Unable(crate::Unable::Given));
                }
                if how != Convert::Given {
                    body.extend([I::LocalGet(0), I::LocalGet(block), super::suspend::load(4)]);
                    body.push(super::suspend::store(0));
                }
                if how != Convert::Lend {
                    body.extend([I::LocalGet(block), I::I32Const(0), super::suspend::store(0)]);
                    body.extend([I::LocalGet(block), I::I32Const(0), super::suspend::store(4)]);
                }
                if how == Convert::Give {
                    self.drop(body, &[(I::LocalGet(block), ValType::I32)], ty);
                }
                return;
            }
        }
        body.push(super::suspend::store(0));
    }

    /// A resource of the program is a pointer to what shares it. The canonical ABI keeps that for
    /// each number, with a reference of its own. Whoever borrows one gets the pointer.
    fn convert_exported(
        &mut self,
        body: &mut Body,
        (interface, name): (&str, &str),
        ty: &Type,
        how: Convert,
    ) {
        let builtin = |this: &mut Self, body: &mut Body, what: &str, has_result: bool| {
            let results = if has_result { vec![ValType::I32] } else { Vec::new() };
            let index = this.type_index(vec![ValType::I32], results);
            let (module, name) = (format!("[export]{interface}"), format!("[{what}]{name}"));
            let function = this.imported_function(&Import { module, name, suspends: false }, index);
            body.push(I::Call(function));
        };
        let load = super::suspend::load(0);
        match how {
            Convert::Forget => {
                body.extend([I::LocalGet(0), I::I32Const(super::data::EMPTY)]);
                body.push(super::suspend::store(0));
            }
            Convert::Give => {
                body.extend([I::LocalGet(0), I::LocalGet(0), load]);
                builtin(self, body, "resource-new", true);
                body.push(super::suspend::store(0));
            }
            Convert::Borrow => {
                let pointer = body.new_local(ValType::I32);
                body.extend([I::LocalGet(0), load, I::LocalSet(pointer)]);
                self.retain(body, &[(I::LocalGet(pointer), ValType::I32)], ty);
            }
            Convert::Take => {
                let [number, pointer] = [(); 2].map(|()| body.new_local(ValType::I32));
                body.extend([I::LocalGet(0), load, I::LocalTee(number)]);
                builtin(self, body, "resource-rep", true);
                body.push(I::LocalSet(pointer));
                self.retain(body, &[(I::LocalGet(pointer), ValType::I32)], ty);
                body.extend([I::LocalGet(0), I::LocalGet(pointer), super::suspend::store(0)]);
                body.push(I::LocalGet(number));
                builtin(self, body, "resource-drop", false);
            }
            Convert::Lend | Convert::Return | Convert::Given => {
                unreachable!("no other component has a function for it")
            }
        }
    }

    /// What drops the values that other components have as resources.
    pub(super) fn destructors(&mut self) -> Vec<(String, u32)> {
        let all: Vec<_> =
            self.state.exported_types().map(|(id, names)| (id, names.clone())).collect();
        let destructor = |(id, (interface, name)): (_, (String, String))| {
            let ty = self.state.type_of_def(self.state.type_def(id).def);
            let shared = Type::new(self.state.core_con("Shared"), [ty]);
            (format!("{interface}#[dtor]{name}"), self.function(Key::DropAll(vec![shared])))
        };
        all.into_iter().map(destructor).collect()
    }

    /// What shares a resource refers to an atom. Once that resource is given away, nothing that
    /// shares it can use it.
    fn convert_shared(&mut self, body: &mut Body, (ty, resource): (&Type, &Type), how: Convert) {
        let atom = body.new_local(ValType::I32);
        // An atom has an option, whose case comes first.
        let held_at = 4;
        let load = super::suspend::load;
        match how {
            Convert::Return => {}
            Convert::Forget => {
                body.extend([I::LocalGet(0), I::I32Const(super::data::EMPTY)]);
                body.push(super::suspend::store(0));
            }
            Convert::Take | Convert::Borrow => {
                self.convert(body, (0, 0), resource, how);
                let atom = Type::new(Con::Atom, [resource.clone()]);
                let held = self.layouts().cases(&atom).unwrap().cases[0][0].ty.clone();
                body.extend([I::LocalGet(0), I::I32Const(1), I::LocalGet(0), load(0)]);
                self.push_box(body, &held);
                body.push(super::suspend::store(0));
            }
            Convert::Give | Convert::Lend | Convert::Given => {
                body.extend([I::LocalGet(0), load(0), I::LocalSet(atom)]);
                if how == Convert::Given {
                    // Only the resource changes.
                    return self.convert(body, (atom, held_at), resource, how);
                }
                body.extend([I::LocalGet(0), I::LocalGet(atom), load(held_at)]);
                body.push(super::suspend::store(0));
                self.convert(body, (0, 0), resource, Convert::Lend);
                if how == Convert::Give {
                    self.convert(body, (atom, held_at), resource, Convert::Given);
                    self.drop(body, &[(I::LocalGet(atom), ValType::I32)], ty);
                }
            }
        }
    }

    /// A map is a list of tuples for other components. That list is made for them, so it is theirs
    /// even if they only borrow the map.
    fn convert_map(&mut self, body: &mut Body, ty: &Type, how: Convert) {
        let Type::Con(_, parts) = ty else { unreachable!("it is a map") };
        let entries = Type::new(Con::Array, [Type::new(Con::Tuple, parts.iter().cloned())]);
        let [give, take] = crate::library::MAP_CONVERTERS.map(|name| {
            let generic = self.state.core_def(name).expect("the library has it");
            self.state.instances.get(&(generic, parts.to_vec().into())).copied()
        });
        let missing = "it was made with what converts the map";
        match how {
            Convert::Take | Convert::Borrow => {
                self.convert(body, (0, 0), &entries, Convert::Take);
                self.load(body, &At::Memory(0, 0), &entries);
                self.call_function(body, Callee::Def(take.expect(missing)), false);
                self.store_popped(body, (0, 0), ty);
            }
            Convert::Give | Convert::Lend => {
                if how == Convert::Lend {
                    self.retain_at(body, ty);
                }
                self.load(body, &At::Memory(0, 0), ty);
                self.call_function(body, Callee::Def(give.expect(missing)), false);
                self.store_popped(body, (0, 0), &entries);
                self.convert(body, (0, 0), &entries, Convert::Give);
            }
            Convert::Forget | Convert::Return => {
                self.convert(body, (0, 0), &entries, Convert::Forget);
                self.drop_at(body, (0, 0), &entries);
                // An empty map, whose root nothing looks at.
                body.extend([I::LocalGet(0), I::I32Const(0), super::suspend::store(0)]);
                body.extend([I::LocalGet(0), I::I32Const(super::data::EMPTY)]);
                body.push(super::suspend::store(4));
            }
            // The map itself stayed here.
            Convert::Given => {}
        }
    }

    /// Adds a reference to what the value at the address in the first local refers to.
    fn retain_at(&mut self, body: &mut Body, ty: &Type) {
        self.load(body, &At::Memory(0, 0), ty);
        let slots = body.pop(&self.flat(ty));
        self.retain(body, &slots, ty);
        body.free_slots(slots);
    }

    /// Converts the items of an array, which nothing else may refer to then.
    fn convert_items(&mut self, body: &mut Body, (ty, item): (&Type, &Type), how: Convert) {
        // Those without maps have resources. Lists of these can't be in streams.
        if self.state.has_map(ty) {
            match how {
                Convert::Lend => {
                    self.retain_at(body, ty);
                    return self.convert(body, (0, 0), ty, Convert::Give);
                }
                Convert::Return => {
                    self.convert(body, (0, 0), ty, Convert::Forget);
                    return self.drop_at(body, (0, 0), ty);
                }
                Convert::Given => return,
                _ => {}
            }
        }
        let [array, count] = [(); 2].map(|()| body.new_local(ValType::I32));
        let load = super::suspend::load;
        body.extend([I::LocalGet(0), load(4), I::LocalSet(count)]);
        if how == Convert::Give {
            body.extend([I::LocalGet(0), I::LocalGet(0), load(0), I::LocalGet(count)]);
            let unique = self.function(Key::Unique(ty.clone()));
            body.extend([I::Call(unique), super::suspend::store(0)]);
        }
        body.extend([I::LocalGet(0), load(0), I::LocalSet(array)]);
        let size = self.layouts().size_align(item).0;
        self.each_item(body, (array, count, size), |this, body, address| {
            this.convert(body, (address, 0), item, how);
        });
    }

    /// Frees the block of a resource, and drops that unless others have it.
    pub(super) fn drop_resource(&mut self, body: &mut Body, ty: &Type) {
        let [number, is_there] = [(); 2].map(|()| body.new_local(ValType::I32));
        body.extend([I::LocalGet(0), super::suspend::load(4), I::LocalSet(number)]);
        body.extend([I::LocalGet(0), super::suspend::load(0), I::LocalSet(is_there)]);
        body.push(I::LocalGet(0));
        self.counted_call(body, "free");
        let (module, name) = self.state.resource(ty).expect("it is one");
        let (module, name) = match self.session {
            true => (super::CHANNEL, super::DROP_RESOURCE.to_owned()),
            false => (module, format!("[resource-drop]{name}")),
        };
        let import = Import { module: module.to_owned(), name, suspends: false };
        let index = self.type_index(vec![ValType::I32], Vec::new());
        let function = self.imported_function(&import, index);
        body.extend([I::LocalGet(is_there), I::If(BlockType::Empty)]);
        body.extend([I::LocalGet(number), I::Call(function), I::End]);
    }

    /// Converts arguments in memory. The import only borrows some of them, whose owner still
    /// has them after `Convert::Forget`.
    pub(super) fn convert_args(
        &mut self,
        body: &mut Body,
        (base, offset): (u32, u32),
        args: &Type,
        borrows: &[bool],
        how: Convert,
    ) {
        let cases = self.layouts().cases(args).expect("it is a tuple");
        let offsets = self.layouts().offsets(&cases, 0);
        for ((slot, at), borrows) in cases.cases[0].iter().zip(offsets).zip(borrows) {
            let how = match (borrows, how) {
                (true, Convert::Give) => Convert::Lend,
                (true, _) => Convert::Forget,
                (false, how) => how,
            };
            self.convert(body, (base, offset + at), &slot.ty, how);
        }
    }

    /// Takes over the streams and futures in a value on the stack.
    pub(super) fn take_popped(&mut self, body: &mut Body, ty: &Type) {
        if !self.state.has_handle(ty) {
            return;
        }
        let slots = body.pop(&self.flat(ty));
        let area = self.area(body, ty);
        self.store(body, (area, 0), &slots, ty);
        self.convert(body, (area, 0), ty, Convert::Take);
        self.load(body, &At::Memory(area, 0), ty);
        self.free_area(body, area);
    }

    /// The same for the parameters of an export, some of which are only lent.
    pub(super) fn take_params(&mut self, body: &mut Body, id: DefId) {
        let all = tuple(self.state.signature(id));
        if !self.state.has_handle(&all) {
            return;
        }
        let slots = body.pop(&self.flat(&all));
        let area = self.area(body, &all);
        self.store(body, (area, 0), &slots, &all);
        let borrows = self.state.def(id).borrows.clone();
        let cases = self.layouts().cases(&all).expect("it is a tuple");
        let offsets = self.layouts().offsets(&cases, 0);
        for (index, (slot, at)) in cases.cases[0].iter().zip(offsets).enumerate() {
            let is_lent = borrows.get(index).is_some_and(|is_lent| *is_lent);
            let how = if is_lent { Convert::Borrow } else { Convert::Take };
            self.convert(body, (area, at), &slot.ty, how);
        }
        self.load(body, &At::Memory(area, 0), &all);
        self.free_area(body, area);
    }

    pub(super) fn flat_params(&self, signature: &Signature) -> Vec<ValType> {
        signature.params.iter().flat_map(|ty| self.flat(ty)).collect()
    }

    /// Adds the functions that export a definition.
    pub(super) fn export(&mut self, name: &str, id: DefId) -> Vec<(String, u32)> {
        if name.starts_with(LIFT) {
            return self.async_export(name, id);
        }
        let signature = self.state.signature(id);
        let has_many = self.flat_params(signature).len() > MAX_PARAMS;
        let has_result_area = self.flat(&signature.ret).len() > 1;
        self.uses_realloc |=
            has_many || signature.params.iter().any(|ty| self.layouts().is_counted(ty));
        let mut types = signature.params.iter().chain([&signature.ret]);
        let has_handle = types.any(|ty| self.state.has_handle(ty));
        if !has_many && !has_result_area && !has_handle {
            return vec![(name.to_owned(), self.function(Key::Def(id, 0)))];
        }
        let mut exports = vec![(name.to_owned(), self.function(Key::Export(id)))];
        if has_result_area {
            let post = self.function(Key::PostReturn(signature.ret.clone()));
            exports.push((format!("cabi_post_{name}"), post));
        }
        exports
    }

    /// Allocates room for a value, returning a local with its address.
    pub(super) fn area(&mut self, body: &mut Body, ty: &Type) -> u32 {
        let tag = self.tag(ty);
        let size = self.layouts().size_align(ty).0;
        body.extend([I::I32Const(size as i32), I::I32Const(tag)]);
        self.runtime_call(body, "alloc");
        let area = body.temp(ValType::I32);
        body.push(I::LocalSet(area));
        area
    }

    pub(super) fn free_area(&mut self, body: &mut Body, area: u32) {
        body.push(I::LocalGet(area));
        self.counted_call(body, "drop");
    }

    /// Takes the parameters over from the caller, which allocated them for this.
    pub(super) fn export_wrapper(&mut self, id: DefId) -> (u32, Body) {
        let signature = self.state.signature(id);
        let (mut params, ret) = (self.flat_params(signature), self.flat(&signature.ret));
        let has_many = params.len() > MAX_PARAMS;
        if has_many {
            params = vec![ValType::I32];
        }
        let has_result_area = ret.len() > 1;
        let results = if has_result_area { vec![ValType::I32] } else { ret.clone() };
        let (index, mut body) = self.new_function(params.clone(), results);
        if has_many {
            self.load(&mut body, &At::Memory(0, 0), &tuple(signature));
            self.free_area(&mut body, 0);
        } else {
            body.push_slots(&parameters(&params, 0), &params);
        }
        self.take_params(&mut body, id);
        let function = self.function(Key::Def(id, 0));
        body.push(I::Call(function));
        let gives = self.state.has_handle(&signature.ret);
        if has_result_area || gives {
            let slots = body.pop(&ret);
            let area = self.area(&mut body, &signature.ret);
            self.store(&mut body, (area, 0), &slots, &signature.ret);
            self.convert(&mut body, (area, 0), &signature.ret, Convert::Give);
            if has_result_area {
                body.push(I::LocalGet(area));
            } else {
                // All that it has is the number of the stream or future.
                self.load(&mut body, &At::Memory(area, 0), &signature.ret);
                self.free_area(&mut body, area);
            }
        }
        (index, body)
    }

    /// Drops a result once the caller has read it.
    pub(super) fn post_return(&mut self, ret: &Type) -> (u32, Body) {
        let (index, mut body) = self.new_function(vec![ValType::I32], Vec::new());
        self.convert(&mut body, (0, 0), ret, Convert::Forget);
        if self.layouts().is_counted(ret) {
            self.load(&mut body, &At::Memory(0, 0), ret);
            let slots = body.pop(&self.flat(ret));
            self.drop(&mut body, &slots, ret);
        }
        self.free_area(&mut body, 0);
        (index, body)
    }

    /// The value that holds what is called instead of the import that a body stands for, if
    /// the program can replace it.
    pub(super) fn replacement(&self, body: &Body) -> Option<DefId> {
        let held = body.owner.and_then(|id| self.state.replacements.get(&id)).copied();
        held.filter(|held| self.replacements.contains(held))
    }

    /// The body of a function that stands for an import, which `with-redefs` may have
    /// replaced.
    pub(super) fn import_body(
        &mut self,
        body: &mut Body,
        (import, borrows): (&Import, &[bool]),
        params: &[(Slots, Type)],
        ret: &Type,
    ) {
        let Some(held) = self.replacement(body) else {
            return self.call_import(body, (import, borrows), params, ret);
        };
        let ty = self.type_of(held);
        let [is_some, index, environment] = &self.global(held)[..] else {
            unreachable!("a function has two parts")
        };
        let result = self.block_type(ret);
        body.extend([is_some.0.clone(), I::If(result)]);
        let slots = [is_some, index, environment].map(Clone::clone);
        self.retain(body, &slots, ty);
        let mut core_params = Vec::new();
        for (slots, ty) in params {
            let flat = self.flat(ty);
            body.push_slots(slots, &flat);
            core_params.extend(flat);
        }
        core_params.push(ValType::I32);
        body.extend([environment.0.clone(), index.0.clone()]);
        let type_index = self.type_index(core_params, self.flat(ret));
        self.uses_table = true;
        body.extend([I::CallIndirect { type_index, table_index: 0 }, I::Else]);
        self.call_import(body, (import, borrows), params, ret);
        body.push(I::End);
    }

    /// Calls an import. The function around this owns its parameters, which the import only
    /// borrows.
    fn call_import(
        &mut self,
        body: &mut Body,
        (import, borrows): (&Import, &[bool]),
        params: &[(Slots, Type)],
        ret: &Type,
    ) {
        let signature =
            Signature::new(params.iter().map(|p| p.1.clone()).collect(), ret.clone(), false);
        let flat_ret = self.flat(ret);
        let mut core_params = self.flat_params(&signature);
        let slots: Slots = params.iter().flat_map(|(slots, _)| slots.clone()).collect();
        let mut args = None;
        let has_many = core_params.len() > MAX_PARAMS;
        let all = tuple(&signature);
        let gives = self.state.has_handle(&all);
        if has_many || gives {
            let area = self.area(body, &all);
            self.store(body, (area, 0), &slots, &all);
            self.convert_args(body, (area, 0), &all, borrows, Convert::Give);
            args = Some(area);
        }
        if has_many {
            core_params = vec![ValType::I32];
        }
        let results = (flat_ret.len() > 1).then(|| self.area(body, ret));
        match args {
            Some(area) if has_many => body.push(I::LocalGet(area)),
            Some(area) => self.load(body, &At::Memory(area, 0), &all),
            None => body.push_slots(&slots, &core_params),
        }
        if let Some(area) = results {
            core_params.push(ValType::I32);
            body.push(I::LocalGet(area));
        }
        let core_results = if results.is_some() { Vec::new() } else { flat_ret };
        let ty = self.type_index(core_params, core_results);
        let function = self.imported_function(import, ty);
        self.uses_realloc |= self.layouts().is_counted(ret);
        body.push(I::Call(function));
        if results.is_none() {
            self.take_popped(body, ret);
        }
        if let Some(area) = args.filter(|_| gives) {
            self.convert_args(body, (area, 0), &all, borrows, Convert::Forget);
            self.drop_at(body, (area, 0), &all);
            for ((slots, ty), _) in params.iter().zip(borrows).filter(|(_, borrows)| **borrows) {
                self.drop(body, slots, ty);
            }
        } else {
            for (slots, ty) in params {
                self.drop(body, slots, ty);
            }
        }
        if let Some(area) = args {
            self.free_area(body, area);
        }
        if let Some(area) = results {
            self.convert(body, (area, 0), ret, Convert::Take);
            self.load(body, &At::Memory(area, 0), ret);
            self.free_area(body, area);
        }
    }
}

impl Emitter<'_> {
    /// Operations on the streams and futures of a component, which are functions of the
    /// canonical ABI for each type of item.
    pub(super) fn channel(&mut self, body: &mut Body, op: Op, item: &Type, slots: &[&Slots]) {
        let word = ValType::I32;
        let what = match op {
            Op::ChannelNew => "new",
            Op::ChannelRead => "read",
            Op::ChannelWrite => "write",
            Op::ChannelCancelRead => "cancel-read",
            Op::ChannelCancelWrite => "cancel-write",
            Op::ChannelDropReader => "drop-readable",
            Op::ChannelDropWriter => "drop-writable",
            _ => unreachable!("{op:?} isn't for streams"),
        };
        let results = match op {
            Op::ChannelNew => vec![ValType::I64],
            Op::ChannelDropReader | Op::ChannelDropWriter => Vec::new(),
            _ => vec![word],
        };
        let result = match results.first() {
            Some(ty) => BlockType::Result(*ty),
            None => BlockType::Empty,
        };
        let transfers = matches!(op, Op::ChannelRead | Op::ChannelWrite);
        if self.session && op != Op::ChannelNew {
            let mut params = vec![word];
            body.push(slots[2][0].0.clone());
            if transfers {
                params.extend([word, word]);
                body.push(slots[0][0].0.clone());
                // How many items there are, or can be.
                body.extend([slots[3][0].0.clone(), I::I32WrapI64]);
            }
            let ty = self.type_index(params, results);
            let import =
                Import { module: super::CHANNEL.into(), name: what.into(), suspends: false };
            let function = self.imported_function(&import, ty);
            return body.push(I::Call(function));
        }
        self.uses_realloc |= op == Op::ChannelRead && self.layouts().is_counted(item);
        body.extend([slots[1][0].0.clone(), I::If(result)]);
        for is_future in [true, false] {
            let kind = if is_future { "future" } else { "stream" };
            if self.session {
                let name = format!("{what} {}", crate::library::channel_name(is_future, item));
                let ty = self.type_index(Vec::new(), results.clone());
                let import = Import { module: super::CHANNEL.into(), name, suspends: false };
                let function = self.imported_function(&import, ty);
                body.push(I::Call(function));
                body.push(if is_future { I::Else } else { I::End });
                continue;
            }
            match self.channels.get(&(is_future, item.clone())).cloned() {
                // No other component has such a stream.
                None => body.push(I::Unreachable),
                Some((module, function, index)) => {
                    let lower = if transfers { "[async-lower]" } else { "" };
                    let index = match *item == Type::UNIT {
                        true => "unit".to_owned(),
                        false => index.to_string(),
                    };
                    let name = format!("{lower}[{kind}-{what}-{index}]{function}");
                    let mut params = Vec::new();
                    if op != Op::ChannelNew {
                        params.push(word);
                        body.push(slots[2][0].0.clone());
                    }
                    if transfers {
                        params.push(word);
                        body.push(slots[0][0].0.clone());
                        if !is_future {
                            params.push(word);
                            body.extend([slots[3][0].0.clone(), I::I32WrapI64]);
                        }
                    }
                    let ty = self.type_index(params, results.clone());
                    let import = Import { module, name, suspends: false };
                    let function = self.imported_function(&import, ty);
                    body.push(I::Call(function));
                }
            }
            body.push(if is_future { I::Else } else { I::End });
        }
    }
}

/// The parameters as one value.
pub(super) fn tuple(signature: &Signature) -> Type {
    Type::new(Con::Tuple, signature.params.iter().cloned())
}
