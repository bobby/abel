//! Calls between components, as the canonical ABI defines them.
//!
//! Values have the same representation on both sides, so only their transport differs:
//! too many parameters go through memory, and so does any result of several parts.

use super::data::{At, Slots, parameters};
use super::{Body, Emitter, Key};
use crate::DefId;
use crate::suspend::LIFT;
use crate::types::{Con, Signature, Type};
use crate::wit::Import;
use wasm_encoder::{Instruction as I, ValType};

/// More flat parameters than this are passed in memory.
const MAX_PARAMS: usize = 16;

impl Emitter<'_> {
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
        if !has_many && !has_result_area {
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
        let function = self.function(Key::Def(id, 0));
        body.push(I::Call(function));
        if has_result_area {
            let slots = body.pop(&ret);
            let area = self.area(&mut body, &signature.ret);
            self.store(&mut body, (area, 0), &slots, &signature.ret);
            body.push(I::LocalGet(area));
        }
        (index, body)
    }

    /// Drops a result once the caller has read it.
    pub(super) fn post_return(&mut self, ret: &Type) -> (u32, Body) {
        let (index, mut body) = self.new_function(vec![ValType::I32], Vec::new());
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
        import: &Import,
        params: &[(Slots, Type)],
        ret: &Type,
    ) {
        let Some(held) = self.replacement(body) else {
            return self.call_import(body, import, params, ret);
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
        self.call_import(body, import, params, ret);
        body.push(I::End);
    }

    /// Calls an import. The function around this owns its parameters, which the import only
    /// borrows.
    fn call_import(
        &mut self,
        body: &mut Body,
        import: &Import,
        params: &[(Slots, Type)],
        ret: &Type,
    ) {
        let signature =
            Signature::new(params.iter().map(|p| p.1.clone()).collect(), ret.clone(), false);
        let flat_ret = self.flat(ret);
        let mut core_params = self.flat_params(&signature);
        let slots: Slots = params.iter().flat_map(|(slots, _)| slots.clone()).collect();
        let mut args = None;
        if core_params.len() > MAX_PARAMS {
            core_params = vec![ValType::I32];
            let ty = tuple(&signature);
            let area = self.area(body, &ty);
            self.store(body, (area, 0), &slots, &ty);
            args = Some(area);
        }
        let results = (flat_ret.len() > 1).then(|| self.area(body, ret));
        match args {
            Some(area) => body.push(I::LocalGet(area)),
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
        for (slots, ty) in params {
            self.drop(body, slots, ty);
        }
        if let Some(area) = args {
            self.free_area(body, area);
        }
        if let Some(area) = results {
            self.load(body, &At::Memory(area, 0), ret);
            self.free_area(body, area);
        }
    }
}

/// The parameters as one value.
pub(super) fn tuple(signature: &Signature) -> Type {
    Type::new(Con::Tuple, signature.params.iter().cloned())
}
