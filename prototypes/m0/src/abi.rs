//! The canonical ABI between session memory and Wasmtime's dynamic values.
//!
//! Flat values are carried as raw 64-bit patterns, which makes the joined types
//! of variant payloads need no special handling.

use wasmtime::component::Val;
use wasmtime::{Result, bail, format_err};
use wit_parser::{Handle, Int, Resolve, SizeAlign, Type, TypeDefKind};

/// Session memory plus its allocator, as needed when storing values.
pub trait Heap {
    fn alloc(&mut self, size: usize, align: usize) -> Result<u32>;
    fn write(&mut self, at: u32, bytes: &[u8]) -> Result<()>;
}

pub struct Abi {
    pub resolve: Resolve,
    pub sizes: SizeAlign,
}

struct Case<'a> {
    name: &'a str,
    ty: Option<Type>,
}

impl Abi {
    pub fn new(resolve: Resolve) -> Self {
        let mut sizes = SizeAlign::default();
        sizes.fill(&resolve);
        Self { resolve, sizes }
    }

    pub fn size(&self, ty: &Type) -> usize {
        self.sizes.size(ty).size_wasm32()
    }

    pub fn align(&self, ty: &Type) -> usize {
        self.sizes.align(ty).align_wasm32()
    }

    pub fn kind(&self, ty: &Type) -> Option<&TypeDefKind> {
        let Type::Id(id) = ty else { return None };
        match &self.resolve.types[*id].kind {
            TypeDefKind::Type(alias) => self.kind(alias),
            kind => Some(kind),
        }
    }

    fn unalias(&self, ty: &Type) -> Type {
        match ty {
            Type::Id(id) => match &self.resolve.types[*id].kind {
                TypeDefKind::Type(alias) => self.unalias(alias),
                _ => *ty,
            },
            _ => *ty,
        }
    }

    fn fields<'a>(&'a self, types: &'a [Type]) -> Vec<(usize, &'a Type)> {
        self.sizes
            .field_offsets(types)
            .into_iter()
            .map(|(offset, ty)| (offset.size_wasm32(), ty))
            .collect()
    }

    /// Cases of any variant-like type, with its discriminant size.
    fn cases<'a>(&self, kind: &'a TypeDefKind) -> Option<(Int, Vec<Case<'a>>)> {
        let case = |name, ty| Case { name, ty };
        Some(match kind {
            TypeDefKind::Variant(v) => (
                v.tag(),
                v.cases
                    .iter()
                    .map(|c| case(c.name.as_str(), c.ty))
                    .collect(),
            ),
            TypeDefKind::Enum(e) => (
                e.tag(),
                e.cases
                    .iter()
                    .map(|c| case(c.name.as_str(), None))
                    .collect(),
            ),
            TypeDefKind::Option(ty) => (Int::U8, vec![case("none", None), case("some", Some(*ty))]),
            TypeDefKind::Result(r) => (Int::U8, vec![case("ok", r.ok), case("err", r.err)]),
            _ => return None,
        })
    }

    fn payload_offset(&self, tag: Int, cases: &[Case<'_>]) -> usize {
        self.sizes
            .payload_offset(tag, cases.iter().map(|c| c.ty.as_ref()))
            .size_wasm32()
    }

    pub fn flat_count(&self, ty: &Type) -> usize {
        match self.unalias(ty) {
            Type::String => 2,
            Type::Id(_) => match self.kind(ty).unwrap() {
                TypeDefKind::List(_) => 2,
                TypeDefKind::Record(r) => r.fields.iter().map(|f| self.flat_count(&f.ty)).sum(),
                TypeDefKind::Tuple(t) => t.types.iter().map(|t| self.flat_count(t)).sum(),
                kind => match self.cases(kind) {
                    Some((_, cases)) => 1 + self.max_payload(&cases),
                    None => 1,
                },
            },
            _ => 1,
        }
    }

    fn max_payload(&self, cases: &[Case<'_>]) -> usize {
        cases
            .iter()
            .filter_map(|c| c.ty.as_ref().map(|t| self.flat_count(t)))
            .max()
            .unwrap_or(0)
    }

    /// Reads a value from memory. Stream and future handles come back as `U32`
    /// for the caller to replace.
    pub fn load(&self, mem: &[u8], ty: &Type, at: usize) -> Result<Val> {
        let raw = |size: usize| read_uint(mem, at, size);
        Ok(match self.unalias(ty) {
            Type::String => Val::String(load_string(
                mem,
                raw(4)? as usize,
                read_uint(mem, at + 4, 4)?,
            )?),
            Type::Id(_) => match self.kind(ty).unwrap() {
                TypeDefKind::List(elem) => {
                    self.load_list(mem, elem, raw(4)? as usize, read_uint(mem, at + 4, 4)?)?
                }
                TypeDefKind::Record(r) => {
                    let types: Vec<_> = r.fields.iter().map(|f| f.ty).collect();
                    let mut out = Vec::new();
                    for (field, (offset, ty)) in r.fields.iter().zip(self.fields(&types)) {
                        out.push((field.name.clone(), self.load(mem, ty, at + offset)?));
                    }
                    Val::Record(out)
                }
                TypeDefKind::Tuple(t) => {
                    let mut out = Vec::new();
                    for (offset, ty) in self.fields(&t.types) {
                        out.push(self.load(mem, ty, at + offset)?);
                    }
                    Val::Tuple(out)
                }
                TypeDefKind::Stream(_) | TypeDefKind::Future(_) => Val::U32(raw(4)? as u32),
                kind => {
                    let Some((tag, cases)) = self.cases(kind) else {
                        bail!("unsupported type `{}`", kind.as_str())
                    };
                    let index = raw(int_size(tag))? as usize;
                    let case = cases
                        .get(index)
                        .ok_or_else(|| format_err!("invalid discriminant {index}"))?;
                    let payload = match &case.ty {
                        Some(ty) => {
                            Some(self.load(mem, ty, at + self.payload_offset(tag, &cases))?)
                        }
                        None => None,
                    };
                    make_case(kind, index, case.name, payload)
                }
            },
            scalar => scalar_from_bits(&scalar, raw(self.size(&scalar))?)?,
        })
    }

    fn load_list(&self, mem: &[u8], elem: &Type, ptr: usize, len: u64) -> Result<Val> {
        let size = self.size(elem);
        (0..len as usize)
            .map(|i| self.load(mem, elem, ptr + i * size))
            .collect::<Result<Vec<_>>>()
            .map(Val::List)
    }

    /// Loads `count` consecutive values, as laid out in a list or stream buffer.
    pub fn load_many(&self, mem: &[u8], elem: &Type, ptr: u32, count: u32) -> Result<Val> {
        self.load_list(mem, elem, ptr as usize, count.into())
    }

    /// Reads a value from flat core values, advancing `flat`.
    pub fn lift(&self, mem: &[u8], ty: &Type, flat: &mut &[u64]) -> Result<Val> {
        fn next(flat: &mut &[u64]) -> u64 {
            let (first, rest) = flat.split_first().expect("too few flat values");
            *flat = rest;
            *first
        }
        Ok(match self.unalias(ty) {
            Type::String => {
                let ptr = next(flat) as u32 as usize;
                Val::String(load_string(mem, ptr, next(flat) as u32 as u64)?)
            }
            Type::Id(_) => match self.kind(ty).unwrap() {
                TypeDefKind::List(elem) => {
                    let ptr = next(flat) as u32 as usize;
                    self.load_list(mem, elem, ptr, next(flat) as u32 as u64)?
                }
                TypeDefKind::Record(r) => {
                    let mut out = Vec::new();
                    for field in &r.fields {
                        out.push((field.name.clone(), self.lift(mem, &field.ty, flat)?));
                    }
                    Val::Record(out)
                }
                TypeDefKind::Tuple(t) => {
                    let mut out = Vec::new();
                    for ty in &t.types {
                        out.push(self.lift(mem, ty, flat)?);
                    }
                    Val::Tuple(out)
                }
                TypeDefKind::Stream(_) | TypeDefKind::Future(_) => Val::U32(next(flat) as u32),
                kind => {
                    let Some((_, cases)) = self.cases(kind) else {
                        bail!("unsupported type `{}`", kind.as_str())
                    };
                    let index = next(flat) as u32 as usize;
                    let (mut payload_flat, rest) = flat.split_at(self.max_payload(&cases));
                    *flat = rest;
                    let case = cases
                        .get(index)
                        .ok_or_else(|| format_err!("invalid discriminant {index}"))?;
                    let payload = match &case.ty {
                        Some(ty) => Some(self.lift(mem, ty, &mut payload_flat)?),
                        None => None,
                    };
                    make_case(kind, index, case.name, payload)
                }
            },
            scalar => scalar_from_bits(&scalar, next(flat))?,
        })
    }

    /// Writes a value to memory, allocating for strings and lists.
    pub fn store(&self, heap: &mut dyn Heap, ty: &Type, val: &Val, at: u32) -> Result<()> {
        match val {
            Val::String(s) => {
                let ptr = heap.alloc(s.len(), 1)?;
                heap.write(ptr, s.as_bytes())?;
                write_pair(heap, at, ptr, s.len() as u32)
            }
            Val::List(items) => {
                let Some(TypeDefKind::List(elem)) = self.kind(ty) else {
                    bail!("expected a list type")
                };
                let ptr = self.store_new_list(heap, elem, items)?;
                write_pair(heap, at, ptr, items.len() as u32)
            }
            Val::Record(fields) => {
                let Some(TypeDefKind::Record(r)) = self.kind(ty) else {
                    bail!("expected a record type")
                };
                let types: Vec<_> = r.fields.iter().map(|f| f.ty).collect();
                for ((_, val), (offset, ty)) in fields.iter().zip(self.fields(&types)) {
                    self.store(heap, ty, val, at + offset as u32)?;
                }
                Ok(())
            }
            Val::Tuple(items) => {
                let Some(TypeDefKind::Tuple(t)) = self.kind(ty) else {
                    bail!("expected a tuple type")
                };
                for (val, (offset, ty)) in items.iter().zip(self.fields(&t.types)) {
                    self.store(heap, ty, val, at + offset as u32)?;
                }
                Ok(())
            }
            Val::Variant(..) | Val::Enum(_) | Val::Option(_) | Val::Result(_) => {
                let (tag, cases) = self
                    .kind(ty)
                    .and_then(|k| self.cases(k))
                    .ok_or_else(|| format_err!("expected a variant type"))?;
                let (index, payload) = case_parts(val, &cases)?;
                heap.write(at, &(index as u32).to_le_bytes()[..int_size(tag)])?;
                match (payload, &cases[index].ty) {
                    (Some(val), Some(ty)) => {
                        let offset = self.payload_offset(tag, &cases) as u32;
                        self.store(heap, ty, val, at + offset)
                    }
                    _ => Ok(()),
                }
            }
            scalar => {
                let bytes = scalar_to_bits(scalar)?.to_le_bytes();
                heap.write(at, &bytes[..self.size(ty)])
            }
        }
    }

    fn store_new_list(&self, heap: &mut dyn Heap, elem: &Type, items: &[Val]) -> Result<u32> {
        let ptr = heap.alloc(self.size(elem) * items.len(), self.align(elem))?;
        self.store_many(heap, elem, items, ptr)?;
        Ok(ptr)
    }

    /// Stores values consecutively, as laid out in a list or stream buffer.
    pub fn store_many(
        &self,
        heap: &mut dyn Heap,
        elem: &Type,
        items: &[Val],
        at: u32,
    ) -> Result<()> {
        let size = self.size(elem) as u32;
        for (i, item) in items.iter().enumerate() {
            self.store(heap, elem, item, at + i as u32 * size)?;
        }
        Ok(())
    }

    /// Lowers a result that fits in one flat value.
    pub fn lower_one(&self, val: &Val) -> Result<u64> {
        match val {
            Val::Record(fields) => self.lower_one(&fields[0].1),
            Val::Tuple(items) => self.lower_one(&items[0]),
            Val::Enum(_) => bail!("enum results are not covered by the prototype"),
            scalar => scalar_to_bits(scalar),
        }
    }

    /// Visits every stream in a value, with the stream's element type.
    pub fn each_stream(
        &self,
        ty: &Type,
        val: &mut Val,
        visit: &mut dyn FnMut(Option<Type>, &mut Val) -> Result<()>,
    ) -> Result<()> {
        let Some(kind) = self.kind(ty) else {
            return Ok(());
        };
        match (kind, val) {
            (TypeDefKind::Stream(elem), val) => visit(*elem, val),
            (TypeDefKind::List(elem), Val::List(items)) => items
                .iter_mut()
                .try_for_each(|v| self.each_stream(elem, v, visit)),
            (TypeDefKind::Record(r), Val::Record(fields)) => r
                .fields
                .iter()
                .zip(fields)
                .try_for_each(|(f, (_, v))| self.each_stream(&f.ty, v, visit)),
            (TypeDefKind::Tuple(t), Val::Tuple(items)) => t
                .types
                .iter()
                .zip(items)
                .try_for_each(|(ty, v)| self.each_stream(ty, v, visit)),
            (TypeDefKind::Option(ty), Val::Option(Some(v))) => self.each_stream(ty, v, visit),
            (TypeDefKind::Result(r), Val::Result(v)) => match (v, &r.ok, &r.err) {
                (Ok(Some(v)), Some(ty), _) | (Err(Some(v)), _, Some(ty)) => {
                    self.each_stream(ty, v, visit)
                }
                _ => Ok(()),
            },
            (TypeDefKind::Variant(t), Val::Variant(name, Some(v))) => {
                match t.cases.iter().find(|c| c.name == *name).and_then(|c| c.ty) {
                    Some(ty) => self.each_stream(&ty, v, visit),
                    None => Ok(()),
                }
            }
            (TypeDefKind::Handle(Handle::Own(_) | Handle::Borrow(_)), _) => {
                bail!("resources are not covered by the prototype")
            }
            _ => Ok(()),
        }
    }
}

fn int_size(int: Int) -> usize {
    match int {
        Int::U8 => 1,
        Int::U16 => 2,
        Int::U32 => 4,
        Int::U64 => 8,
    }
}

fn read_uint(mem: &[u8], at: usize, size: usize) -> Result<u64> {
    let bytes = at
        .checked_add(size)
        .and_then(|end| mem.get(at..end))
        .ok_or_else(|| format_err!("pointer {at:#x} is out of bounds"))?;
    let mut buf = [0; 8];
    buf[..size].copy_from_slice(bytes);
    Ok(u64::from_le_bytes(buf))
}

fn load_string(mem: &[u8], ptr: usize, len: u64) -> Result<String> {
    let bytes = ptr
        .checked_add(len as usize)
        .and_then(|end| mem.get(ptr..end))
        .ok_or_else(|| format_err!("string at {ptr:#x} is out of bounds"))?;
    Ok(std::str::from_utf8(bytes)?.to_owned())
}

fn write_pair(heap: &mut dyn Heap, at: u32, ptr: u32, len: u32) -> Result<()> {
    heap.write(at, &ptr.to_le_bytes())?;
    heap.write(at + 4, &len.to_le_bytes())
}

fn make_case(kind: &TypeDefKind, index: usize, name: &str, payload: Option<Val>) -> Val {
    let payload = payload.map(Box::new);
    match kind {
        TypeDefKind::Option(_) => Val::Option(payload),
        TypeDefKind::Result(_) if index == 0 => Val::Result(Ok(payload)),
        TypeDefKind::Result(_) => Val::Result(Err(payload)),
        TypeDefKind::Enum(_) => Val::Enum(name.to_owned()),
        _ => Val::Variant(name.to_owned(), payload),
    }
}

fn case_parts<'v>(val: &'v Val, cases: &[Case<'_>]) -> Result<(usize, Option<&'v Val>)> {
    let find = |name: &str| {
        cases
            .iter()
            .position(|c| c.name == name)
            .ok_or_else(|| format_err!("unknown case `{name}`"))
    };
    Ok(match val {
        Val::Option(v) => (v.is_some() as usize, v.as_deref()),
        Val::Result(Ok(v)) => (0, v.as_deref()),
        Val::Result(Err(v)) => (1, v.as_deref()),
        Val::Enum(name) => (find(name)?, None),
        Val::Variant(name, v) => (find(name)?, v.as_deref()),
        _ => bail!("not a variant value"),
    })
}

fn scalar_from_bits(ty: &Type, bits: u64) -> Result<Val> {
    Ok(match ty {
        Type::Bool => Val::Bool(bits as u32 != 0),
        Type::U8 => Val::U8(bits as u8),
        Type::S8 => Val::S8(bits as i8),
        Type::U16 => Val::U16(bits as u16),
        Type::S16 => Val::S16(bits as i16),
        Type::U32 => Val::U32(bits as u32),
        Type::S32 => Val::S32(bits as i32),
        Type::U64 => Val::U64(bits),
        Type::S64 => Val::S64(bits as i64),
        Type::F32 => Val::Float32(f32::from_bits(bits as u32)),
        Type::F64 => Val::Float64(f64::from_bits(bits)),
        Type::Char => Val::Char(
            char::from_u32(bits as u32).ok_or_else(|| format_err!("invalid char {bits:#x}"))?,
        ),
        _ => bail!("not a scalar type: {ty:?}"),
    })
}

fn scalar_to_bits(val: &Val) -> Result<u64> {
    Ok(match *val {
        Val::Bool(v) => v.into(),
        Val::U8(v) => v.into(),
        Val::S8(v) => v as i32 as u32 as u64,
        Val::U16(v) => v.into(),
        Val::S16(v) => v as i32 as u32 as u64,
        Val::U32(v) => v.into(),
        Val::S32(v) => v as u32 as u64,
        Val::U64(v) => v,
        Val::S64(v) => v as u64,
        Val::Float32(v) => v.to_bits().into(),
        Val::Float64(v) => v.to_bits(),
        Val::Char(v) => (v as u32).into(),
        _ => bail!("not a scalar value: {val:?}"),
    })
}
