//! Translates between Wasmtime's component values and session memory.
//!
//! Wasmtime applies the canonical ABI only between components. A session's modules
//! aren't components, so this does the same for them. It works from the types of the
//! component being called, not from the compiler's, so that tests which run both ways compare
//! the two. They share only the arithmetic of `abi`, which the same tests compare with
//! Wasmtime's own when they run as components.

use crate::caller;
use crate::flow::Flow;
use abel_compiler::layout::{Flat, abi};
use std::sync::Arc;
use wasmtime::component::Val;
use wasmtime::component::types::{ComponentFunc, Type};
use wasmtime::{Result, ValType, bail};

pub struct Layout {
    size: u32,
    align: u32,
    flat: Vec<Flat>,
    kind: Kind,
}

enum Kind {
    Scalar(Type),
    String,
    List(Box<Layout>),
    /// A list of tuples of a key and a value.
    Map(Box<Layout>),
    /// A bit for each.
    Flags(Vec<String>),
    /// An end of a stream or future: a number for the session. Those of a function are counted.
    Channel(usize),
    /// A resource, also as a number, and whether it is given away.
    Handle(bool),
    /// Each case has fields with their offsets.
    Cases(Shape, u32, Vec<Vec<(u32, Layout)>>),
}

/// What the session knows by a number.
#[derive(Clone, Copy)]
pub enum Part<'a> {
    /// The end of a stream or future.
    End(&'a Arc<Flow>),
    Own,
    Borrow,
}

enum Shape {
    Record(Vec<String>),
    Tuple,
    Variant(Vec<String>),
    Enum(Vec<String>),
    Option,
    Result,
}

/// How a function's parameters and result are passed.
pub struct Signature {
    params: Layout,
    ret: Option<Layout>,
    /// How to call an async function through its caller.
    shape: Option<caller::Shape>,
    /// What handles the streams and futures in its type.
    pub flows: Vec<Arc<Flow>>,
}

/// Session memory while a function runs that an import calls.
pub trait Memory {
    fn data(&mut self) -> &mut [u8];
    fn allocate(&mut self, size: u32, align: u32) -> Result<u32>;
}

/// A little-endian number of up to 8 bytes.
fn read(memory: &[u8], at: u32, size: u32) -> Result<u64> {
    let Some(found) = memory.get(at as usize..at as usize + size as usize) else {
        bail!("an address is outside of memory");
    };
    let mut bytes = [0; 8];
    bytes[..found.len()].copy_from_slice(found);
    Ok(u64::from_le_bytes(bytes))
}

fn write(memory: &mut [u8], at: u32, size: u32, bits: u64) {
    memory[at as usize..][..size as usize].copy_from_slice(&bits.to_le_bytes()[..size as usize]);
}

impl Layout {
    /// `channels` counts the streams and futures so far.
    fn new(ty: &Type, channels: &mut usize) -> Result<Self> {
        let scalar = |size, flat| Layout {
            size,
            align: size,
            flat: vec![flat],
            kind: Kind::Scalar(ty.clone()),
        };
        let pointer = |kind| Layout { size: 8, align: 4, flat: vec![Flat::I32; 2], kind };
        let payload = |ty: Option<Type>| ty.into_iter().collect::<Vec<_>>();
        let names = |names: Vec<&str>| names.into_iter().map(str::to_owned).collect();
        Ok(match ty {
            Type::Bool | Type::S8 | Type::U8 => scalar(1, Flat::I32),
            Type::S16 | Type::U16 => scalar(2, Flat::I32),
            Type::S32 | Type::U32 | Type::Char => scalar(4, Flat::I32),
            Type::S64 | Type::U64 => scalar(8, Flat::I64),
            Type::Float32 => scalar(4, Flat::F32),
            Type::Float64 => scalar(8, Flat::F64),
            Type::String => pointer(Kind::String),
            Type::List(list) => pointer(Kind::List(Box::new(Self::new(&list.ty(), channels)?))),
            Type::Map(map) => {
                let parts = vec![vec![map.key(), map.value()]];
                pointer(Kind::Map(Box::new(Self::cases(Shape::Tuple, parts, channels)?)))
            }
            Type::Record(record) => {
                let shape = Shape::Record(names(record.fields().map(|f| f.name).collect()));
                Self::cases(shape, vec![record.fields().map(|f| f.ty).collect()], channels)?
            }
            Type::Tuple(tuple) => {
                Self::cases(Shape::Tuple, vec![tuple.types().collect()], channels)?
            }
            Type::Variant(variant) => {
                let shape = Shape::Variant(names(variant.cases().map(|c| c.name).collect()));
                Self::cases(shape, variant.cases().map(|c| payload(c.ty)).collect(), channels)?
            }
            Type::Enum(all) => {
                let cases = all.names().map(|_| Vec::new()).collect();
                Self::cases(Shape::Enum(names(all.names().collect())), cases, channels)?
            }
            Type::Flags(flags) => {
                let names: Vec<_> = flags.names().map(str::to_owned).collect();
                let size = [1, 2, 4][(names.len() > 8) as usize + (names.len() > 16) as usize];
                Layout { kind: Kind::Flags(names), ..scalar(size, Flat::I32) }
            }
            Type::Option(option) => {
                Self::cases(Shape::Option, vec![vec![], vec![option.ty()]], channels)?
            }
            Type::Result(result) => Self::cases(
                Shape::Result,
                vec![payload(result.ok()), payload(result.err())],
                channels,
            )?,
            Type::Stream(_) | Type::Future(_) => {
                *channels += 1;
                Layout { kind: Kind::Channel(*channels - 1), ..scalar(4, Flat::I32) }
            }
            Type::Own(_) | Type::Borrow(_) => {
                let kind = Kind::Handle(matches!(ty, Type::Own(_)));
                Layout { kind, ..scalar(4, Flat::I32) }
            }
            _ => bail!("Abel doesn't support this type yet"),
        })
    }

    fn cases(shape: Shape, cases: Vec<Vec<Type>>, channels: &mut usize) -> Result<Self> {
        let tag = match shape {
            Shape::Record(_) | Shape::Tuple => 0,
            _ => abi::tag_size(cases.len()),
        };
        let cases: Vec<Vec<_>> = (cases.iter())
            .map(|fields| fields.iter().map(|ty| Self::new(ty, channels)).collect::<Result<_>>())
            .collect::<Result<_>>()?;
        let sizes: Vec<Vec<_>> =
            cases.iter().map(|case| case.iter().map(|f| (f.size, f.align)).collect()).collect();
        let abi::Places { offsets, size, align } = abi::place(tag, &sizes);
        let flat = cases.iter().map(|case| case.iter().flat_map(|f| f.flat.clone()).collect());
        let flat = abi::flatten(tag, flat);
        let place =
            |(offsets, fields): (Vec<u32>, Vec<_>)| offsets.into_iter().zip(fields).collect();
        let placed = offsets.into_iter().zip(cases).map(place).collect();
        Ok(Self { size, align, flat, kind: Kind::Cases(shape, tag, placed) })
    }

    /// Reads a value from its flat parts, which are extended to 64 bits.
    fn lift(&self, memory: &[u8], bits: &[u64]) -> Result<Val> {
        match &self.kind {
            Kind::Scalar(ty) => scalar(ty, bits[0]),
            Kind::Channel(_) | Kind::Handle(_) => Ok(Val::U32(bits[0] as u32)),
            Kind::Flags(names) => Ok(flags(names, bits[0])),
            Kind::String | Kind::List(_) | Kind::Map(_) => {
                self.lift_block(memory, bits[0] as u32, bits[1] as u32)
            }
            Kind::Cases(shape, tag, cases) => {
                let (case, mut rest) = match tag {
                    0 => (0, bits),
                    _ => (bits[0] as usize, &bits[1..]),
                };
                let mut values = Vec::new();
                for (_, field) in &cases[case] {
                    let (own, after) = rest.split_at(field.flat.len());
                    values.push(field.lift(memory, own)?);
                    rest = after;
                }
                Ok(shape.build(case, values))
            }
        }
    }

    fn load(&self, memory: &[u8], at: u32) -> Result<Val> {
        match &self.kind {
            Kind::Scalar(ty) => scalar(ty, read(memory, at, self.size)?),
            Kind::Channel(_) | Kind::Handle(_) => Ok(Val::U32(read(memory, at, 4)? as u32)),
            Kind::Flags(names) => Ok(flags(names, read(memory, at, self.size)?)),
            Kind::String | Kind::List(_) | Kind::Map(_) => {
                let (pointer, length) = (read(memory, at, 4)?, read(memory, at + 4, 4)?);
                self.lift_block(memory, pointer as u32, length as u32)
            }
            Kind::Cases(shape, tag, cases) => {
                let case = read(memory, at, *tag)? as usize;
                let fields = cases[case].iter();
                let values = fields.map(|(offset, field)| field.load(memory, at + offset));
                Ok(shape.build(case, values.collect::<Result<_>>()?))
            }
        }
    }

    /// Reads a string, list or map.
    fn lift_block(&self, memory: &[u8], pointer: u32, length: u32) -> Result<Val> {
        if let Kind::Map(entry) = &self.kind {
            let pair = |entry| match entry {
                Val::Tuple(parts) => <[Val; 2]>::try_from(parts).expect("it is a pair").into(),
                _ => unreachable!("its type says so"),
            };
            let entries = entry.load_all(memory, pointer, length)?;
            return Ok(Val::Map(entries.into_iter().map(pair).collect()));
        }
        let Kind::List(item) = &self.kind else {
            let bytes = memory.get(pointer as usize..pointer as usize + length as usize);
            let text = bytes.and_then(|bytes| std::str::from_utf8(bytes).ok());
            let Some(text) = text else { bail!("a string is invalid") };
            return Ok(Val::String(text.into()));
        };
        Ok(Val::List(item.load_all(memory, pointer, length)?))
    }

    /// Reads values that follow each other.
    pub fn load_all(&self, memory: &[u8], at: u32, count: u32) -> Result<Vec<Val>> {
        (0..count).map(|i| self.load(memory, at + i * self.size)).collect()
    }

    /// Writes values one after the other.
    pub fn store_all(&self, memory: &mut dyn Memory, at: u32, values: &[Val]) -> Result<()> {
        let mut places = (at..).step_by(self.size as usize);
        values.iter().try_for_each(|value| self.store(memory, places.next().unwrap(), value))
    }

    /// Calls `convert` with each stream, future and resource in a value.
    pub fn parts(
        &self,
        flows: &[Arc<Flow>],
        value: &mut Val,
        convert: &mut dyn FnMut(&mut Val, Part) -> Result<()>,
    ) -> Result<()> {
        match &self.kind {
            Kind::Channel(number) => convert(value, Part::End(&flows[*number])),
            Kind::Handle(is_owned) => {
                convert(value, if *is_owned { Part::Own } else { Part::Borrow })
            }
            Kind::Cases(shape, _, cases) => {
                let (case, values) = shape.take_apart_mut(value);
                let mut all = cases[case].iter().zip(values);
                all.try_for_each(|((_, field), value)| field.parts(flows, value, convert))
            }
            Kind::List(item) => {
                let Val::List(items) = value else { unreachable!("its type says so") };
                items.iter_mut().try_for_each(|value| item.parts(flows, value, convert))
            }
            // Maps have none.
            Kind::Scalar(_) | Kind::String | Kind::Flags(_) | Kind::Map(_) => Ok(()),
        }
    }

    /// Writes a value to memory.
    fn store(&self, memory: &mut dyn Memory, at: u32, value: &Val) -> Result<()> {
        match &self.kind {
            Kind::Scalar(_) | Kind::Channel(_) | Kind::Handle(_) => {
                write(memory.data(), at, self.size, scalar_bits(value))
            }
            Kind::Flags(names) => write(memory.data(), at, self.size, flag_bits(names, value)),
            Kind::String | Kind::List(_) | Kind::Map(_) => {
                let (pointer, length) = self.lower_block(memory, value)?;
                write(memory.data(), at, 4, pointer.into());
                write(memory.data(), at + 4, 4, length.into());
            }
            Kind::Cases(shape, tag, cases) => {
                let (case, values) = shape.take_apart(value);
                write(memory.data(), at, *tag, case as u64);
                for ((offset, field), value) in cases[case].iter().zip(values) {
                    field.store(memory, at + offset, value)?;
                }
            }
        }
        Ok(())
    }

    /// Turns a value into flat parts.
    fn lower(&self, memory: &mut dyn Memory, value: &Val) -> Result<Vec<u64>> {
        Ok(match &self.kind {
            Kind::Scalar(_) | Kind::Channel(_) | Kind::Handle(_) => vec![scalar_bits(value)],
            Kind::Flags(names) => vec![flag_bits(names, value)],
            Kind::String | Kind::List(_) | Kind::Map(_) => {
                let (pointer, length) = self.lower_block(memory, value)?;
                vec![pointer.into(), length.into()]
            }
            Kind::Cases(shape, tag, cases) => {
                let (case, values) = shape.take_apart(value);
                let mut bits = if *tag == 0 { Vec::new() } else { vec![case as u64] };
                for ((_, field), value) in cases[case].iter().zip(values) {
                    bits.extend(field.lower(memory, value)?);
                }
                bits.resize(self.flat.len(), 0);
                bits
            }
        })
    }

    /// Allocates room for values that follow each other.
    fn allocate(&self, memory: &mut dyn Memory, count: usize) -> Result<u32> {
        let Some(size) = (count as u32).checked_mul(self.size) else {
            bail!("a list is too long");
        };
        memory.allocate(size, self.align)
    }

    fn lower_block(&self, memory: &mut dyn Memory, value: &Val) -> Result<(u32, u32)> {
        match (&self.kind, value) {
            (Kind::String, Val::String(text)) => {
                let at = memory.allocate(text.len() as u32, 1)?;
                memory.data()[at as usize..][..text.len()].copy_from_slice(text.as_bytes());
                Ok((at, text.len() as u32))
            }
            (Kind::List(item), Val::List(items)) => {
                let at = item.allocate(memory, items.len())?;
                item.store_all(memory, at, items)?;
                Ok((at, items.len() as u32))
            }
            (Kind::Map(entry), Val::Map(entries)) => {
                let at = entry.allocate(memory, entries.len())?;
                let Kind::Cases(_, _, cases) = &entry.kind else { unreachable!("it is a tuple") };
                let [(_, key), (value_at, value)] = &cases[0][..] else {
                    unreachable!("it is a pair")
                };
                for (at, entry) in (at..).step_by(entry.size as usize).zip(entries) {
                    key.store(memory, at, &entry.0)?;
                    value.store(memory, at + value_at, &entry.1)?;
                }
                Ok((at, entries.len() as u32))
            }
            _ => unreachable!("Wasmtime checks the types of values"),
        }
    }
}

impl Shape {
    fn build(&self, case: usize, mut values: Vec<Val>) -> Val {
        match self {
            Shape::Record(names) => Val::Record(names.iter().cloned().zip(values).collect()),
            Shape::Tuple => Val::Tuple(values),
            Shape::Enum(names) => Val::Enum(names[case].clone()),
            Shape::Variant(names) => Val::Variant(names[case].clone(), values.pop().map(Box::new)),
            Shape::Option => Val::Option(values.pop().map(Box::new)),
            Shape::Result => {
                let value = values.pop().map(Box::new);
                Val::Result(if case == 0 { Ok(value) } else { Err(value) })
            }
        }
    }

    /// The case of a value, and what is in it.
    fn take_apart<'v>(&self, value: &'v Val) -> (usize, Vec<&'v Val>) {
        let find = |names: &[String], name: &str| names.iter().position(|n| n == name).unwrap();
        let payload = |value: &'v Option<Box<Val>>| value.iter().map(|value| &**value).collect();
        match (self, value) {
            (Shape::Record(_), Val::Record(fields)) => (0, fields.iter().map(|f| &f.1).collect()),
            (Shape::Tuple, Val::Tuple(values)) => (0, values.iter().collect()),
            (Shape::Enum(names), Val::Enum(name)) => (find(names, name), Vec::new()),
            (Shape::Variant(names), Val::Variant(name, value)) => {
                (find(names, name), payload(value))
            }
            (Shape::Option, Val::Option(value)) => (value.is_some() as usize, payload(value)),
            (Shape::Result, Val::Result(Ok(value))) => (0, payload(value)),
            (Shape::Result, Val::Result(Err(value))) => (1, payload(value)),
            _ => unreachable!("Wasmtime checks the types of values"),
        }
    }

    fn take_apart_mut<'v>(&self, value: &'v mut Val) -> (usize, Vec<&'v mut Val>) {
        let (case, _) = self.take_apart(value);
        let values = match value {
            Val::Record(fields) => fields.iter_mut().map(|field| &mut field.1).collect(),
            Val::Tuple(values) => values.iter_mut().collect(),
            Val::Variant(_, value) | Val::Option(value) | Val::Result(Ok(value) | Err(value)) => {
                value.iter_mut().map(|value| &mut **value).collect()
            }
            _ => Vec::new(),
        };
        (case, values)
    }
}

fn flags(names: &[String], bits: u64) -> Val {
    let set = names.iter().enumerate().filter(|(i, _)| bits >> i & 1 == 1);
    Val::Flags(set.map(|(_, name)| name.clone()).collect())
}

fn flag_bits(names: &[String], value: &Val) -> u64 {
    let Val::Flags(set) = value else { unreachable!("Wasmtime checks the types of values") };
    let bit = |(i, name): (usize, &String)| u64::from(set.contains(name)) << i;
    names.iter().enumerate().map(bit).sum()
}

fn scalar(ty: &Type, bits: u64) -> Result<Val> {
    Ok(match ty {
        Type::Bool => Val::Bool(bits as u32 != 0),
        Type::S8 => Val::S8(bits as i8),
        Type::U8 => Val::U8(bits as u8),
        Type::S16 => Val::S16(bits as i16),
        Type::U16 => Val::U16(bits as u16),
        Type::S32 => Val::S32(bits as i32),
        Type::U32 => Val::U32(bits as u32),
        Type::S64 => Val::S64(bits as i64),
        Type::U64 => Val::U64(bits),
        Type::Float32 => Val::Float32(f32::from_bits(bits as u32)),
        Type::Float64 => Val::Float64(f64::from_bits(bits)),
        Type::Char => match char::from_u32(bits as u32) {
            Some(c) => Val::Char(c),
            None => bail!("a character is invalid"),
        },
        _ => unreachable!("only scalars are read like this"),
    })
}

/// The bits of a scalar as a core value. Small signed integers are extended.
fn scalar_bits(value: &Val) -> u64 {
    match *value {
        Val::Bool(v) => v.into(),
        Val::S8(v) => (v as i32 as u32).into(),
        Val::U8(v) => v.into(),
        Val::S16(v) => (v as i32 as u32).into(),
        Val::U16(v) => v.into(),
        Val::S32(v) => (v as u32).into(),
        Val::U32(v) => v.into(),
        Val::S64(v) => v as u64,
        Val::U64(v) => v,
        Val::Float32(v) => v.to_bits().into(),
        Val::Float64(v) => v.to_bits(),
        Val::Char(v) => u32::from(v).into(),
        _ => unreachable!("Wasmtime checks the types of values"),
    }
}

/// Writes out a function's type in full, as `abel_wit::structure` does.
pub fn structure(ty: &ComponentFunc) -> String {
    let params: Vec<_> = ty.params().map(|(name, ty)| format!("{name}: {}", expand(&ty))).collect();
    let ret = ty.results().next().map(|ty| format!(" -> {}", expand(&ty)));
    let kind = if ty.async_() { "async func" } else { "func" };
    format!("{kind}({}){}", params.join(", "), ret.unwrap_or_default())
}

fn expand(ty: &Type) -> String {
    let part = |name: &str, ty: Option<Type>| match ty {
        Some(ty) => format!("{name}({})", expand(&ty)),
        None => name.to_owned(),
    };
    let join = |parts: Vec<String>| parts.join(", ");
    match ty {
        Type::Float32 => "f32".into(),
        Type::Float64 => "f64".into(),
        Type::List(list) => format!("list<{}>", expand(&list.ty())),
        Type::Map(map) => format!("map<{}, {}>", expand(&map.key()), expand(&map.value())),
        Type::Stream(stream) => match stream.ty() {
            Some(item) => format!("stream<{}>", expand(&item)),
            None => "stream".into(),
        },
        Type::Future(future) => match future.ty() {
            Some(item) => format!("future<{}>", expand(&item)),
            None => "future".into(),
        },
        Type::Option(option) => format!("option<{}>", expand(&option.ty())),
        Type::Tuple(tuple) => {
            format!("tuple<{}>", join(tuple.types().map(|ty| expand(&ty)).collect()))
        }
        Type::Result(r) => format!("result<{}, {}>", part("ok", r.ok()), part("err", r.err())),
        Type::Record(record) => {
            let fields = record.fields().map(|f| format!("{}: {}", f.name, expand(&f.ty)));
            format!("record {{ {} }}", join(fields.collect()))
        }
        Type::Variant(variant) => {
            let cases = variant.cases().map(|case| part(case.name, case.ty));
            format!("variant {{ {} }}", join(cases.collect()))
        }
        Type::Enum(all) => {
            format!("enum {{ {} }}", join(all.names().map(str::to_owned).collect()))
        }
        Type::Flags(all) => {
            format!("flags {{ {} }}", join(all.names().map(str::to_owned).collect()))
        }
        // Which resource it is has no name here.
        Type::Own(_) => "own".into(),
        Type::Borrow(_) => "borrow".into(),
        // The names of scalars are the same in lower case.
        _ => format!("{ty:?}").to_lowercase(),
    }
}

impl Signature {
    pub fn new(ty: &ComponentFunc) -> Result<Self> {
        let channels = &mut 0;
        let params = vec![ty.params().map(|(_, ty)| ty).collect()];
        Ok(Self {
            params: Layout::cases(Shape::Tuple, params, channels)?,
            ret: ty.results().next().map(|ty| Layout::new(&ty, channels)).transpose()?,
            shape: None,
            flows: Vec::new(),
        })
    }

    /// The signature of an async function, given its caller.
    pub fn of_caller(ty: &ComponentFunc, shape: caller::Shape) -> Result<Self> {
        let item = |ty: Type| match ty {
            Type::List(list) => list.ty(),
            _ => unreachable!("callers use lists"),
        };
        let mut params: Vec<_> = ty.params().skip(1).map(|(_, ty)| ty).collect();
        if shape.in_memory {
            let Type::Tuple(all) = item(params.remove(0)) else { unreachable!("as above") };
            params = all.types().collect();
        }
        let ret = ty.results().next().filter(|_| shape.has_result);
        let channels = &mut 0;
        Ok(Self {
            params: Layout::cases(Shape::Tuple, vec![params], channels)?,
            ret: ret.map(|ty| Layout::new(&item(ty), channels)).transpose()?,
            shape: Some(shape),
            flows: Vec::new(),
        })
    }

    /// The layout of the items in a list that is the first part of a result.
    pub fn item_of_list(ty: &ComponentFunc) -> Result<Option<Layout>> {
        let Some(Type::Tuple(parts)) = ty.results().next() else { return Ok(None) };
        let Some(Type::List(list)) = parts.types().next() else { return Ok(None) };
        Layout::new(&list.ty(), &mut 0).map(Some)
    }

    /// Converts the streams, futures and resources in arguments.
    pub fn in_args(
        &self,
        args: &mut [Val],
        convert: &mut dyn FnMut(&mut Val, Part) -> Result<()>,
    ) -> Result<()> {
        let Kind::Cases(_, _, cases) = &self.params.kind else { unreachable!("it is a tuple") };
        let mut all = cases[0].iter().zip(args);
        all.try_for_each(|((_, layout), arg)| layout.parts(&self.flows, arg, convert))
    }

    /// The same in a result.
    pub fn in_result(
        &self,
        result: &mut Val,
        convert: &mut dyn FnMut(&mut Val, Part) -> Result<()>,
    ) -> Result<()> {
        let Some(ret) = &self.ret else { return Ok(()) };
        ret.parts(&self.flows, result, convert)
    }

    /// The arguments for the caller.
    pub fn caller_args(&self, ticket: u32, args: Vec<Val>) -> Vec<Val> {
        let args = match self.shape {
            Some(caller::Shape { in_memory: true, .. }) => vec![Val::List(vec![Val::Tuple(args)])],
            _ => args,
        };
        [Val::U32(ticket)].into_iter().chain(args).collect()
    }

    pub fn has_result(&self) -> bool {
        self.ret.is_some()
    }

    fn returns_in_memory(&self) -> bool {
        self.ret.as_ref().is_some_and(|ret| ret.flat.len() > 1)
    }

    /// Reads the arguments that a session's code passed.
    pub fn lift(&self, memory: &[u8], args: &[u64]) -> Result<Vec<Val>> {
        let max = if self.shape.is_some() { abi::MAX_ASYNC_PARAMS } else { abi::MAX_PARAMS };
        let values = match self.params.flat.len() > max {
            true => self.params.load(memory, args[0] as u32)?,
            false => self.params.lift(memory, args)?,
        };
        let Val::Tuple(values) = values else { unreachable!() };
        Ok(values)
    }

    /// Writes the result of an async function, which is always in memory.
    pub fn store(&self, memory: &mut dyn Memory, at: u32, value: &Val) -> Result<()> {
        self.ret.as_ref().map_or(Ok(()), |ret| ret.store(memory, at, value))
    }

    /// Writes the result, returning what is passed directly.
    pub fn lower(
        &self,
        memory: &mut dyn Memory,
        args: &[u64],
        value: Option<&Val>,
    ) -> Result<Option<u64>> {
        let (Some(ret), Some(value)) = (&self.ret, value) else { return Ok(None) };
        if self.returns_in_memory() {
            ret.store(memory, *args.last().unwrap() as u32, value)?;
            return Ok(None);
        }
        Ok(ret.lower(memory, value)?.pop())
    }
}

/// A core value from its bits.
pub fn core_value(ty: &ValType, bits: u64) -> wasmtime::Val {
    match ty {
        ValType::I32 => wasmtime::Val::I32(bits as i32),
        ValType::I64 => wasmtime::Val::I64(bits as i64),
        ValType::F32 => wasmtime::Val::F32(bits as u32),
        ValType::F64 => wasmtime::Val::F64(bits),
        _ => unreachable!("Abel uses no other core types"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use wit_parser::abi::{FlatTypes, WasmType};
    use wit_parser::{Resolve, SizeAlign};

    /// Numbers that look random, and are the same each time.
    struct Random(u64);

    impl Random {
        fn below(&mut self, limit: u64) -> u64 {
            self.0 = self.0.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
            (self.0 >> 33) % limit
        }
    }

    /// Writes a type in WIT, and returns its layout according to `abi`.
    fn random(random: &mut Random, depth: u32) -> (String, (u32, u32), Vec<Flat>) {
        const SCALARS: [(&str, u32, Flat); 9] = [
            ("bool", 1, Flat::I32),
            ("s8", 1, Flat::I32),
            ("u16", 2, Flat::I32),
            ("char", 4, Flat::I32),
            ("u32", 4, Flat::I32),
            ("s64", 8, Flat::I64),
            ("f32", 4, Flat::F32),
            ("f64", 8, Flat::F64),
            ("string", 0, Flat::I32),
        ];
        let kind = if depth == 0 { 0 } else { random.below(5) };
        if kind < 2 {
            let (name, size, flat) = SCALARS[random.below(9) as usize];
            return match size {
                0 => (name.into(), (8, 4), vec![flat; 2]),
                _ => (name.into(), (size, size), vec![flat]),
            };
        }
        let count = [1 + random.below(5), 1, 2][kind as usize - 2];
        let parts: Vec<_> = (0..count).map(|_| self::random(random, depth - 1)).collect();
        let text = parts.iter().map(|part| part.0.as_str()).collect::<Vec<_>>().join(", ");
        let (sizes, flat): (Vec<_>, Vec<_>) =
            parts.into_iter().map(|part| (part.1, part.2)).unzip();
        let (name, sizes, flat) = match kind {
            2 => ("tuple", vec![sizes], vec![flat.concat()]),
            3 => ("option", vec![vec![], sizes], vec![vec![], flat.concat()]),
            _ => ("result", sizes.into_iter().map(|size| vec![size]).collect(), flat),
        };
        let tag = if kind == 2 { 0 } else { abi::tag_size(2) };
        let places = abi::place(tag, &sizes);
        (format!("{name}<{text}>"), (places.size, places.align), abi::flatten(tag, flat))
    }

    /// `wit-parser` has an implementation of its own.
    #[test]
    fn places_are_those_of_the_canonical_abi() {
        let numbers = &mut Random(7);
        let all: Vec<_> = (0..2000).map(|_| random(numbers, 4)).collect();
        let types = all.iter().enumerate();
        let types: String =
            types.map(|(i, (text, ..))| format!("  type t{i} = {text};\n")).collect();
        let mut resolve = Resolve::default();
        let source = format!("package a:b;\ninterface c {{\n{types}}}");
        let package = resolve.push_source("a.wit", &source).unwrap();
        let mut sizes = SizeAlign::default();
        sizes.fill(&resolve);
        let interface = resolve.packages[package].interfaces["c"];
        for (i, (text, size, flat)) in all.iter().enumerate() {
            let ty = &wit_parser::Type::Id(resolve.interfaces[interface].types[&format!("t{i}")]);
            let found = (sizes.size(ty).size_wasm32(), sizes.align(ty).align_wasm32());
            assert_eq!((size.0 as usize, size.1 as usize), found, "{text}");
            let mut storage = vec![WasmType::I32; 1000];
            let mut parts = FlatTypes::new(&mut storage);
            assert!(resolve.push_flat(ty, &mut parts), "{text}");
            let found: Vec<_> = parts.to_vec().iter().map(caller::core_type).collect();
            assert_eq!(*flat, found, "{text}");
        }
        assert_eq!([0x100, 0x101, 0x10000, 0x10001].map(abi::tag_size), [1, 2, 2, 4]);
    }
}
