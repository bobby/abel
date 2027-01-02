//! Copies values between a session's memory and that of an adapter.
//!
//! Nothing here knows what a value means. Bytes are copied as they are, and only addresses and
//! handles are corrected. Wasmtime reads and writes the values themselves, in the adapter.

use wasmtime::{Result, bail, format_err};
use wit_parser::abi::{FlatTypes, WasmType};
use wit_parser::{Int, Resolve, SizeAlign, Type, TypeDefKind};

#[derive(Default)]
pub struct Layout {
    pub size: u32,
    align: u32,
    kind: Kind,
}

#[derive(Default)]
enum Kind {
    /// Nothing in it changes.
    #[default]
    Plain,
    Handle(Handle),
    /// The address of items, and where their number is unless it is one.
    Block(Option<u32>, Box<Layout>),
    /// The size of the tag, and the parts of each case with their offsets.
    Cases(u32, Vec<Vec<(u32, Layout)>>),
}

/// What a session knows by a number of its own. Each has the index of its type in an adapter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Handle {
    /// The end of a stream or future.
    End(usize),
    Own(usize),
    Borrow(usize),
}

/// Memory that grows while values are written.
pub trait Memory {
    fn data(&mut self) -> &mut [u8];
    /// Is told where something was written.
    fn wrote(&mut self, _at: u32, _size: u32) {}
    fn allocate(&mut self, size: u32, align: u32) -> Result<u32>;
}

/// Where values are copied to. It is told what was copied there.
pub trait Target: Memory {
    /// The address of an address.
    fn address(&mut self, _at: u32) {}
    /// The address of a handle, which still is the one of the source.
    fn handle(&mut self, at: u32, handle: Handle);
    /// The address of a block in the source that isn't empty.
    fn block(&mut self, _from: u32) {}
}

/// Describes types, either as they are in memory or flat with eight bytes for each part. So one
/// walk is enough for both.
pub struct Types<'a> {
    pub resolve: &'a Resolve,
    pub sizes: &'a SizeAlign,
    /// Finds the index of the type of a handle.
    pub handle: &'a dyn Fn(&TypeDefKind) -> Option<Handle>,
}

fn unsupported() -> wasmtime::Error {
    format_err!("Abel doesn't support this type yet")
}

impl Types<'_> {
    /// How many core values a type has. None with more than 64 is passed like that.
    pub fn flat_count(&self, ty: &Type) -> usize {
        let mut storage = [WasmType::I32; 64];
        let mut parts = FlatTypes::new(&mut storage);
        if self.resolve.push_flat(ty, &mut parts) { parts.to_vec().len() } else { 65 }
    }

    /// The flat arguments of a function, which has an address if there are more than `max`, and
    /// their number.
    pub fn params(&self, types: &[Type], max: usize) -> Result<(Layout, usize)> {
        let count = types.iter().map(|ty| self.flat_count(ty)).sum();
        if count <= max {
            return Ok((self.tuple(types, true)?, count));
        }
        let all = Box::new(self.tuple(types, false)?);
        Ok((Layout { size: 8, align: 8, kind: Kind::Block(None, all) }, 1))
    }

    pub fn tuple(&self, types: &[Type], is_flat: bool) -> Result<Layout> {
        self.cases(None, &[types.to_vec()], is_flat)
    }

    fn cases(&self, tag: Option<Int>, cases: &[Vec<Type>], is_flat: bool) -> Result<Layout> {
        let tag_size = match tag {
            None => 0,
            Some(_) if is_flat => 4,
            Some(Int::U8) => 1,
            Some(Int::U16) => 2,
            Some(_) => 4,
        };
        let (mut size, mut align) = (tag_size, tag_size.max(1));
        let mut all = Vec::new();
        for case in cases {
            let mut at = match tag {
                None => 0,
                Some(_) if is_flat => 8,
                Some(tag) => {
                    let payloads = cases.iter().map(|case| case.first());
                    self.sizes.payload_offset(tag, payloads).size_wasm32() as u32
                }
            };
            let mut parts = Vec::new();
            for ty in case {
                let part = self.layout(ty, is_flat)?;
                at = at.next_multiple_of(part.align);
                (at, align) = (at + part.size, align.max(part.align));
                parts.push((at - part.size, part));
            }
            size = size.max(at);
            all.push(parts);
        }
        let is_plain = all.iter().flatten().all(|(_, part)| matches!(part.kind, Kind::Plain));
        let kind = if is_plain { Kind::Plain } else { Kind::Cases(tag_size, all) };
        Ok(Layout { size: size.next_multiple_of(align), align, kind })
    }

    pub fn layout(&self, ty: &Type, is_flat: bool) -> Result<Layout> {
        let (size, align) = match is_flat {
            true => (8 * self.flat_count(ty) as u32, 8),
            false => {
                let align = self.sizes.align(ty).align_wasm32();
                (self.sizes.size(ty).size_wasm32() as u32, align as u32)
            }
        };
        let of_kind = |kind| Ok(Layout { size, align, kind });
        let block = |item| of_kind(Kind::Block(Some(if is_flat { 8 } else { 4 }), Box::new(item)));
        let Type::Id(id) = ty else {
            return match ty {
                Type::String => block(Layout { size: 1, align: 1, kind: Kind::Plain }),
                Type::ErrorContext => Err(unsupported()),
                _ => of_kind(Kind::Plain),
            };
        };
        let payload = |ty: &Option<Type>| ty.iter().copied().collect::<Vec<_>>();
        let layout = match &self.resolve.types[*id].kind {
            TypeDefKind::Type(ty) => return self.layout(ty, is_flat),
            TypeDefKind::List(item) => return block(self.layout(item, false)?),
            TypeDefKind::Map(key, value) => return block(self.tuple(&[*key, *value], false)?),
            TypeDefKind::Enum(_) | TypeDefKind::Flags(_) => return of_kind(Kind::Plain),
            kind @ (TypeDefKind::Stream(_) | TypeDefKind::Future(_) | TypeDefKind::Handle(_)) => {
                return of_kind(Kind::Handle((self.handle)(kind).ok_or_else(unsupported)?));
            }
            TypeDefKind::Record(record) => {
                self.tuple(&record.fields.iter().map(|f| f.ty).collect::<Vec<_>>(), is_flat)
            }
            TypeDefKind::Tuple(tuple) => self.tuple(&tuple.types, is_flat),
            TypeDefKind::Variant(variant) => {
                let cases: Vec<_> = variant.cases.iter().map(|case| payload(&case.ty)).collect();
                self.cases(Some(variant.tag()), &cases, is_flat)
            }
            TypeDefKind::Option(some) => self.cases(Some(Int::U8), &[vec![], vec![*some]], is_flat),
            TypeDefKind::Result(result) => {
                let cases = [payload(&result.ok), payload(&result.err)];
                self.cases(Some(Int::U8), &cases, is_flat)
            }
            _ => return Err(unsupported()),
        }?;
        debug_assert_eq!((layout.size, is_flat || layout.align == align), (size, true));
        Ok(layout)
    }
}

fn part(memory: &[u8], at: u32, size: u32) -> Result<&[u8]> {
    let found = memory.get(at as usize..).and_then(|rest| rest.get(..size as usize));
    found.ok_or_else(|| format_err!("an address is outside of memory"))
}

/// A little-endian number of up to four bytes.
pub fn number(memory: &[u8], at: u32, size: u32) -> Result<u32> {
    let mut bytes = [0; 4];
    bytes[..size as usize].copy_from_slice(part(memory, at, size)?);
    Ok(u32::from_le_bytes(bytes))
}

impl Layout {
    /// What a single core value is, if it is a handle.
    pub fn only_handle(&self) -> Option<Handle> {
        match &self.kind {
            Kind::Handle(handle) => Some(*handle),
            Kind::Cases(0, cases) => match &cases[0][..] {
                [(_, part)] => part.only_handle(),
                _ => None,
            },
            _ => None,
        }
    }

    pub fn has_handles(&self) -> bool {
        match &self.kind {
            Kind::Plain => false,
            Kind::Handle(_) => true,
            Kind::Block(_, item) => item.has_handles(),
            Kind::Cases(_, cases) => cases.iter().flatten().any(|(_, part)| part.has_handles()),
        }
    }

    /// Copies some values that follow each other to a place that is there already.
    pub fn copy(
        &self,
        from: &[u8],
        at: u32,
        count: u32,
        to: &mut dyn Target,
        place: u32,
    ) -> Result<()> {
        let Some(size) = self.size.checked_mul(count) else { bail!("a list is too long") };
        let bytes = part(from, at, size)?;
        to.data()[place as usize..][..size as usize].copy_from_slice(bytes);
        to.wrote(place, size);
        if let Kind::Plain = self.kind {
            return Ok(());
        }
        (0..count)
            .map(|i| i * self.size)
            .try_for_each(|offset| self.follow(&bytes[offset as usize..], from, to, place + offset))
    }

    /// Copies what a value refers to in `from`, after the value itself.
    pub fn follow(&self, value: &[u8], from: &[u8], to: &mut dyn Target, place: u32) -> Result<()> {
        match &self.kind {
            Kind::Plain => {}
            Kind::Handle(handle) => to.handle(place, *handle),
            Kind::Block(count_at, item) => {
                let address = number(value, 0, 4)?;
                let count = count_at.map_or(Ok(1), |at| number(value, at, 4))?;
                let Some(size) = item.size.checked_mul(count) else { bail!("a list is too long") };
                // Not to ask for more than there is.
                part(from, address, size)?;
                let new = to.allocate(size, item.align)?;
                to.data()[place as usize..][..4].copy_from_slice(&new.to_le_bytes());
                to.address(place);
                if size > 0 {
                    to.block(address);
                }
                item.copy(from, address, count, to, new)?;
            }
            Kind::Cases(tag, cases) => {
                let Some(case) = cases.get(number(value, 0, *tag)? as usize) else {
                    bail!("a case is invalid");
                };
                for (offset, part) in case {
                    part.follow(&value[*offset as usize..], from, to, place + offset)?;
                }
            }
        }
        Ok(())
    }
}

/// What is passed to an adapter: values, and then the places of addresses in them.
#[derive(Default)]
pub struct Passed {
    pub bytes: Vec<u8>,
    addresses: Vec<u32>,
    /// The places of handles, which still are the session's numbers.
    pub handles: Vec<(u32, Handle)>,
}

impl Memory for Passed {
    fn data(&mut self) -> &mut [u8] {
        &mut self.bytes
    }

    fn allocate(&mut self, size: u32, align: u32) -> Result<u32> {
        let at = self.bytes.len().next_multiple_of(align as usize);
        self.bytes.resize(at + size as usize, 0);
        Ok(at as u32)
    }
}

impl Target for Passed {
    fn address(&mut self, at: u32) {
        self.addresses.push(at);
    }

    fn handle(&mut self, at: u32, handle: Handle) {
        self.handles.push((at, handle));
    }
}

impl Passed {
    /// The flat arguments of a function, which come first, as the session's code passed them.
    pub fn arguments(layout: &Layout, memory: &[u8], flat: &[u64]) -> Result<Self> {
        let mut passed = Self::default();
        passed.bytes.extend(flat.iter().flat_map(|part| part.to_le_bytes()));
        let values = passed.bytes.clone();
        layout.follow(&values, memory, &mut passed, 0)?;
        Ok(passed)
    }

    /// Everything as one list, and the offset and number of the places in it.
    pub fn finish(mut self) -> (Vec<u8>, u32, u32) {
        self.bytes.extend(self.addresses.iter().flat_map(|at| at.to_le_bytes()));
        let from = self.bytes.len() - 4 * self.addresses.len();
        (self.bytes, from as u32, self.addresses.len() as u32)
    }
}

#[cfg(test)]
mod tests {
    use crate::adapter::core_type;
    use abel_compiler::layout::{Flat, abi};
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
            let found: Vec<_> = parts.to_vec().iter().map(core_type).collect();
            assert_eq!(*flat, found, "{text}");
        }
        assert_eq!([0x100, 0x101, 0x10000, 0x10001].map(abi::tag_size), [1, 2, 2, 4]);
    }
}
