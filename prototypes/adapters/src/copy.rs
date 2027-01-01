//! Copies values from one memory to another without looking at anything but pointers and handles.
//!
//! This is what would replace `bridge.rs`.

use crate::bridge::Memory;
use wasmtime::{Result, bail, format_err};
use wit_parser::abi::{FlatTypes, WasmType};
use wit_parser::{Handle, Int, Resolve, SizeAlign, Type, TypeDefKind};

pub struct Layout {
    pub size: u32,
    align: u32,
    kind: Kind,
}

enum Kind {
    /// Nothing in it changes.
    Plain,
    /// The address of items, and where their number is unless it is one.
    Block(Option<u32>, Box<Layout>),
    /// The size of the tag, and the parts of each case with their offsets.
    Cases(u32, Vec<Vec<(u32, Layout)>>),
}

/// Where values are copied to.
pub trait Target: Memory {
    /// Is told where an address was written.
    fn points(&mut self, _at: u32) {}
}

/// Describes types, either as they are in memory or flat with eight bytes for each part.
pub struct Types<'a> {
    pub resolve: &'a Resolve,
    pub sizes: &'a SizeAlign,
}

impl Types<'_> {
    /// How many core values a type has. Nothing with more than 64 is passed like that.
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
        let plain = Layout { size, align, kind: Kind::Plain };
        let block = |item| {
            let kind = Kind::Block(Some(if is_flat { 8 } else { 4 }), Box::new(item));
            Ok(Layout { size, align, kind })
        };
        let Type::Id(id) = ty else {
            return match ty {
                Type::String => block(Layout { size: 1, align: 1, kind: Kind::Plain }),
                Type::ErrorContext => bail!("Abel doesn't support this type yet"),
                _ => Ok(plain),
            };
        };
        let payload = |ty: &Option<Type>| ty.iter().copied().collect::<Vec<_>>();
        let layout = match &self.resolve.types[*id].kind {
            TypeDefKind::Type(ty) => return self.layout(ty, is_flat),
            TypeDefKind::List(item) => return block(self.layout(item, false)?),
            TypeDefKind::Enum(_) | TypeDefKind::Flags(_) => return Ok(plain),
            // The adapter has these itself, so its numbers are good enough here.
            TypeDefKind::Stream(_)
            | TypeDefKind::Future(_)
            | TypeDefKind::Handle(Handle::Own(_) | Handle::Borrow(_)) => return Ok(plain),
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
            _ => bail!("Abel doesn't support this type yet"),
        }?;
        debug_assert_eq!((layout.size, is_flat || layout.align == align), (size, true));
        Ok(layout)
    }
}

fn part(memory: &[u8], at: u32, size: u32) -> Result<&[u8]> {
    let found = memory.get(at as usize..).and_then(|rest| rest.get(..size as usize));
    found.ok_or_else(|| format_err!("an address is outside of memory"))
}

fn number(memory: &[u8], at: u32, size: u32) -> Result<u32> {
    let mut bytes = [0; 4];
    bytes[..size as usize].copy_from_slice(part(memory, at, size)?);
    Ok(u32::from_le_bytes(bytes))
}

impl Layout {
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
        if let Kind::Plain = self.kind {
            return Ok(());
        }
        let mut offsets = (0..count).map(|i| i * self.size);
        offsets.try_for_each(|offset| {
            self.follow(&from[at as usize + offset as usize..], from, to, place + offset)
        })
    }

    /// Copies what a value refers to in `from`, after the value itself.
    pub fn follow(&self, value: &[u8], from: &[u8], to: &mut dyn Target, place: u32) -> Result<()> {
        match &self.kind {
            Kind::Plain => Ok(()),
            Kind::Block(count_at, item) => {
                let pointer = number(value, 0, 4)?;
                let count = count_at.map_or(Ok(1), |at| number(value, at, 4))?;
                let Some(size) = item.size.checked_mul(count) else { bail!("a list is too long") };
                // Not to ask for more than there is.
                part(from, pointer, size)?;
                let new = to.allocate(size, item.align)?;
                to.data()[place as usize..][..4].copy_from_slice(&new.to_le_bytes());
                to.points(place);
                item.copy(from, pointer, count, to, new)
            }
            Kind::Cases(tag, cases) => {
                let Some(case) = cases.get(number(value, 0, *tag)? as usize) else {
                    bail!("a case is invalid");
                };
                let mut parts = case.iter();
                parts.try_for_each(|(offset, part)| {
                    part.follow(&value[*offset as usize..], from, to, place + offset)
                })
            }
        }
    }
}

/// What is passed to an adapter: values, and then the places of addresses in them.
#[derive(Default)]
pub struct Passed {
    bytes: Vec<u8>,
    pointers: Vec<u32>,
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
    fn points(&mut self, at: u32) {
        self.pointers.push(at);
    }
}

impl Passed {
    /// Everything as one list, and the offset and number of the places in it. The items have eight
    /// bytes only so that the list is aligned like that.
    pub fn finish(mut self) -> (Vec<u64>, u32, u32) {
        let from = self.bytes.len().next_multiple_of(4);
        self.bytes.resize(from, 0);
        self.bytes.extend(self.pointers.iter().flat_map(|at| at.to_le_bytes()));
        self.bytes.resize(self.bytes.len().next_multiple_of(8), 0);
        let words = self.bytes.as_chunks::<8>().0.iter().map(|word| u64::from_le_bytes(*word));
        (words.collect(), from as u32, self.pointers.len() as u32)
    }
}
