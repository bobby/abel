//! The memory runtime, written in `runtime.wat`.
//!
//! Its functions are copied into the modules that use them, along with the functions
//! those call. They keep their state in memory, so copies can share it.

use std::convert::Infallible;
use std::sync::LazyLock;
use wasm_encoder::reencode::{Error, Reencode};
use wasm_encoder::{ConstExpr, DataSection, Instruction, MemorySection, MemoryType, ValType};
use wasmparser::{FunctionBody, Operator, Parser, Payload};

static WASM: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/runtime.wasm"));

/// Where the end of the used memory is stored.
const END: i32 = 8;
/// The first address that isn't reserved for the allocator's state.
const START: u32 = 256;

/// A function of the runtime, by index.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Runtime(u32);

pub struct Source {
    pub params: Vec<ValType>,
    pub results: Vec<ValType>,
    pub locals: Vec<ValType>,
    body: FunctionBody<'static>,
}

struct Parsed {
    functions: Vec<Source>,
    exports: Vec<(&'static str, u32)>,
}

static PARSED: LazyLock<Parsed> =
    LazyLock::new(|| parse().expect("the runtime was assembled when the compiler was built"));

fn parse() -> Result<Parsed, Error> {
    let (mut types, mut indices) = (Vec::new(), Vec::new());
    let mut parsed = Parsed { functions: Vec::new(), exports: Vec::new() };
    let convert = &mut Linker(|_| unreachable!("types don't call functions"));
    for payload in Parser::new(0).parse_all(WASM) {
        match payload? {
            Payload::TypeSection(section) => {
                for ty in section.into_iter_err_on_gc_types() {
                    types.push(ty?);
                }
            }
            Payload::FunctionSection(section) => {
                for index in section {
                    indices.push(index? as usize);
                }
            }
            Payload::ExportSection(section) => {
                for export in section {
                    let export = export?;
                    if export.kind == wasmparser::ExternalKind::Func {
                        parsed.exports.push((export.name, export.index));
                    }
                }
            }
            Payload::CodeSectionEntry(body) => {
                let ty = &types[indices[parsed.functions.len()]];
                let mut locals = Vec::new();
                for group in body.get_locals_reader()? {
                    let (count, ty) = group?;
                    locals.extend(vec![convert.val_type(ty)?; count as usize]);
                }
                let mut all = |types: &[wasmparser::ValType]| {
                    types.iter().map(|ty| convert.val_type(*ty)).collect::<Result<Vec<_>, _>>()
                };
                let (params, results) = (all(ty.params())?, all(ty.results())?);
                parsed.functions.push(Source { params, results, locals, body });
            }
            _ => {}
        }
    }
    Ok(parsed)
}

/// Gives called functions their index in the new module.
struct Linker<F>(F);

impl<F: FnMut(Runtime) -> u32> Reencode for Linker<F> {
    type Error = Infallible;

    fn function_index(&mut self, index: u32) -> Result<u32, Error> {
        Ok((self.0)(Runtime(index)))
    }
}

impl Runtime {
    /// Finds an exported function.
    #[cfg_attr(not(test), expect(dead_code, reason = "records will use it first (M2.2)"))]
    pub fn named(name: &str) -> Self {
        let found = PARSED.exports.iter().find(|(n, _)| *n == name);
        Runtime(found.unwrap_or_else(|| panic!("the runtime has no `{name}`")).1)
    }

    pub fn source(self) -> &'static Source {
        &PARSED.functions[self.0 as usize]
    }
}

impl Source {
    /// Passes on the function's instructions, except for the final `end`.
    pub fn copy(
        &self,
        link: impl FnMut(Runtime) -> u32,
        mut push: impl FnMut(Instruction<'static>),
    ) {
        let mut linker = Linker(link);
        let mut operators = self.body.get_operators_reader().unwrap();
        while !operators.eof() {
            let operator: Operator<'static> = operators.read().unwrap();
            if !operators.eof() {
                push(linker.instruction(operator).unwrap());
            }
        }
    }
}

/// The memory of a module that has its own.
pub fn memory() -> MemorySection {
    let mut section = MemorySection::new();
    section.memory(MemoryType {
        minimum: 1,
        maximum: None,
        memory64: false,
        shared: false,
        page_size_log2: None,
    });
    section
}

/// Initializes that memory.
pub fn data() -> DataSection {
    let mut section = DataSection::new();
    section.active(0, &ConstExpr::i32_const(END), START.to_le_bytes());
    section
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::emit::runtime_module;
    use std::collections::BTreeMap;
    use wasmtime::{Engine, Instance, Memory, Module, Store, TypedFunc};

    struct Heap {
        store: Store<()>,
        memory: Memory,
        alloc: TypedFunc<u32, u32>,
        free: TypedFunc<u32, ()>,
        realloc: TypedFunc<(u32, u32, u32, u32), u32>,
        /// The size and contents of each live allocation, by address.
        live: BTreeMap<u32, (u32, u8)>,
    }

    impl Heap {
        fn new() -> Self {
            let names = ["alloc", "free", "cabi_realloc"];
            let wasm = runtime_module(&names.map(|name| (name, Runtime::named(name))));
            let engine = Engine::default();
            let module = Module::new(&engine, wasm).unwrap();
            let mut store = Store::new(&engine, ());
            let instance = Instance::new(&mut store, &module, &[]).unwrap();
            Self {
                memory: instance.get_memory(&mut store, "memory").unwrap(),
                alloc: instance.get_typed_func(&mut store, "alloc").unwrap(),
                free: instance.get_typed_func(&mut store, "free").unwrap(),
                realloc: instance.get_typed_func(&mut store, "cabi_realloc").unwrap(),
                store,
                live: BTreeMap::new(),
            }
        }

        fn word(&self, address: u32) -> u32 {
            let bytes = &self.memory.data(&self.store)[address as usize..][..4];
            u32::from_le_bytes(bytes.try_into().unwrap())
        }

        fn end(&self) -> u32 {
            self.word(END as u32)
        }

        /// Checks a new allocation against the others, and fills it.
        fn add(&mut self, pointer: u32, size: u32, fill: u8) {
            assert_eq!(pointer % 8, 0);
            assert!(pointer >= START + 8);
            assert!(pointer + size <= self.end());
            assert_eq!(self.word(pointer - 4), 1, "the reference count");
            if let Some((before, (length, _))) = self.live.range(..=pointer).next_back() {
                assert!(before + length <= pointer - 8, "overlaps the previous one");
            }
            if let Some((after, _)) = self.live.range(pointer..).next() {
                assert!(pointer + size <= after - 8, "overlaps the next one");
            }
            self.live.insert(pointer, (size, fill));
            self.bytes(pointer, size).fill(fill);
        }

        fn bytes(&mut self, pointer: u32, size: u32) -> &mut [u8] {
            &mut self.memory.data_mut(&mut self.store)[pointer as usize..][..size as usize]
        }

        fn alloc(&mut self, size: u32, fill: u8) -> u32 {
            let pointer = self.alloc.call(&mut self.store, size).unwrap();
            self.add(pointer, size, fill);
            pointer
        }

        /// Forgets an allocation after checking that nothing else wrote to it.
        fn remove(&mut self, pointer: u32) -> (u32, u8) {
            let (size, fill) = self.live.remove(&pointer).unwrap();
            assert!(self.bytes(pointer, size).iter().all(|b| *b == fill), "it was overwritten");
            (size, fill)
        }

        fn free(&mut self, pointer: u32) {
            self.remove(pointer);
            self.free.call(&mut self.store, pointer).unwrap();
        }

        fn realloc(&mut self, pointer: u32, size: u32) {
            let (old_size, fill) = self.remove(pointer);
            let args = (pointer, old_size, 1, size);
            let new = self.realloc.call(&mut self.store, args).unwrap();
            let kept = old_size.min(size);
            assert!(self.bytes(new, kept).iter().all(|b| *b == fill), "contents were lost");
            self.add(new, size, fill);
        }
    }

    /// A small generator (xorshift), so that failures can be repeated.
    struct Random(u64);

    impl Random {
        fn below(&mut self, limit: u32) -> u32 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            ((self.0 >> 32) % limit as u64) as u32
        }

        /// Mostly small, sometimes up to a megabyte.
        fn size(&mut self) -> u32 {
            let bits = match self.below(100) {
                0..90 => 8,
                90..99 => 13,
                _ => 20,
            };
            let limit = 1 << (self.below(bits) + 1);
            self.below(limit + 1)
        }
    }

    #[test]
    fn block_sizes() {
        let mut heap = Heap::new();
        // Each payload is the largest that fits its block, and one byte more doesn't.
        for block in [16, 24, 32, 48, 64, 96, 128, 1024, 1536, 1 << 20, 3 << 20] {
            let before = heap.end();
            heap.alloc(block - 8, 1);
            assert_eq!(heap.end() - before, block);
            let before = heap.end();
            heap.alloc(block - 7, 2);
            assert!(heap.end() - before > block);
        }
        let before = heap.end();
        heap.alloc(0, 0);
        assert_eq!(heap.end() - before, 16);
    }

    #[test]
    fn freed_blocks_are_reused() {
        let mut heap = Heap::new();
        let first = heap.alloc(100, 1);
        let second = heap.alloc(100, 2);
        heap.free(first);
        heap.free(second);
        assert_eq!(heap.alloc(90, 3), second);
        assert_eq!(heap.alloc(100, 4), first);
        // Resizing within a block keeps it.
        heap.realloc(first, 110);
        assert!(heap.live.contains_key(&first));
        heap.realloc(first, 500);
        assert!(!heap.live.contains_key(&first));
    }

    #[test]
    fn random_operations() {
        for seed in 1..=8 {
            let mut heap = Heap::new();
            let mut random = Random(0x9e37_79b9_7f4a_7c15 ^ seed);
            for step in 0..5_000 {
                let index = random.below(heap.live.len().max(1) as u32) as usize;
                let chosen = heap.live.keys().nth(index).copied();
                match (random.below(100), chosen) {
                    // Alternate between growing and shrinking.
                    (n, Some(p)) if n < if step / 1000 % 2 == 0 { 35 } else { 60 } => heap.free(p),
                    (90.., Some(p)) => {
                        let size = random.size();
                        heap.realloc(p, size);
                    }
                    _ => {
                        let size = random.size();
                        heap.alloc(size, step as u8);
                    }
                }
            }
            // Nothing is lost: the same allocations fit in what was freed.
            let sizes: Vec<_> = heap.live.values().map(|(size, _)| *size).collect();
            for pointer in heap.live.keys().copied().collect::<Vec<_>>() {
                heap.free(pointer);
            }
            let end = heap.end();
            for size in sizes {
                heap.alloc(size, 7);
            }
            assert_eq!(heap.end(), end);
        }
    }

    #[test]
    fn running_out_of_memory_traps() {
        let mut heap = Heap::new();
        for size in [0x7ffffff9, u32::MAX - 7, u32::MAX] {
            assert!(heap.alloc.call(&mut heap.store, size).is_err(), "{size}");
        }
        let small = heap.alloc(8, 1);
        assert!(heap.realloc.call(&mut heap.store, (small, 8, 1, u32::MAX)).is_err());
        // The largest block takes half of memory, so there isn't room for two.
        let alloc = heap.alloc.clone();
        let results = [0; 2].map(|_| alloc.call(&mut heap.store, 0x7ffffff8).is_ok());
        assert_eq!(results, [true, false]);
        // What is left still works.
        heap.alloc(1000, 2);
        heap.free(small);
    }

    #[test]
    fn only_what_is_used_is_copied() {
        let all = runtime_module(&[("cabi_realloc", Runtime::named("cabi_realloc"))]);
        let free = runtime_module(&[("free", Runtime::named("free"))]);
        println!("with realloc: {} bytes, only free: {} bytes", all.len(), free.len());
        assert!(free.len() + 100 < all.len());
        assert!(all.len() < 512);
        assert!(!runtime_module(&[]).windows(6).any(|w| w == b"memory"));
    }
}
