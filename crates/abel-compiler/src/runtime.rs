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
pub const END: u32 = 8;
/// The first address that isn't reserved for the allocator's state.
pub const START: u32 = 1168;
/// Where the two words of the key for hashes are. It is zero unless the host gives one.
pub const HASH_KEY: u32 = 256;
/// The address that stands for every empty string, array and environment.
pub const EMPTY: u32 = 24;

/// Names for the tags of the blocks that only the runtime makes.
pub const TAGS: [(u32, &str); 6] =
    [(2, "task"), (3, "scope"), (4, "tasks"), (5, "waiting tasks"), (6, "wait"), (7, "cleanup")];

/// The address of the block with the tasks that wait for calls, by the call's number.
pub const WAITS: u32 = 248;
/// Where a session counts how often it has recovered from a trap.
pub const RECOVERIES: u32 = 252;
/// The address of the task that a session's form was, once it is done.
pub const FINISHED: u32 = 12;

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
    types: Vec<(Vec<ValType>, Vec<ValType>)>,
    /// The functions of the canonical ABI, which come before the others.
    imports: Vec<(&'static str, &'static str, u32)>,
    functions: Vec<Source>,
    exports: Vec<(&'static str, u32)>,
}

static PARSED: LazyLock<Parsed> =
    LazyLock::new(|| parse().expect("the runtime was assembled when the compiler was built"));

fn parse() -> Result<Parsed, Error> {
    let mut indices = Vec::new();
    let mut parsed = Parsed {
        types: Vec::new(),
        imports: Vec::new(),
        functions: Vec::new(),
        exports: Vec::new(),
    };
    let convert = &mut wasm_encoder::reencode::RoundtripReencoder;
    for payload in Parser::new(0).parse_all(WASM) {
        match payload? {
            Payload::TypeSection(section) => {
                for ty in section.into_iter_err_on_gc_types() {
                    let ty = ty?;
                    let mut all = |types: &[wasmparser::ValType]| {
                        types.iter().map(|ty| convert.val_type(*ty)).collect::<Result<Vec<_>, _>>()
                    };
                    parsed.types.push((all(ty.params())?, all(ty.results())?));
                }
            }
            Payload::ImportSection(section) => {
                for import in section.into_imports() {
                    let import = import?;
                    if let wasmparser::TypeRef::Func(ty) = import.ty {
                        parsed.imports.push((import.module, import.name, ty));
                    }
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
                        let index = export.index - parsed.imports.len() as u32;
                        parsed.exports.push((export.name, index));
                    }
                }
            }
            Payload::CodeSectionEntry(body) => {
                let (params, results) = parsed.types[indices[parsed.functions.len()]].clone();
                let mut locals = Vec::new();
                for group in body.get_locals_reader()? {
                    let (count, ty) = group?;
                    locals.extend(vec![convert.val_type(ty)?; count as usize]);
                }
                parsed.functions.push(Source { params, results, locals, body });
            }
            _ => {}
        }
    }
    Ok(parsed)
}

/// Where functions are copied to. Each method returns an index there.
pub trait Link {
    fn function(&mut self, function: Runtime) -> u32;
    /// A function of the canonical ABI, given its module, name and type.
    fn import(&mut self, module: &str, name: &str, ty: u32) -> u32;
    fn type_index(&mut self, params: &[ValType], results: &[ValType]) -> u32;
}

struct Linker<'a, L>(&'a mut L);

impl<L: Link> Reencode for Linker<'_, L> {
    type Error = Infallible;

    fn function_index(&mut self, index: u32) -> Result<u32, Error> {
        Ok(match PARSED.imports.get(index as usize) {
            Some((module, name, ty)) => {
                let (params, results) = &PARSED.types[*ty as usize];
                let ty = self.0.type_index(params, results);
                self.0.import(module, name, ty)
            }
            None => self.0.function(Runtime(index - PARSED.imports.len() as u32)),
        })
    }

    fn type_index(&mut self, index: u32) -> Result<u32, Error> {
        let (params, results) = &PARSED.types[index as usize];
        Ok(self.0.type_index(params, results))
    }
}

impl Runtime {
    /// Finds an exported function.
    pub fn named(name: &str) -> Self {
        let found = PARSED.exports.iter().find(|(n, _)| *n == name);
        Runtime(found.unwrap_or_else(|| panic!("the runtime has no `{name}`")).1)
    }

    pub fn name(self) -> &'static str {
        let found = PARSED.exports.iter().find(|(_, index)| *index == self.0);
        found.map_or("runtime", |(name, _)| name)
    }

    pub fn source(self) -> &'static Source {
        &PARSED.functions[self.0 as usize]
    }
}

impl Source {
    /// Passes on the function's instructions, except for the final `end`.
    pub fn copy(&self, link: &mut impl Link, mut push: impl FnMut(Instruction<'static>)) {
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

/// The memory of a session.
pub fn memory_type() -> MemoryType {
    MemoryType { minimum: 1, maximum: None, memory64: false, shared: false, page_size_log2: None }
}

/// The memory of a module that has its own, with room for data of a certain size.
pub fn memory(data: u32) -> MemorySection {
    let mut section = MemorySection::new();
    let minimum = u64::from(START + data).div_ceil(1 << 16);
    section.memory(MemoryType { minimum, ..memory_type() });
    section
}

/// Where blocks start in a memory that has data of a certain size first.
pub fn heap_start(data: u32) -> u32 {
    (START + data).next_multiple_of(8)
}

/// Initializes that memory. The data goes before everything that is allocated.
pub fn data(data: &[u8]) -> DataSection {
    let mut section = DataSection::new();
    let end = heap_start(data.len() as u32);
    section.active(0, &ConstExpr::i32_const(END as i32), end.to_le_bytes());
    if !data.is_empty() {
        section.active(0, &ConstExpr::i32_const(START as i32), data.iter().copied());
    }
    section
}

/// What a session's memory starts with, as an address and the value of the word there.
pub const INITIAL: (u32, u32) = (END, START);

/// A block of memory that was allocated at some time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Block {
    /// Where its payload starts.
    pub address: u32,
    /// Its size with its header.
    pub size: u32,
    /// The type of what it holds, as in `Output::tags`, if the module keeps tags.
    pub tag: u32,
    pub count: u32,
}

impl Block {
    pub fn is_free(&self) -> bool {
        self.count >= FREE
    }

    /// Whether it is never freed, as string literals aren't.
    pub fn is_permanent(&self) -> bool {
        self.count == 0
    }
}

/// Counts from this one on mean that a block is free.
const FREE: u32 = 1 << 31;
/// Flags in the word with a block's size, as `runtime.wat` describes them.
const IN_BIN: u32 = 1;
const AFTER_FREE: u32 = 2;
const HAS_TAG: u32 = 4;
/// Where the lists of small blocks start and end, the bits for the bins, and the bins.
const SMALL: (u32, u32) = (28, 248);
const BITS: u32 = 272;
const BINS: u32 = 304;

fn word(memory: &[u8], at: u32) -> Result<u32, String> {
    let bytes = memory.get(at as usize..at as usize + 4);
    let bytes = bytes.ok_or_else(|| format!("there is no memory at {at}"))?;
    Ok(u32::from_le_bytes(bytes.try_into().unwrap()))
}

/// How many bytes there is room for at an address where a block's payload starts.
pub fn capacity(memory: &[u8], address: u32) -> u32 {
    let header = word(memory, address - 8).expect("the address of a block");
    (header & !7) - 8 - (header & HAS_TAG)
}

/// Finds all blocks, starting at the address `start`. Fails if memory isn't as the
/// allocator leaves it.
pub fn blocks(memory: &[u8], start: u32) -> Result<Vec<Block>, String> {
    let end = word(memory, END)?;
    let (mut blocks, mut at) = (Vec::new(), start);
    while at < end {
        let (header, count) = (word(memory, at)?, word(memory, at + 4)?);
        let size = header & !7;
        if size < 16 || size > end - at {
            return Err(format!("the header of the block at {at} was overwritten"));
        }
        let tag = match header & HAS_TAG {
            0 => 0,
            _ => word(memory, at + size - 4)?,
        };
        blocks.push(Block { address: at + 8, size, tag, count });
        at += size;
    }
    Ok(blocks)
}

/// Frees some of the blocks that start at an address, and makes everything right that the
/// allocator knows about free blocks. Code that stopped at any point can have left it wrong.
pub fn rebuild(memory: &mut [u8], blocks: &[Block], is_free: impl Fn(&Block) -> bool) {
    let mut write = |at: u32, word: u32| {
        memory[at as usize..][..4].copy_from_slice(&word.to_le_bytes());
    };
    (SMALL.0..SMALL.1).step_by(4).for_each(|at| write(at, 0));
    (BITS..START).step_by(4).for_each(|at| write(at, 0));
    let mut bins = [0; ((START - BINS) / 4) as usize];
    let mut free: Option<(u32, u32)> = None;
    for block in blocks {
        let at = block.address - 8;
        if is_free(block) {
            // In case that something still refers to it.
            write(at + 4, u32::MAX);
            free = Some((free.map_or(at, |(first, _)| first), at + block.size));
            continue;
        }
        let tagged = if block.tag == 0 { 0 } else { HAS_TAG };
        let Some((first, end)) = free.take() else {
            write(at, block.size | tagged);
            continue;
        };
        write(at, block.size | tagged | AFTER_FREE);
        let size = end - first;
        let k = 25 - (size | 64).leading_zeros();
        let bin = ((k << 3) + (size >> (k + 3))) as usize;
        write(first, size | IN_BIN);
        write(first + 4, FREE);
        write(first + 8, bins[bin]);
        write(end - 4, first);
        if bins[bin] != 0 {
            write(bins[bin] + 4, FREE | first >> 3);
        }
        bins[bin] = first;
    }
    if let Some((first, _)) = free {
        write(END, first);
    }
    let mut bits = [0; 8];
    for (bin, first) in bins.into_iter().enumerate() {
        write(BINS + 4 * bin as u32, first);
        bits[bin / 32] |= u32::from(first != 0) << (bin % 32);
    }
    (BITS..).step_by(4).zip(bits).for_each(|(at, word)| write(at, word));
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
        alloc: TypedFunc<(u32, u32), u32>,
        free: TypedFunc<u32, ()>,
        realloc: TypedFunc<(u32, u32, u32, u32), u32>,
        /// The size and contents of each live allocation, by address.
        live: BTreeMap<u32, (u32, u8)>,
    }

    impl Heap {
        fn new() -> Self {
            Self::with("alloc")
        }

        fn with(alloc: &str) -> Self {
            let names = [alloc, "free", "cabi_realloc"];
            let wasm = runtime_module(&names.map(|name| (name, Runtime::named(name))));
            let engine = Engine::default();
            let module = Module::new(&engine, wasm).unwrap();
            let mut store = Store::new(&engine, ());
            let instance = Instance::new(&mut store, &module, &[]).unwrap();
            Self {
                memory: instance.get_memory(&mut store, "memory").unwrap(),
                alloc: instance.get_typed_func(&mut store, alloc).unwrap(),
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
            self.word(END)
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

        /// Checks everything that `runtime.wat` says about free blocks.
        fn validate(&self) {
            let word = |at: u32| self.word(at);
            let found = blocks(self.memory.data(&self.store), START).unwrap();
            let (mut small, mut large) = (Vec::new(), Vec::new());
            let mut before = None;
            for block in &found {
                let at = block.address - 8;
                let flags = word(at) & 7;
                assert_eq!(flags & AFTER_FREE != 0, before.is_some(), "the block at {at}");
                if let Some(before) = before {
                    assert_eq!(word(at - 4), before);
                    assert_eq!(flags & IN_BIN, 0, "neighbors at {before} and {at}");
                }
                before = (flags & IN_BIN != 0).then_some(at);
                match (block.is_free(), before) {
                    (true, Some(_)) => large.push(at),
                    (true, None) => small.push(at),
                    (false, _) => assert_eq!(before, None),
                }
            }
            assert_eq!(before, None, "a free block is the last one");
            let mut listed = Vec::new();
            for size in (16..=448).step_by(8) {
                let mut at = word(20 + size / 2);
                while at != 0 {
                    assert_eq!(word(at) & !7, size);
                    listed.push(at);
                    at = word(at + 8);
                }
            }
            listed.sort();
            assert_eq!(listed, small);
            listed.clear();
            for bin in 0..(START - BINS) / 4 {
                let (mut at, mut before) = (word(BINS + 4 * bin), 0);
                let bit = word(BITS + 4 * (bin / 32)) >> (bin % 32) & 1;
                assert_eq!(bit != 0, at != 0, "the bit for bin {bin}");
                while at != 0 {
                    assert_eq!(word(at + 4), FREE | before >> 3);
                    listed.push(at);
                    (before, at) = (at, word(at + 8));
                }
            }
            listed.sort();
            assert_eq!(listed, large);
        }

        fn alloc(&mut self, size: u32, fill: u8) -> u32 {
            let pointer = self.alloc.call(&mut self.store, (size, 9)).unwrap();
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
        for block in [16, 24, 32, 40, 120, 128, 144, 448, 480, 1024, 1536, 1 << 20, 3 << 20] {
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
        assert_eq!(heap.alloc(97, 3), second);
        assert_eq!(heap.alloc(100, 4), first);
        // Resizing within a block keeps it.
        heap.realloc(first, 104);
        assert!(heap.live.contains_key(&first));
        heap.realloc(first, 60);
        assert!(heap.live.contains_key(&first));
        heap.realloc(first, 500);
        assert!(!heap.live.contains_key(&first));
        let last = heap.alloc(1000, 5);
        heap.realloc(last, 10);
        assert!(!heap.live.contains_key(&last));
    }

    #[test]
    fn free_neighbors_are_joined_and_split() {
        let mut heap = Heap::new();
        let blocks = [0; 5].map(|_| heap.alloc(1000, 1));
        let end = heap.end();
        // In each order, the three in the middle make room for one large block.
        for order in [[1, 2, 3], [3, 2, 1], [1, 3, 2], [2, 1, 3]] {
            order.into_iter().for_each(|index| heap.free(blocks[index]));
            heap.validate();
            let large = heap.alloc(3000, 2);
            assert_eq!(large, blocks[1]);
            heap.free(large);
            assert_eq!([1, 2, 3].map(|index| heap.alloc(1000, index)), blocks[1..4]);
            assert_eq!(heap.end(), end);
        }
        // Memory at the end isn't handed out any more.
        heap.free(blocks[4]);
        heap.free(blocks[3]);
        assert_eq!(heap.end(), blocks[3] - 8);
        heap.validate();
    }

    #[test]
    fn memory_is_shared_by_all_sizes() {
        // Each phase needs about 2 MB of blocks with another size, and then frees them.
        const PHASE: u32 = 2 << 20;
        let mut heap = Heap::new();
        for round in 0..3 {
            for size in [24, 200, 1000, 90, 5000, 70_000, 40, 1_000_000, 440, 300_000] {
                let all: Vec<_> = (0..PHASE / size).map(|_| heap.alloc(size, 1)).collect();
                // Some orders leave gaps for a while.
                for start in [1, 0] {
                    all.iter().skip(start).step_by(2).for_each(|block| heap.free(*block));
                }
            }
            heap.validate();
            let pages = heap.memory.size(&heap.store);
            assert!(pages < 2 * u64::from(PHASE >> 16), "{pages} pages after round {round}");
        }
    }

    #[test]
    fn memory_can_be_rebuilt() {
        let mut heap = Heap::new();
        let mut random = Random(7);
        let all: Vec<_> = (0..500).map(|_| random.size()).map(|size| heap.alloc(size, 1)).collect();
        all.iter().step_by(3).for_each(|block| heap.free(*block));
        // Nothing but the sizes of blocks and what is in use is needed.
        let memory = heap.memory.data_mut(&mut heap.store);
        memory[28..248].fill(0xee);
        memory[BITS as usize..START as usize].fill(0xee);
        let found = blocks(memory, START).unwrap();
        let live = &heap.live;
        rebuild(memory, &found, |block| !live.contains_key(&block.address));
        heap.validate();
        let end = heap.end();
        let free: u32 = blocks(heap.memory.data(&heap.store), START)
            .unwrap()
            .iter()
            .filter(|block| block.is_free())
            .map(|block| block.size)
            .sum();
        assert!(free > 0);
        while heap.end() == end {
            heap.alloc(8, 2);
        }
        heap.validate();
        let left = blocks(heap.memory.data(&heap.store), START).unwrap();
        assert!(left.iter().all(|block| !block.is_free()), "all of it was used first");
    }

    #[test]
    fn random_operations() {
        for seed in 1..=8 {
            let tagged = seed % 2 == 0;
            let mut heap = Heap::with(if tagged { "tagged_alloc" } else { "alloc" });
            let mut random = Random(0x9e37_79b9_7f4a_7c15 ^ seed);
            for step in 0..5_000 {
                let index = random.below(heap.live.len().max(1) as u32) as usize;
                let chosen = heap.live.keys().nth(index).copied();
                match (random.below(100), chosen) {
                    // Alternate between growing and shrinking.
                    (n, Some(p)) if n < if step / 1000 % 2 == 0 { 35 } else { 60 } => heap.free(p),
                    // This doesn't keep tags.
                    (90.., Some(p)) if !tagged => {
                        let size = random.size();
                        heap.realloc(p, size);
                    }
                    _ => {
                        let size = random.size();
                        heap.alloc(size, step as u8);
                    }
                }
                if step % 100 == 0 {
                    heap.validate();
                }
            }
            // Walking through memory finds exactly these.
            let mut found = blocks(heap.memory.data(&heap.store), START).unwrap();
            found.retain(|block| !block.is_free());
            assert!(found.iter().map(|b| b.address).eq(heap.live.keys().copied()));
            assert!(found.iter().all(|b| b.count == 1 && (b.tag == 9) == tagged));
            // Nothing is lost: the same allocations fit in what was freed.
            let sizes: Vec<_> = heap.live.values().map(|(size, _)| *size).collect();
            let pages = heap.memory.size(&heap.store);
            for pointer in heap.live.keys().copied().collect::<Vec<_>>() {
                heap.free(pointer);
            }
            heap.validate();
            for size in sizes {
                heap.alloc(size, 7);
            }
            assert_eq!(heap.memory.size(&heap.store), pages);
        }
    }

    #[test]
    fn running_out_of_memory_traps() {
        let mut heap = Heap::new();
        for size in [0x7ffffff9, u32::MAX - 7, u32::MAX] {
            assert!(heap.alloc.call(&mut heap.store, (size, 9)).is_err(), "{size}");
        }
        let small = heap.alloc(8, 1);
        assert!(heap.realloc.call(&mut heap.store, (small, 8, 1, u32::MAX)).is_err());
        // The largest block takes half of memory, so there isn't room for two.
        let alloc = heap.alloc.clone();
        let results = [0; 2].map(|_| alloc.call(&mut heap.store, (0x7ffffff8, 9)).is_ok());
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
        assert!(all.len() < 1100);
        assert!(!runtime_module(&[]).windows(6).any(|w| w == b"memory"));
    }
}
