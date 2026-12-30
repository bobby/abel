//! Checks and repairs reference counts from outside, by finding all references.

use crate::value::number;
use abel_compiler::emit::Holder;
use abel_compiler::layout::Layouts;
use abel_compiler::runtime::{self, Block};
use abel_compiler::{Con, State, Type};
use std::collections::{BTreeMap, HashMap, HashSet};

/// What the block at the end of a reference holds.
enum Contents {
    Nothing,
    Value(Type),
    Items(Type, u32),
    Environment,
    /// The number of a resource, unless others have it now.
    Resource,
}

/// A task, as `runtime.wat` describes it.
pub struct Fiber {
    pub address: u32,
    /// What it waits for, or zero if it was running.
    pub leaf: u32,
    /// The scopes that it opened.
    scopes: Vec<u32>,
    /// What it must do at its end, innermost first.
    guards: Vec<u32>,
}

/// The tasks that a root has.
pub fn fibers(memory: &[u8], root: u32) -> Vec<Fiber> {
    let word = |at: u32| number(memory, at, 4) as u32;
    let list = |mut at: u32, next: &dyn Fn(u32) -> u32, end: u32| {
        let mut all = Vec::new();
        while at != end {
            all.push(at);
            at = next(at);
        }
        all
    };
    let (mut open, mut all) = (vec![root], Vec::new());
    while let Some(scope) = open.pop() {
        for address in list(word(scope), &|fiber| word(fiber + 16), 0) {
            let scopes = list(word(address + 8), &|scope| word(scope + 4), word(address + 12));
            let outer = |guard: u32| word(guard + word(guard + 12) + 24);
            let guards = list(word(address + 36), &outer, 0);
            open.extend(&scopes);
            all.push(Fiber { address, leaf: word(address), scopes, guards });
        }
    }
    all
}

/// The frames of a task that waits, except for what it waits for.
fn frames(memory: &[u8], fiber: &Fiber) -> Vec<u32> {
    let (mut all, end) = (Vec::new(), fiber.address + 32);
    let mut frame = number(memory, fiber.leaf + 8, 4) as u32;
    while frame != end {
        all.push(frame);
        frame = number(memory, frame + 8, 4) as u32;
    }
    all
}

/// The tasks that wait for operations of streams and futures, with the numbers of these.
pub fn watched(memory: &[u8]) -> Vec<(u32, u32)> {
    let word = |at: u32| number(memory, at, 4) as u32;
    let table = word(runtime::WAITS);
    if table == 0 {
        return Vec::new();
    }
    let count = runtime::capacity(memory[table as usize - 8].into()) / 4 - 1;
    let entries = (0..count).map(|id| (word(table + 4 + 4 * id), id));
    entries.filter(|(event, _)| event & 1 == 1).map(|(event, id)| (word(event - 1), id)).collect()
}

/// The functions that some task that waits will call at its end.
pub fn guards(memory: &[u8], fibers: &[Fiber]) -> Vec<u32> {
    let word = |at: u32| number(memory, at, 4) as u32;
    let guards = fibers.iter().filter(|fiber| fiber.leaf != 0).flat_map(|fiber| &fiber.guards);
    guards.map(|guard| word(guard + word(guard + 12) + 16)).collect()
}

pub struct Heap<'a> {
    pub state: &'a State,
    /// What each function that drops a block expects in it, by table index.
    pub holders: &'a HashMap<u32, Holder>,
    pub tags: &'a BTreeMap<u32, String>,
}

impl Heap<'_> {
    fn layouts(&self) -> Layouts<'_> {
        Layouts::new(self.state)
    }

    /// Finds the references in a flat value.
    fn in_flat(&self, ty: &Type, bits: &[u64], found: &mut Vec<(u32, Contents)>) {
        if self.state.resource(ty).is_some() {
            return found.push((bits[0] as u32, Contents::Resource));
        }
        let Some(cases) = self.layouts().cases(ty) else {
            if let Type::Con(..) = ty {
                self.in_words(ty, bits[0] as u32, bits[1] as u32, found);
            }
            return;
        };
        let (case, mut rest) = match cases.tag {
            0 => (0, bits),
            _ => (bits[0] as usize, &bits[1..]),
        };
        for slot in &cases.cases[case] {
            let (own, after) = rest.split_at(self.layouts().flat_slot(slot).len());
            rest = after;
            match slot.boxed {
                true => found.push((own[0] as u32, Contents::Value(slot.ty.clone()))),
                false => self.in_flat(&slot.ty, own, found),
            }
        }
    }

    fn in_memory(&self, memory: &[u8], ty: &Type, at: u32, found: &mut Vec<(u32, Contents)>) {
        if !self.layouts().is_counted(ty) {
            return;
        }
        if self.state.resource(ty).is_some() {
            return found.push((number(memory, at, 4) as u32, Contents::Resource));
        }
        let Some(cases) = self.layouts().cases(ty) else {
            let [a, b] = [at, at + 4].map(|at| number(memory, at, 4) as u32);
            return self.in_words(ty, a, b, found);
        };
        let case = number(memory, at, cases.tag) as usize;
        let offsets = self.layouts().offsets(&cases, case);
        for (slot, offset) in cases.cases[case].iter().zip(offsets) {
            if slot.boxed {
                let address = number(memory, at + offset, 4) as u32;
                found.push((address, Contents::Value(slot.ty.clone())));
            } else {
                self.in_memory(memory, &slot.ty, at + offset, found);
            }
        }
    }

    fn in_words(&self, ty: &Type, a: u32, b: u32, found: &mut Vec<(u32, Contents)>) {
        let Type::Con(con, parts) = ty else { unreachable!() };
        found.push(match con {
            Con::Fn => (b, Contents::Environment),
            Con::Array => (a, Contents::Items(parts[0].clone(), b)),
            _ => (a, Contents::Nothing),
        });
    }

    /// Finds what the tasks of a root hold, including the blocks that describe them. Those
    /// that were running when a trap came hold only what they must still do.
    fn in_tasks(&self, memory: &[u8], root: u32, found: &mut Vec<(u32, Contents)>) {
        let word = |at: u32| number(memory, at, 4) as u32;
        found.push((root, Contents::Nothing));
        if word(runtime::WAITS) != 0 {
            found.push((word(runtime::WAITS), Contents::Nothing));
        }
        for fiber in fibers(memory, root) {
            found.push((fiber.address, Contents::Nothing));
            found.extend(fiber.scopes.iter().map(|scope| (*scope, Contents::Nothing)));
            let finally = |guard: u32| {
                let end = guard + word(guard + 12);
                [(guard, Contents::Nothing), (word(end + 20), Contents::Environment)]
            };
            if fiber.leaf == 0 {
                found.extend(fiber.guards.iter().flat_map(|guard| finally(*guard)));
                continue;
            }
            for frame in frames(memory, &fiber) {
                match self.holders.get(&word(frame + 4)) {
                    Some(Holder::Finally) => found.extend(finally(frame)),
                    Some(Holder::Frame(points)) => {
                        found.push((frame, Contents::Nothing));
                        let here = points.iter().find(|(point, _)| *point == word(frame + 12));
                        for (offset, ty) in here.iter().flat_map(|(_, saved)| saved) {
                            self.in_memory(memory, ty, frame + offset, found);
                        }
                    }
                    _ => unreachable!("other functions have no frames"),
                }
            }
            found.push((fiber.leaf, Contents::Nothing));
            if let Some(Holder::Arguments(ty, offset)) = self.holders.get(&word(fiber.leaf)) {
                self.in_memory(memory, ty, fiber.leaf + offset, found);
            }
        }
    }

    /// Counts the references to each block that can be reached from some flat values. Also
    /// finds the numbers of resources, and of the ends of streams and futures whose other end is
    /// elsewhere.
    /// What is in a block that has been freed means nothing.
    fn references(
        &self,
        memory: &[u8],
        blocks: &[Block],
        roots: &[(Type, Vec<u64>)],
        tasks: Option<u32>,
        mut open: Vec<(u32, Contents)>,
    ) -> (HashMap<u32, u32>, HashSet<u32>) {
        let freed: HashSet<u32> =
            blocks.iter().filter(|b| b.is_free()).map(|b| b.address).collect();
        for (ty, bits) in roots {
            self.in_flat(ty, bits, &mut open);
        }
        if let Some(root) = tasks {
            self.in_tasks(memory, root, &mut open);
        }
        let (mut counts, mut links) = (HashMap::new(), HashSet::new());
        while let Some((address, contents)) = open.pop() {
            let count = counts.entry(address).or_insert(0);
            *count += 1;
            if *count > 1 || freed.contains(&address) {
                continue;
            }
            match contents {
                Contents::Nothing => {}
                Contents::Resource => {
                    if number(memory, address, 4) != 0 {
                        links.insert(number(memory, address + 4, 4) as u32);
                    }
                }
                // An atom holds an option. This is `some`, and the other end is in a component.
                Contents::Value(Type::Con(Con::Option, parts)) if self.state.is_link(&parts[0]) => {
                    let at = address as usize;
                    if memory[at] != 0 && memory[at + 4] != 0 {
                        links.insert(number(memory, address + 8, 4) as u32);
                    }
                }
                Contents::Value(ty) => self.in_memory(memory, &ty, address, &mut open),
                Contents::Items(ty, count) => {
                    let (size, _) = self.layouts().size_align(&ty);
                    if self.layouts().is_counted(&ty) {
                        for i in 0..count {
                            self.in_memory(memory, &ty, address + i * size, &mut open);
                        }
                    }
                }
                Contents::Environment => {
                    // Empty ones, and those without references, have no function.
                    let drop = number(memory, address, 4) as u32;
                    if address != runtime::EMPTY && drop != 0 {
                        let all = [abel_compiler::Prim::U32.into()].into_iter();
                        let Holder::Environment(types) = &self.holders[&drop] else {
                            unreachable!("an environment has its own function")
                        };
                        let all = all.chain(types.iter().cloned());
                        let ty = Type::new(Con::Tuple, all);
                        self.in_memory(memory, &ty, address, &mut open);
                    }
                }
            }
        }
        (counts, links)
    }

    /// Compares every block's count with the references to it. Returns the numbers of the
    /// ends of streams and futures that these lead to.
    pub fn check(
        &self,
        memory: &[u8],
        roots: &[(Type, Vec<u64>)],
        tasks: Option<u32>,
    ) -> Result<HashSet<u32>, String> {
        let blocks = runtime::blocks(memory, runtime::START)?;
        let (expected, links) = self.references(memory, &blocks, roots, tasks, Vec::new());
        let mut problems: BTreeMap<String, usize> = BTreeMap::new();
        for block in blocks {
            let found = expected.get(&block.address).copied().unwrap_or(0);
            let name = self.name(&block);
            let problem = match (found, block) {
                (0, block) if block.is_free() || block.is_permanent() => continue,
                (_, block) if block.is_permanent() || block.count == found => continue,
                (_, block) if block.is_free() => format!("freed `{name}` still in use"),
                (0, _) => format!("leaked `{name}`"),
                (_, block) => {
                    format!("`{name}` with {found} references and a count of {}", block.count)
                }
            };
            *problems.entry(problem).or_default() += 1;
        }
        report(problems).map(|()| links)
    }

    fn name(&self, block: &Block) -> String {
        self.tags.get(&block.tag).cloned().unwrap_or_else(|| format!("type {}", block.tag))
    }

    /// Makes every count right and frees what nothing refers to. Code that stopped
    /// before its end leaves such blocks.
    ///
    /// `result` is a task that is done, with the type of its result. Returns the numbers of
    /// the ends of streams and futures that are left.
    pub fn repair(
        &self,
        memory: &mut [u8],
        roots: &[(Type, Vec<u64>)],
        tasks: Option<u32>,
        result: Option<(u32, &Type)>,
    ) -> HashSet<u32> {
        let blocks = runtime::blocks(memory, runtime::START).expect("traps leave memory valid");
        let mut found = Vec::new();
        if let Some((address, ty)) = result {
            found.push((address, Contents::Nothing));
            self.in_memory(memory, ty, address + 48, &mut found);
        }
        let (expected, links) = self.references(memory, &blocks, roots, tasks, found);
        let mut write = |at: u32, word: u32| {
            memory[at as usize..][..4].copy_from_slice(&word.to_le_bytes());
        };
        let mut lists = [0; 64];
        for block in blocks.iter().rev().filter(|b| !b.is_permanent()) {
            let header = block.address - 8;
            match expected.get(&block.address) {
                Some(count) => write(header + 4, *count),
                None => {
                    write(header + 4, u32::MAX);
                    write(block.address, lists[block.class as usize]);
                    lists[block.class as usize] = header;
                }
            }
        }
        for class in runtime::CLASSES {
            write(4 * class, lists[class as usize]);
        }
        links
    }
}

/// Describes how the blocks in use differ between two moments.
pub fn difference(
    before: &[Block],
    after: &[Block],
    tags: &BTreeMap<u32, String>,
) -> Result<(), String> {
    let in_use = |blocks: &[Block]| -> BTreeMap<u32, Block> {
        let used = blocks.iter().filter(|b| !b.is_free() && !b.is_permanent());
        used.map(|b| (b.address, *b)).collect()
    };
    let (before, after) = (in_use(before), in_use(after));
    let mut problems: BTreeMap<String, usize> = BTreeMap::new();
    let mut add = |what: &str, block: &Block| {
        let name = tags.get(&block.tag).map_or("unknown", |n| n);
        *problems.entry(format!("{what} `{name}`")).or_default() += 1;
    };
    for (address, block) in &after {
        match before.get(address) {
            None => add("leaked", block),
            Some(old) if old.count != block.count => add("changed the count of", block),
            Some(_) => {}
        }
    }
    before.iter().filter(|(a, _)| !after.contains_key(a)).for_each(|(_, b)| add("freed", b));
    report(problems)
}

fn report(problems: BTreeMap<String, usize>) -> Result<(), String> {
    let lines: Vec<_> = problems.iter().map(|(what, n)| format!("{n} x {what}")).collect();
    if lines.is_empty() { Ok(()) } else { Err(lines.join("\n")) }
}
