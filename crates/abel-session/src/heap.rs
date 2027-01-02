//! Checks and repairs reference counts from outside, by finding all references.

use crate::read::number;
use abel_compiler::emit::Holder;
use abel_compiler::layout::{Layouts, Slot, weak_block};
use abel_compiler::patch::{Role, TypeTable};
use abel_compiler::runtime::layout::{block, fiber, frame, guard, leaf, scope, state, waits};
use abel_compiler::runtime::{self, Block};
use abel_compiler::{Con, Type};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// What the block at the end of a reference holds.
enum Contents {
    Nothing,
    Value(Type),
    Items(Type, u32),
    Environment,
    /// The number of a resource, unless others have it now.
    Resource,
    /// The address of an atom, which isn't kept by this.
    Weak,
}

/// A task, which `runtime.wat` calls a fiber.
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
    while let Some(owner) = open.pop() {
        for address in list(word(owner + scope::FIRST), &|at| word(at + fiber::NEXT), 0) {
            let own = word(address + fiber::SCOPE);
            let scopes = list(word(address + fiber::OPENED), &|at| word(at + scope::OUTER), own);
            let outer = |at: u32| word(at + word(at + guard::SIZE) + guard::OUTER);
            let guards = list(word(address + fiber::GUARD), &outer, 0);
            open.extend(&scopes);
            all.push(Fiber { address, leaf: word(address + fiber::LEAF), scopes, guards });
        }
    }
    all
}

/// The frames of a task that waits, except for what it waits for.
fn frames(memory: &[u8], task: &Fiber) -> Vec<u32> {
    let (mut all, end) = (Vec::new(), task.address + fiber::FRAME);
    let mut at = number(memory, task.leaf + leaf::PARENT, 4) as u32;
    while at != end {
        all.push(at);
        at = number(memory, at + frame::PARENT, 4) as u32;
    }
    all
}

/// The tasks that wait for operations of streams and futures, with the numbers of these.
pub fn watched(memory: &[u8]) -> Vec<(u32, u32)> {
    let word = |at: u32| number(memory, at, 4) as u32;
    let table = word(state::WAITS);
    if table == 0 {
        return Vec::new();
    }
    let count = (runtime::capacity(memory, table) - waits::FIRST) / 4;
    let entries = (0..count).map(|id| (word(table + waits::FIRST + 4 * id), id));
    let events = entries.filter(|(at, _)| at & waits::IS_EVENT != 0);
    events.map(|(at, id)| (word(at - waits::IS_EVENT + waits::EVENT_FIBER), id)).collect()
}

/// The functions that some task that waits will call at its end.
pub fn guards(memory: &[u8], fibers: &[Fiber]) -> Vec<u32> {
    let word = |at: u32| number(memory, at, 4) as u32;
    let guards = fibers.iter().filter(|fiber| fiber.leaf != 0).flat_map(|fiber| &fiber.guards);
    guards.map(|at| word(at + word(at + guard::SIZE) + guard::AFTER)).collect()
}

/// What is in the block of a part of a type.
fn boxed(ty: &Type, slot: &Slot) -> Contents {
    match ty {
        Type::Con(Con::Weak, _) => Contents::Weak,
        _ => Contents::Value(slot.ty.clone()),
    }
}

/// What can be reached from outside of the memory.
struct References {
    /// How many references each block has.
    counts: HashMap<u32, u32>,
    /// The numbers of the ends of streams and futures whose other end is elsewhere.
    links: HashSet<u32>,
    /// The blocks that weak references share.
    weak: HashSet<u32>,
    /// The blocks of resources and of ends of streams and futures.
    handles: HashSet<u32>,
    /// What each block refers to.
    parts: HashMap<u32, Vec<u32>>,
}

/// How many blocks there are of some kind, and their size with their headers.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Usage {
    pub count: usize,
    pub bytes: usize,
}

/// Values that refer to each other in circles, which always lead through atoms or something
/// that contains one.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Circles {
    /// The types of the values in each.
    pub types: Vec<String>,
    pub count: usize,
    /// Whether something else refers to them. Otherwise nothing ever frees them.
    pub in_use: bool,
}

/// What is in a session's memory.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Memory {
    pub values: BTreeMap<String, Usage>,
    /// Resources, and ends of streams and futures.
    pub handles: BTreeMap<String, Usage>,
    pub circles: Vec<Circles>,
    /// What only the circles that aren't in use keep, and these themselves.
    pub lost: Usage,
}

pub struct Heap<'a> {
    pub types: &'a TypeTable,
    /// What each function that drops a block expects in it, by table index.
    pub holders: &'a HashMap<u32, Holder>,
    pub tags: &'a BTreeMap<u32, String>,
}

impl Heap<'_> {
    fn layouts(&self) -> Layouts<'_, TypeTable> {
        Layouts { types: self.types, weak: true }
    }

    /// Finds the references in a flat value.
    fn in_flat(&self, ty: &Type, bits: &[u64], found: &mut Vec<(u32, Contents)>) {
        if self.types.role(ty) == Role::Resource {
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
                true => found.push((own[0] as u32, boxed(ty, slot))),
                false => self.in_flat(&slot.ty, own, found),
            }
        }
    }

    fn in_memory(&self, memory: &[u8], ty: &Type, at: u32, found: &mut Vec<(u32, Contents)>) {
        if !self.layouts().is_counted(ty) {
            return;
        }
        if self.types.role(ty) == Role::Resource {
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
                found.push((address, boxed(ty, slot)));
            } else {
                self.in_memory(memory, &slot.ty, at + offset, found);
            }
        }
    }

    fn in_words(&self, ty: &Type, a: u32, b: u32, found: &mut Vec<(u32, Contents)>) {
        let Type::Con(con, parts) = ty else { unreachable!() };
        found.push(match con {
            // A function or a dynamic value.
            Con::Fn | Con::Named(_) => (b, Contents::Environment),
            Con::Array => (a, Contents::Items(parts[0].clone(), b)),
            _ => (a, Contents::Nothing),
        });
    }

    /// Finds what the tasks of a root hold, including the blocks that describe them. Those
    /// that were running when a trap came hold only what they must still do.
    fn in_tasks(&self, memory: &[u8], root: u32, found: &mut Vec<(u32, Contents)>) {
        let word = |at: u32| number(memory, at, 4) as u32;
        found.push((root, Contents::Nothing));
        if word(state::WAITS) != 0 {
            found.push((word(state::WAITS), Contents::Nothing));
        }
        for fiber in fibers(memory, root) {
            found.push((fiber.address, Contents::Nothing));
            let bound = word(fiber.address + fiber::BOUND);
            if bound != 0 {
                self.in_flat(self.types.bound_type(), &[bound.into()], found);
            }
            found.extend(fiber.scopes.iter().map(|scope| (*scope, Contents::Nothing)));
            let finally = |at: u32| {
                let environment = word(at + word(at + guard::SIZE) + guard::AFTER_ENVIRONMENT);
                [(at, Contents::Nothing), (environment, Contents::Environment)]
            };
            if fiber.leaf == 0 {
                found.extend(fiber.guards.iter().flat_map(|guard| finally(*guard)));
                continue;
            }
            for at in frames(memory, &fiber) {
                match self.holders.get(&word(at + frame::CANCEL)) {
                    Some(Holder::Finally) => found.extend(finally(at)),
                    Some(Holder::Frame(points)) => {
                        found.push((at, Contents::Nothing));
                        let here =
                            points.iter().find(|(point, _)| *point == word(at + frame::POINT));
                        for (offset, ty) in here.iter().flat_map(|(_, saved)| saved) {
                            self.in_memory(memory, ty, at + offset, found);
                        }
                    }
                    _ => unreachable!("other functions have no frames"),
                }
            }
            found.push((fiber.leaf, Contents::Nothing));
            if let Some(Holder::Arguments(ty, offset)) =
                self.holders.get(&word(fiber.leaf + leaf::DROP_ARGS))
            {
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
        keeps_parts: bool,
    ) -> References {
        let freed: HashSet<u32> =
            blocks.iter().filter(|b| b.is_free()).map(|b| b.address).collect();
        for (ty, bits) in roots {
            self.in_flat(ty, bits, &mut open);
        }
        if let Some(root) = tasks {
            self.in_tasks(memory, root, &mut open);
        }
        let mut counts = HashMap::new();
        let (mut links, mut weak) = (HashSet::new(), HashSet::new());
        let (mut handles, mut parts) = (HashSet::new(), HashMap::new());
        while let Some((address, contents)) = open.pop() {
            // A value that wasn't computed yet when a trap came.
            if address == 0 {
                continue;
            }
            let count = counts.entry(address).or_insert(0);
            *count += 1;
            if *count > 1 || freed.contains(&address) {
                continue;
            }
            let others = open.len();
            match contents {
                Contents::Nothing => {}
                Contents::Resource => {
                    handles.insert(address);
                    if number(memory, address, 4) != 0 {
                        links.insert(number(memory, address + 4, 4) as u32);
                    }
                }
                // An atom holds an option. This is `some`, and the other end is in a component.
                Contents::Value(ref ty @ Type::Con(Con::Tuple, ref parts))
                    if let [Type::Con(Con::Option, held), shared] = &parts[..]
                        && self.types.role(&held[0]) == Role::Link =>
                {
                    handles.insert(address);
                    let at = address as usize;
                    if memory[at] != 0 && memory[at + 4] != 0 {
                        links.insert(number(memory, address + 8, 4) as u32);
                    }
                    let offset = self.layouts().weak_offset(ty);
                    let offset = offset.expect("only atoms hold such ends");
                    self.in_memory(memory, shared, address + offset, &mut open);
                }
                Contents::Weak => {
                    weak.insert(address);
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
                    if address != state::EMPTY && drop != 0 {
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
            if keeps_parts && open.len() > others {
                parts.insert(address, open[others..].iter().map(|part| part.0).collect());
            }
        }
        References { counts, links, weak, handles, parts }
    }

    /// Compares every block's count with the references to it. Returns the numbers of the
    /// ends of streams and futures that these lead to.
    pub fn check(
        &self,
        memory: &[u8],
        roots: &[(Type, Vec<u64>)],
        tasks: Option<u32>,
    ) -> Result<HashSet<u32>, String> {
        let blocks = runtime::blocks(memory, state::START)?;
        let found = self.references(memory, &blocks, roots, tasks, Vec::new(), false);
        let References { counts: expected, links, weak, .. } = found;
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
        for shared in weak {
            let atom = number(memory, shared, 4) as u32;
            if atom != 0 && !expected.contains_key(&atom) {
                *problems.entry("weak references to a freed atom".into()).or_default() += 1;
            }
        }
        report(problems).map(|()| links)
    }

    /// Lists what is in memory.
    pub fn report(
        &self,
        memory: &[u8],
        roots: &[(Type, Vec<u64>)],
        tasks: Option<u32>,
    ) -> Result<Memory, String> {
        let blocks = runtime::blocks(memory, state::START)?;
        let found = self.references(memory, &blocks, roots, tasks, Vec::new(), true);
        let used: Vec<_> = blocks.iter().filter(|b| !b.is_free() && !b.is_permanent()).collect();
        let index: HashMap<u32, usize> =
            used.iter().enumerate().map(|(index, block)| (block.address, index)).collect();
        let mut all = Memory::default();
        let mut parts = Vec::new();
        for block in &used {
            let name = self.name(block);
            let is_known = found.counts.contains_key(&block.address);
            // What nothing refers to has no known type, so take whatever looks like a reference.
            parts.push(match is_known {
                true => {
                    let parts = found.parts.get(&block.address);
                    parts.into_iter().flatten().filter_map(|at| index.get(at).copied()).collect()
                }
                false if name == weak_block().to_string() => Vec::new(),
                false => (0..runtime::capacity(memory, block.address) / 4)
                    .filter_map(|i| index.get(&(number(memory, block.address + 4 * i, 4) as u32)))
                    .copied()
                    .collect::<Vec<_>>(),
            });
            let kind = match found.handles.contains(&block.address) {
                true => &mut all.handles,
                false => &mut all.values,
            };
            let mut usages = vec![kind.entry(name).or_default()];
            usages.extend((!is_known).then_some(&mut all.lost));
            for usage in usages {
                usage.count += 1;
                usage.bytes += block.size as usize;
            }
        }
        let mut circles: BTreeMap<(bool, Vec<String>), usize> = BTreeMap::new();
        for members in crate::circles::find(&parts) {
            let in_use = members.iter().any(|i| found.counts.contains_key(&used[*i].address));
            let types: BTreeSet<_> = members.iter().map(|i| self.name(used[*i])).collect();
            *circles.entry((in_use, types.into_iter().collect())).or_default() += 1;
        }
        let circles = circles.into_iter();
        all.circles =
            circles.map(|((in_use, types), count)| Circles { types, count, in_use }).collect();
        Ok(all)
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
        let blocks = runtime::blocks(memory, state::START).expect("traps leave memory valid");
        let mut found = Vec::new();
        if let Some((address, ty)) = result {
            found.push((address, Contents::Nothing));
            self.in_memory(memory, ty, address + fiber::RESULT, &mut found);
        }
        let found = self.references(memory, &blocks, roots, tasks, found, false);
        let References { counts: expected, links, weak, .. } = found;
        for block in blocks.iter().filter(|block| !block.is_permanent()) {
            if let Some(count) = expected.get(&block.address) {
                memory[(block.address - block::TO_COUNT) as usize..][..4]
                    .copy_from_slice(&count.to_le_bytes());
            }
        }
        for shared in weak {
            if !expected.contains_key(&(number(memory, shared, 4) as u32)) {
                memory[shared as usize..][..4].fill(0);
            }
        }
        runtime::rebuild(memory, &blocks, |block| {
            !block.is_permanent() && !expected.contains_key(&block.address)
        });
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
