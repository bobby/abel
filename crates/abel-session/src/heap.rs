//! Checks and repairs reference counts from outside, by finding all references.

use crate::value::number;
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
}

pub struct Heap<'a> {
    pub state: &'a State,
    /// What each function that drops an environment expects in it, by table index.
    pub captures: &'a HashMap<u32, Vec<Type>>,
    pub tags: &'a BTreeMap<u32, String>,
}

impl Heap<'_> {
    fn layouts(&self) -> Layouts<'_> {
        Layouts::new(self.state)
    }

    /// Finds the references in a flat value.
    fn in_flat(&self, ty: &Type, bits: &[u64], found: &mut Vec<(u32, Contents)>) {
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

    /// Counts the references to each block that can be reached from some flat values.
    /// What is in a block that has been freed means nothing.
    fn references(
        &self,
        memory: &[u8],
        blocks: &[Block],
        roots: &[(Type, Vec<u64>)],
    ) -> HashMap<u32, u32> {
        let freed: HashSet<u32> =
            blocks.iter().filter(|b| b.is_free()).map(|b| b.address).collect();
        let mut open = Vec::new();
        for (ty, bits) in roots {
            self.in_flat(ty, bits, &mut open);
        }
        let mut counts = HashMap::new();
        while let Some((address, contents)) = open.pop() {
            let count = counts.entry(address).or_insert(0);
            *count += 1;
            if *count > 1 || freed.contains(&address) {
                continue;
            }
            match contents {
                Contents::Nothing => {}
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
                        let all = all.chain(self.captures[&drop].iter().cloned());
                        let ty = Type::new(Con::Tuple, all);
                        self.in_memory(memory, &ty, address, &mut open);
                    }
                }
            }
        }
        counts
    }

    /// Compares every block's count with the references to it.
    pub fn check(&self, memory: &[u8], roots: &[(Type, Vec<u64>)]) -> Result<(), String> {
        let blocks = runtime::blocks(memory, runtime::START)?;
        let expected = self.references(memory, &blocks, roots);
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
        report(problems)
    }

    fn name(&self, block: &Block) -> String {
        self.tags.get(&block.tag).cloned().unwrap_or_else(|| format!("type {}", block.tag))
    }

    /// Makes every count right and frees what nothing refers to. Code that stopped
    /// before its end leaves such blocks.
    pub fn repair(&self, memory: &mut [u8], roots: &[(Type, Vec<u64>)]) {
        let blocks = runtime::blocks(memory, runtime::START).expect("traps leave memory valid");
        let expected = self.references(memory, &blocks, roots);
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
