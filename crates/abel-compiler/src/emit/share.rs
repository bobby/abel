//! Leaves only one of the functions of a component that have the same code. Most are versions
//! of a generic function for types that look the same to it.

use super::{Body, Emitter, Key, OWN_GLOBALS, Trap};
use abel_syntax::Span;
use std::collections::{HashMap, HashSet};
use wasm_encoder::{Encode, Instruction as I, ValType};

/// What a function consists of, apart from which functions it refers to.
#[derive(PartialEq, Eq, Hash)]
struct Shape<'b> {
    ty: u32,
    locals: &'b [ValType],
    code: Vec<u8>,
    /// Failures must be explained in the same way.
    sites: &'b [(usize, Option<Span>, Trap)],
}

impl Emitter<'_> {
    /// Removes the functions that others can stand for. Calls, the table and `exports` refer
    /// to those then.
    pub(super) fn share(
        &mut self,
        bodies: Vec<(u32, Body)>,
        exports: &mut [(String, u32)],
    ) -> Vec<(u32, Body)> {
        // The index of the function in each slot of the table that is this module's.
        let slots: Vec<u32> = self.table.iter().map(|key| self.index[key]).collect();
        let own = self.functions.len() as u32;
        let first_slot = self.free_slot;
        // Functions that drop values keep what is left to do in two globals that nothing else
        // uses. If two of them are the same, one can do the work of both.
        let mut is_work = HashSet::new();
        for (key, index) in &self.own_globals {
            if !matches!(key, Key::Literal(..)) {
                is_work.insert(OWN_GLOBALS + index);
            }
        }
        // No global has this number.
        let own_count = 2 * self.own_globals.len() as u32;
        let work = |index: u32| {
            [0, 1].into_iter().find(|part| is_work.contains(&index.wrapping_sub(*part)))
        };
        let mut classes = Vec::with_capacity(bodies.len());
        let mut references = Vec::with_capacity(bodies.len());
        let mut shapes = HashMap::new();
        for (ty, body) in &bodies {
            let (mut code, mut used) = (Vec::new(), Vec::new());
            for instruction in &body.instructions {
                match instruction {
                    I::Call(index) if *index < own => {
                        used.push(*index);
                        I::Call(0).encode(&mut code);
                    }
                    I::ReturnCall(index) if *index < own => {
                        used.push(*index);
                        I::ReturnCall(0).encode(&mut code);
                    }
                    I::RefFunc(slot) => {
                        // Those that follow it belong to the same value.
                        let start = (slot - first_slot) as usize;
                        let count = self.runs[&start];
                        used.extend(&slots[start..start + count]);
                        I::RefFunc(count as u32).encode(&mut code);
                    }
                    I::GlobalGet(index) if let Some(part) = work(*index) => {
                        I::GlobalGet(OWN_GLOBALS + own_count + part).encode(&mut code);
                    }
                    I::GlobalSet(index) if let Some(part) = work(*index) => {
                        I::GlobalSet(OWN_GLOBALS + own_count + part).encode(&mut code);
                    }
                    // A call of an import isn't one of the first function.
                    I::Call(_) | I::ReturnCall(_) => {
                        I::Unreachable.encode(&mut code);
                        instruction.encode(&mut code);
                    }
                    other => other.encode(&mut code),
                }
            }
            let shape = Shape { ty: *ty, locals: &body.locals, code, sites: &body.sites };
            let next = shapes.len();
            classes.push(*shapes.entry(shape).or_insert(next));
            references.push(used);
        }
        // Assume that all with the same shape are the same, until what they refer to differs.
        let mut count = shapes.len();
        loop {
            let mut known = HashMap::new();
            let refined: Vec<usize> = (classes.iter().zip(&references))
                .map(|(class, used)| {
                    let used: Vec<_> = used.iter().map(|index| classes[*index as usize]).collect();
                    let next = known.len();
                    *known.entry((*class, used)).or_insert(next)
                })
                .collect();
            let is_done = known.len() == count;
            count = known.len();
            classes = refined;
            if is_done {
                break;
            }
        }
        // Classes are numbered in the order of their first functions. Calls of functions with small
        // numbers are shorter, so those that are called from most places come first.
        let mut calls = vec![0; count];
        let mut is_known = vec![false; count];
        for (class, (_, body)) in classes.iter().zip(&bodies) {
            if std::mem::replace(&mut is_known[*class], true) {
                continue;
            }
            for instruction in &body.instructions {
                if let I::Call(index) | I::ReturnCall(index) = instruction
                    && *index < own
                {
                    calls[classes[*index as usize]] += 1;
                }
            }
        }
        let mut order: Vec<usize> = (0..count).collect();
        order.sort_by_key(|class| std::cmp::Reverse(calls[*class]));
        let mut numbers = vec![0; count];
        order.iter().enumerate().for_each(|(number, class)| numbers[*class] = number);
        classes.iter_mut().for_each(|class| *class = numbers[*class]);
        let new = |index: u32| classes[index as usize] as u32;
        let mut table = Vec::new();
        let mut filled: Vec<u32> = Vec::new();
        let mut slot_of: HashMap<usize, u32> = HashMap::new();
        // The longest come first, since others can be a part of them.
        let mut runs: Vec<_> = self.runs.iter().map(|(start, count)| (*start, *count)).collect();
        runs.sort_by_key(|(start, count)| (std::cmp::Reverse(*count), *start));
        for (start, count) in runs {
            let run: Vec<u32> = slots[start..start + count].iter().map(|f| new(*f)).collect();
            let found = filled.windows(count).position(|slots| slots == run);
            let index = found.unwrap_or(filled.len());
            if found.is_none() {
                filled.extend(run);
                table.extend_from_slice(&self.table[start..start + count]);
            }
            slot_of.insert(start, first_slot + index as u32);
        }
        let mut kept: Vec<Option<_>> = (0..count).map(|_| None).collect();
        for (index, (ty, mut body)) in bodies.into_iter().enumerate() {
            if kept[classes[index]].is_some() {
                continue;
            }
            for instruction in &mut body.instructions {
                match instruction {
                    I::Call(index) | I::ReturnCall(index) if *index < own => *index = new(*index),
                    I::RefFunc(slot) => *slot = slot_of[&((*slot - first_slot) as usize)],
                    _ => {}
                }
            }
            kept[classes[index]] = Some(((ty, body), self.functions[index].clone()));
        }
        for (_, index) in exports {
            *index = new(*index);
        }
        for index in self.index.values_mut() {
            *index = classes[*index as usize] as u32;
        }
        let (kept, functions) = kept.into_iter().flatten().unzip();
        self.functions = functions;
        self.table = table;
        kept
    }
}
