//! The ends of streams and futures, and the resources, that a session has.
//!
//! An adapter has them, and the session's code knows each by a number of the session. So a number
//! never means anything else after components were started again. The code calls the same
//! operations as a component's. An operation never returns at once. Until it is done it is a call
//! like those of async imports, and it is cancelled in the same way (see `adapter.rs`).

use crate::adapter::ITEMS;
use crate::calls::{Answer, Call, Expected, New, Signal};
use crate::copy::{Handle, Layout, Memory, Passed, Target, number};
use crate::host::{Host, Kind, Live, OPERATION, Running, function, typed};
use abel_compiler::wit::Import;
use abel_wit::Packages;
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicU64, Ordering};
use wasmtime::component::{TypedFunc, Val};
use wasmtime::{Result, format_err};

/// An end that the session has.
pub struct End {
    /// The group of the adapter that has it, its kind there, and its number.
    pub group: usize,
    pub source: usize,
    pub handle: u32,
    pub is_writer: bool,
    pub is_future: bool,
    /// Its number among all that there ever were.
    pub serial: u64,
    /// Whether an operation said that nothing more can come. The session can have forgotten that, if it
    /// went back.
    is_done: bool,
    /// Whether it is in something that is being written.
    is_lent: bool,
}

/// A number for an end or resource that none had before. Those of a session, unlike this, mean
/// something else once what had them is gone.
fn next_serial() -> u64 {
    static LAST: AtomicU64 = AtomicU64::new(0);
    LAST.fetch_add(1, Ordering::Relaxed)
}

/// A resource that the session has.
pub struct Resource {
    pub group: usize,
    /// Its kind there, and its number.
    kind: usize,
    handle: u32,
    pub serial: u64,
    is_lent: bool,
}

/// The operations for a kind of stream or future.
pub struct Channel {
    make: TypedFunc<(), (u64,)>,
    read: TypedFunc<ReadArgs, (u64,)>,
    write: TypedFunc<WriteArgs, (u64,)>,
    drops: [TypedFunc<(u32,), ()>; 2],
}

type ReadArgs = (u32, u32, u32, u32, u32);
type WriteArgs = (u32, Vec<u8>, u32, u32, u32, u32, u32, u32);

/// The results of operations, as the canonical ABI has them.
pub const CANCELLED: u32 = 2;
const COMPLETED: u32 = 0;
const DROPPED: u32 = 1;
/// The events for the end of an operation: those for futures are higher by 2.
const EVENT_READ: i32 = 2;
const EVENT_WRITE: i32 = 3;
/// How many bytes one read can get.
const ROOM: u32 = 1 << 16;

/// What was given to a write, and comes back if nobody takes it.
pub struct Lent {
    ids: Vec<(u32, Handle)>,
    /// How many of them belong to the first items, for each number of items.
    counts: Vec<usize>,
}

/// An operation, which isn't an import.
fn operation(is_future: bool) -> Import {
    let kind = if is_future { "future" } else { "stream" };
    Import { module: OPERATION.into(), name: kind.into(), suspends: true }
}

/// How many items an operation passed on.
fn passed_on(is_future: bool, code: u32) -> u32 {
    if is_future { u32::from(code & 15 == 0) } else { code >> 4 }
}

/// The session's memory while a result is copied to it.
struct Results<'a> {
    memory: &'a mut dyn Memory,
    /// The adapter's arenas, and how many blocks of each were copied.
    arenas: Vec<(u32, u32)>,
    freed: &'a mut Vec<(u32, u32)>,
    handles: Vec<(u32, Handle)>,
}

impl Memory for Results<'_> {
    fn data(&mut self) -> &mut [u8] {
        self.memory.data()
    }

    fn wrote(&mut self, at: u32, size: u32) {
        self.memory.wrote(at, size);
    }

    fn allocate(&mut self, size: u32, align: u32) -> Result<u32> {
        self.memory.allocate(size, align)
    }
}

impl Target for Results<'_> {
    fn handle(&mut self, at: u32, handle: Handle) {
        self.handles.push((at, handle));
    }

    fn block(&mut self, from: u32) {
        let arena = self.arenas.iter().find(|(start, end)| (*start..*end).contains(&from));
        let (start, _) = *arena.expect("blocks are in arenas");
        match self.freed.iter_mut().find(|(known, _)| *known == start) {
            Some((_, count)) => *count += 1,
            None => self.freed.push((start, 1)),
        }
    }
}

impl Host {
    /// The operations for a kind of stream or future.
    fn channel<'r>(
        &self,
        running: &'r mut Running,
        group: usize,
        source: usize,
    ) -> Result<&'r Channel> {
        let Running { live, stores, .. } = running;
        let live = live.get_mut(&group).expect("it has an end");
        if !live.channels.contains_key(&source) {
            let (store, instance) = (stores.get_mut(&live.store).unwrap(), live.instance());
            let channel = Channel {
                make: typed(store, &instance, &format!("make{source}"))?,
                read: typed(store, &instance, &format!("read{source}"))?,
                write: typed(store, &instance, &format!("write{source}"))?,
                drops: [
                    typed(store, &instance, &format!("drop-reader{source}"))?,
                    typed(store, &instance, &format!("drop-writer{source}"))?,
                ],
            };
            live.channels.insert(source, channel);
        }
        Ok(&live.channels[&source])
    }

    /// Makes both ends of a stream or future, of a kind that is in the type of an import. Returns
    /// their numbers.
    pub fn new_ends(
        &mut self,
        running: &mut Running,
        (import, index): (&Import, u32),
        packages: &Packages,
    ) -> Result<[u32; 2]> {
        let found = self.find(running, import, packages)?;
        let (group, source) = (found.group, found.called().sources[index as usize]);
        let make = self.channel(running, group, source)?.make;
        let (ends,) = self.call(running, group, (import, make), ())?;
        let reader = running.add_end((group, source), ends as u32, false);
        Ok([reader, running.add_end((group, source), (ends >> 32) as u32, true)])
    }

    /// Lets another adapter have an end. Returns its number there.
    fn move_end(&self, running: &mut Running, end: &End, to: (usize, usize)) -> Result<u32> {
        let number = running.live[&end.group].store;
        if running.live[&to.0].store != number {
            return Err(Lost::End.into());
        }
        let live = [end.group, to.0].map(|group| running.live[&group].instance());
        let store = running.store(self, number);
        let release = function(store, &live[0], &format!("release{}", end.source));
        let adopt = function(store, &live[1], &format!("adopt{}", to.1));
        let moved = self.runtime.block_on(async {
            let mut value = [Val::Bool(false)];
            release.call_async(&mut *store, &[Val::U32(end.handle)], &mut value).await?;
            let mut handle = [Val::Bool(false)];
            adopt.call_async(&mut *store, &value, &mut handle).await?;
            wasmtime::error::Ok(handle)
        });
        match moved {
            Ok([Val::U32(handle)]) => Ok(handle),
            Ok(_) => unreachable!("it returns a number"),
            Err(error) => {
                running.lose(self, number, &operation(end.is_future));
                Err(error)
            }
        }
    }

    /// Replaces the session's numbers by those of an adapter. The session no longer has what it
    /// gives away, which this returns. If one is lost, the others stay.
    pub fn give(
        &self,
        running: &mut Running,
        group: usize,
        passed: &mut Passed,
    ) -> Result<Vec<(Handle, u32)>> {
        let ids = running.ids(passed)?;
        let mut given = Vec::new();
        for (at, id, handle) in ids {
            let handle_there = match handle {
                Handle::End(source) => {
                    let end = running.ends.remove(&id).ok_or(Lost::End)?;
                    match end.group == group {
                        true => end.handle,
                        false => self.move_end(running, &end, (group, source))?,
                    }
                }
                Handle::Own(_) => running.resources.remove(&id).ok_or(Lost::Resource)?.handle,
                Handle::Borrow(_) => running.resources[&id].handle,
            };
            if !matches!(handle, Handle::Borrow(_)) {
                given.push((handle, handle_there));
            }
            passed.bytes[at as usize..][..4].copy_from_slice(&handle_there.to_le_bytes());
        }
        Ok(given)
    }

    /// Copies values that an adapter has to the session, and takes over the handles in them. `block` is
    /// another block that isn't needed any more. Returns the numbers of the handles.
    fn take(
        &self,
        running: &mut Running,
        group: usize,
        (layout, from, count): (&Layout, u32, u32),
        block: u32,
        (memory, to): (&mut dyn Memory, u32),
    ) -> Result<Vec<u32>> {
        let live = running.live.get_mut(&group).expect("it has the result");
        let Live { view, freed, .. } = live;
        let bytes = view.as_le_slice(&running.stores[&live.store]);
        let arenas = Live::arenas(bytes)?;
        let mut results = Results { memory, arenas, freed, handles: Vec::new() };
        results.block(block);
        layout.copy(bytes, from, count, &mut results, to)?;
        let handles = results.handles;
        let mut ids = Vec::new();
        for (at, handle) in handles {
            let id = running.add(group, handle, number(memory.data(), at, 4)?);
            memory.data()[at as usize..][..4].copy_from_slice(&id.to_le_bytes());
            ids.push(id);
        }
        Ok(ids)
    }

    /// Writes the result of a call, which is an address. Returns the numbers of the handles in it.
    pub fn take_result(
        &self,
        running: &mut Running,
        (group, layout): (usize, &Layout),
        answer: u64,
        to: (&mut dyn Memory, u32),
    ) -> Result<Vec<u32>> {
        self.look(running, group, (answer >> 32) as u32)?;
        let address = answer as u32;
        self.take(running, group, (layout, address, 1), address, to)
    }

    /// Drops an end. One that was lost needs nothing.
    pub fn drop_end(&self, running: &mut Running, id: u32) -> Result<()> {
        if running.ends.get(&id).is_none_or(|end| end.is_lent) {
            return Ok(());
        }
        let end = running.ends.remove(&id).unwrap();
        self.drop_handle(running, end.group, end.source, end.handle, end.is_writer)
    }

    fn drop_handle(
        &self,
        running: &mut Running,
        group: usize,
        source: usize,
        handle: u32,
        is_writer: bool,
    ) -> Result<()> {
        let is_future = running.live[&group].made.adapter.sources[source].is_future;
        let drop = self.channel(running, group, source)?.drops[usize::from(is_writer)];
        self.call(running, group, (&operation(is_future), drop), (handle,))
    }

    /// Drops a resource, unless it was lost.
    pub fn drop_resource(&self, running: &mut Running, id: u32) -> Result<()> {
        if running.resources.get(&id).is_none_or(|resource| resource.is_lent) {
            return Ok(());
        }
        let Resource { group, kind, handle, .. } = running.resources.remove(&id).unwrap();
        self.drop_own(running, group, kind, handle)
    }

    fn drop_own(
        &self,
        running: &mut Running,
        group: usize,
        kind: usize,
        handle: u32,
    ) -> Result<()> {
        let Running { live, stores, .. } = running;
        let live = live.get_mut(&group).expect("it has the resource");
        let drop = match live.drops.get(&kind) {
            Some(drop) => *drop,
            None => {
                let store = stores.get_mut(&live.store).unwrap();
                let drop = typed(store, &live.instance(), &format!("drop{kind}"))?;
                *live.drops.entry(kind).or_insert(drop)
            }
        };
        let import =
            Import { module: OPERATION.into(), name: "drop a resource".into(), suspends: false };
        self.call(running, group, (&import, drop), (handle,))
    }

    /// Drops what a call was given that never started.
    pub fn drop_given(
        &self,
        running: &mut Running,
        group: usize,
        given: &[(Handle, u32)],
    ) -> Result<()> {
        given.iter().try_for_each(|(handle, number)| match handle {
            Handle::End(source) => self.drop_handle(running, group, *source, *number, false),
            Handle::Own(kind) => self.drop_own(running, group, *kind, *number),
            Handle::Borrow(_) => Ok(()),
        })
    }

    /// Drops everything with one of some numbers.
    pub fn drop_all(&self, running: &mut Running, ids: Vec<u32>) -> Result<()> {
        ids.into_iter().try_for_each(|id| {
            self.drop_end(running, id)?;
            self.drop_resource(running, id)
        })
    }

    /// Goes on for a session that went back to when it had only these handles, and that has no tasks.
    /// Closes what is newer, and ends all calls.
    pub fn go_back(
        &self,
        running: &mut Running,
        handles: &HashMap<u32, (u64, Kind)>,
        signal: (&Signal, u64),
    ) -> Result<()> {
        // The session can have numbers of what is gone.
        running.reserve_ids();
        self.stop_operations(running, &HashSet::new(), signal)?;
        running.calls.values_mut().for_each(Call::ask_to_stop);
        running.forget(|_, _| false);
        for (id, (serial, _)) in running.handles() {
            let is_new = handles.get(&id).is_none_or(|(known, _)| *known != serial);
            let future = running.ends.get(&id).filter(|end| end.is_future);
            // What a future had was taken.
            let is_done = future.is_some_and(|end| end.is_done);
            let is_open_writer = future.is_some_and(|end| end.is_writer && !end.is_done);
            if is_new && is_open_writer {
                // It can't be dropped without a value. But its number can be one that the session has.
                let end = running.ends.remove(&id).unwrap();
                let id = running.new_id();
                running.last_id = running.last_id.max(id);
                running.ends.insert(id, end);
            } else if is_new || is_done {
                self.drop_all(running, vec![id])?;
            }
        }
        Ok(())
    }

    fn stop_operations(
        &self,
        running: &mut Running,
        waiting: &HashSet<u32>,
        signal: (&Signal, u64),
    ) -> Result<()> {
        let stopped = running.calls.iter().filter(|(id, call)| {
            matches!(call.expected, Expected::Items { .. }) && !waiting.contains(id)
        });
        for id in stopped.map(|(id, _)| *id).collect::<Vec<_>>() {
            let answer = self.cancel(running, id, signal)?;
            let call = running.calls.remove(&id).unwrap();
            self.discard(running, call, answer)?;
        }
        Ok(())
    }

    /// Drops all ends and resources except those with the given numbers, and stops all
    /// operations except those that something is waiting for.
    pub fn keep_ends(
        &self,
        running: &mut Running,
        links: &HashSet<u32>,
        waiting: &HashSet<u32>,
        signal: (&Signal, u64),
    ) -> Result<()> {
        self.stop_operations(running, waiting, signal)?;
        let ends: Vec<_> = running.unused_ends(links).collect();
        self.drop_all(running, ends)?;
        let resources: Vec<_> = running.unused_resources(links).collect();
        self.drop_all(running, resources)
    }

    fn end<'r>(&self, running: &'r Running, id: u32) -> Result<&'r End> {
        Ok(running.ends.get(&id).ok_or(Lost::End)?)
    }

    /// Starts to read up to `count` items to `to`. The operation has the number of the end.
    pub fn read(&self, running: &mut Running, id: u32, to: u32, count: u32) -> Result<()> {
        let &End { group, source, handle, is_future, is_done, .. } = self.end(running, id)?;
        if is_done {
            return running.end_at_once(id);
        }
        let size = running.live[&group].made.adapter.sources[source].size();
        let count = if is_future { 1 } else { count.min((ROOM / size.max(1)).max(1)) };
        let read = self.channel(running, group, source)?.read;
        let (freed_at, freed) = self.take_freed(running, group)?;
        let expected = Expected::Items { source, is_future, lent: None };
        let new = New { id, group, import: operation(is_future), expected, to, given: Vec::new() };
        self.spawn(running, new, read, |ticket| (ticket, handle, count, freed_at, freed))
    }

    /// Starts to write some items.
    pub fn write(
        &self,
        running: &mut Running,
        id: u32,
        (memory, from): (&[u8], u32),
        count: u32,
    ) -> Result<()> {
        let &End { group, source, handle, is_future, is_done, .. } = self.end(running, id)?;
        if is_done {
            return running.end_at_once(id);
        }
        // A future has one item, even if the array says that it holds nothing.
        let count = if is_future { 1 } else { count };
        let made = running.live[&group].made.clone();
        let (mut passed, mut counts) = (Passed::default(), Vec::new());
        if let Some(item) = &made.adapter.sources[source].item {
            let Some(size) = item.size.checked_mul(count) else {
                return Err(format_err!("these are too many items"));
            };
            passed.allocate(size, 8)?;
            if item.has_handles() {
                for i in 0..count {
                    let at = i * item.size;
                    item.copy(memory, from + at, 1, &mut passed, at)?;
                    counts.push(passed.handles.len());
                }
            } else {
                item.copy(memory, from, count, &mut passed, 0)?;
            }
        }
        let ids = running.ids(&passed)?;
        for (at, id, handle) in &ids {
            if let Handle::End(source) = *handle
                && running.ends[id].group != group
            {
                let end = running.ends.remove(id).unwrap();
                let handle = self.move_end(running, &end, (group, source))?;
                running.ends.insert(*id, End { group, source, handle, ..end });
            }
            let number = running.lend(*id, *handle, true).ok_or(Lost::End)?;
            passed.bytes[*at as usize..][..4].copy_from_slice(&number.to_le_bytes());
        }
        let lent = Lent { ids: ids.into_iter().map(|(_, id, h)| (id, h)).collect(), counts };
        let write = self.channel(running, group, source)?.write;
        let (freed_at, freed) = self.take_freed(running, group)?;
        let (bytes, at, addresses) = passed.finish();
        let expected = Expected::Items { source, is_future, lent: Some(lent) };
        let new =
            New { id, group, import: operation(is_future), expected, to: 0, given: Vec::new() };
        self.spawn(running, new, write, |ticket| {
            (ticket, bytes, at, addresses, freed_at, freed, handle, count)
        })
    }

    /// Does what is left after an operation: what was read is copied, and what nobody took is the
    /// session's again. Returns the event, its code and the numbers of new handles.
    pub fn finish(
        &self,
        running: &mut Running,
        call: &Call,
        answer: u64,
        memory: &mut dyn Memory,
    ) -> Result<([i32; 2], Vec<u32>)> {
        let Expected::Items { source, is_future, lent } = &call.expected else {
            unreachable!("it is an operation")
        };
        let kind = 2 * i32::from(*is_future);
        if let Some(Lent { ids, counts }) = lent {
            let taken = passed_on(*is_future, answer as u32) as usize;
            let taken = taken.checked_sub(1).and_then(|last| counts.get(last)).copied();
            let (taken, kept) = ids.split_at(taken.unwrap_or(0));
            for (id, _) in taken {
                running.ends.remove(id);
                running.resources.remove(id);
            }
            kept.iter().for_each(|(id, handle)| _ = running.lend(*id, *handle, false));
            running.note_end(call, answer as u32);
            return Ok(([EVENT_WRITE + kind, answer as i32], Vec::new()));
        }
        self.look(running, call.group, (answer >> 32) as u32)?;
        let live = &running.live[&call.group];
        let (address, made) = (answer as u32, live.made.clone());
        let code = number(live.view.as_le_slice(&running.stores[&live.store]), address, 4)?;
        running.note_end(call, code);
        // Items without data are only counted.
        let nothing = Layout::default();
        let item = made.adapter.sources[*source].item.as_ref();
        let count = if item.is_some() { passed_on(*is_future, code) } else { 0 };
        let items = (item.unwrap_or(&nothing), address + ITEMS, count);
        let ids = self.take(running, call.group, items, address, (memory, call.to))?;
        Ok(([EVENT_READ + kind, code as i32], ids))
    }

    /// Gives up what a call returned that nothing waits for.
    pub fn discard(
        &self,
        running: &mut Running,
        mut call: Call,
        answer: Option<Answer>,
    ) -> Result<()> {
        let Some(Answer::Value(answer)) = answer else { return Ok(()) };
        let mut nowhere = Passed::default();
        let ids = match &call.expected {
            Expected::Items { source, .. } => {
                let size = running.live[&call.group].made.adapter.sources[*source].size();
                nowhere.allocate(size.max(ROOM), 8)?;
                call.to = 0;
                self.finish(running, &call, answer, &mut nowhere)?.1
            }
            Expected::Result(found) => {
                let Some(result) = &found.called().result else { return Ok(()) };
                nowhere.allocate(result.size, 8)?;
                self.take_result(running, (call.group, result), answer, (&mut nowhere, 0))?
            }
            Expected::Input => return Ok(()),
        };
        self.drop_all(running, ids)
    }
}

impl Running {
    /// Remembers whether an end of a stream or future can't be used any more.
    fn note_end(&mut self, call: &Call, code: u32) {
        let Expected::Items { is_future, .. } = call.expected else { return };
        if let Some(end) = self.ends.get_mut(&call.id) {
            end.is_done |= code & 15 == DROPPED || (is_future && code & 15 == COMPLETED);
        }
    }

    /// Starts an operation with an end that is done. Wasmtime would stop the whole store.
    fn end_at_once(&mut self, id: u32) -> Result<()> {
        let &End { group, source, is_future, is_writer, .. } = &self.ends[&id];
        if is_future {
            return Err(Lost::End.into());
        }
        let event = [if is_writer { EVENT_WRITE } else { EVENT_READ }, DROPPED as i32];
        let (ticket, store) = (self.next_ticket(), self.live[&group].store);
        let expected = Expected::Items { source, is_future, lent: None };
        let new =
            New { id, group, import: operation(is_future), expected, to: 0, given: Vec::new() };
        self.calls.insert(id, Call::ended((ticket, store), new, Answer::Event(event)));
        Ok(())
    }

    /// What the session has, with the serial number and kind of each.
    pub fn handles(&self) -> HashMap<u32, (u64, Kind)> {
        let ends = self.ends.iter().map(|(id, end)| {
            (*id, (end.serial, if end.is_future { Kind::Future } else { Kind::Stream }))
        });
        ends.chain(self.resources.iter().map(|(id, one)| (*id, (one.serial, Kind::Resource))))
            .collect()
    }

    /// The numbers of the handles in something that is passed, with their places. Fails if one isn't
    /// there any more.
    fn ids(&self, passed: &Passed) -> Result<Vec<(u32, u32, Handle)>> {
        let find = |&(at, handle): &(u32, Handle)| {
            let id = number(&passed.bytes, at, 4)?;
            match handle {
                Handle::End(_) if self.ends.get(&id).is_none_or(|end| end.is_lent) => {
                    Err(Lost::End.into())
                }
                Handle::Own(_) | Handle::Borrow(_)
                    if self.resources.get(&id).is_none_or(|resource| resource.is_lent) =>
                {
                    Err(Lost::Resource.into())
                }
                _ => Ok((at, id, handle)),
            }
        };
        passed.handles.iter().map(find).collect()
    }

    /// Says whether something is being written. Returns its number in the adapter.
    fn lend(&mut self, id: u32, handle: Handle, is_lent: bool) -> Option<u32> {
        if let Handle::End(_) = handle {
            let end = self.ends.get_mut(&id)?;
            end.is_lent = is_lent;
            return Some(end.handle);
        }
        let resource = self.resources.get_mut(&id)?;
        resource.is_lent = is_lent;
        Some(resource.handle)
    }

    /// Gives a number to a handle of an adapter.
    pub fn add(&mut self, group: usize, handle: Handle, number: u32) -> u32 {
        match handle {
            Handle::End(source) => self.add_end((group, source), number, false),
            Handle::Own(kind) | Handle::Borrow(kind) => {
                let id = self.new_id();
                self.last_id = self.last_id.max(id);
                let serial = next_serial();
                let resource = Resource { group, kind, handle: number, serial, is_lent: false };
                self.resources.insert(id, resource);
                id
            }
        }
    }

    fn add_end(&mut self, (group, source): (usize, usize), handle: u32, is_writer: bool) -> u32 {
        let id = self.new_id();
        self.last_id = self.last_id.max(id);
        let is_future = self.live[&group].made.adapter.sources[source].is_future;
        let (serial, is_done, is_lent) = (next_serial(), false, false);
        let end = End { group, source, handle, is_writer, is_future, serial, is_done, is_lent };
        self.ends.insert(id, end);
        id
    }
}

/// Why an operation fails after the components were started again. This does no harm to them.
#[derive(Debug)]
pub enum Lost {
    End,
    Resource,
}

impl std::fmt::Display for Lost {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Lost::End => "the other end of this stream or future is gone",
            Lost::Resource => {
                "this resource is gone, because its component was started again or this is a copy"
            }
        })
    }
}

impl std::error::Error for Lost {}
