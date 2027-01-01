//! Turns typed code into core WebAssembly modules.
//!
//! A component's module calls functions directly and keeps values in its own globals.
//! A session's module calls every definition through the shared table, so that a
//! definition can be replaced, and imports globals that outlive the module.
//!
//! Small integers are kept in an `i32`, sign- or zero-extended to match their type.
//! See `layout` for how other values are represented.

mod data;
mod scalar;
mod share;
mod suspend;
mod tidy;
mod wit;

use crate::ir::{Callee, Code, Expr, ExprKind, LoopId, Use};
use crate::layout::Layouts;
use crate::lower::Lowering;
use crate::op::{Op, Unable};
use crate::runtime::{self, Runtime};
use crate::state::{DefKind, State};
use crate::types::{Prim, Signature, Type};
use crate::wit::Import;
use crate::{DefId, LocalId, Unit};
use abel_syntax::Span;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;
use wasm_encoder::{
    BlockType, CodeSection, ConstExpr, DataCountSection, DataSection, ElementSection, Elements,
    EntityType, ExportKind, ExportSection, Function, FunctionSection, GlobalSection, GlobalType,
    ImportSection, Instruction as I, Module, NameMap, NameSection, RefType, TableSection,
    TableType, TypeSection, ValType,
};

/// Why code emitted by the compiler traps.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Trap {
    Overflow,
    DivideByZero,
    /// A conversion whose result doesn't fit.
    Conversion(Prim),
    ShiftAmount,
    /// A position that an array or string doesn't have.
    Index,
    /// The last item of a collection that has none.
    NoItems,
    /// An argument that can't be zero, or less.
    Argument,
    /// A position between the bytes of a character.
    InsideCharacter,
    OutOfMemory,
    /// An atom whose value is taken out.
    Atom,
    /// `assert` found something false.
    Assert,
    Unable(Unable),
    /// Something that this call of a library function does.
    Inside,
    /// A checked build used memory after freeing it.
    UseAfterFree,
    /// The function no longer type-checks.
    Broken(DefId),
    /// The function has to wait where nothing can, as in a macro.
    Suspends(DefId),
}

/// An instruction that can trap, and the source it came from.
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub struct Site {
    pub function: u32,
    /// The first and last instruction that the trap can be attributed to, in bytes from
    /// the start of the function's body. An engine may blame the branch that leads to
    /// the trap.
    pub offsets: (u32, u32),
    /// `None` for code that every use of an operation shares.
    pub span: Option<Span>,
    pub trap: Trap,
}

/// A function of a module, to explain the module's size.
#[derive(Clone, Debug)]
pub struct Part {
    /// The namespace that its code comes from, or `None` if the compiler made it.
    pub namespace: Option<String>,
    /// The definition that it is part of, or what it does.
    pub origin: String,
    /// Its name, with its types if they say which version of a function it is.
    pub name: String,
    /// Bytes of its code.
    pub size: usize,
}

#[derive(Debug, Default)]
pub struct Output {
    pub wasm: Vec<u8>,
    /// The module's functions, unless it is for a session.
    pub parts: Vec<Part>,
    pub sites: Vec<Site>,
    /// Where a component's memory starts to be used for blocks.
    pub heap_start: u32,
    /// Names for the type tags in the headers of allocated blocks.
    pub tags: BTreeMap<u32, String>,
    /// What blocks hold that refer to a function in the table which drops them.
    pub holders: Vec<(u32, Holder)>,
    /// The functions in the table that put back what `with-redefs` replaced.
    pub restores: Vec<u32>,
    /// Slots of a session's table that the module fills, in addition to those of
    /// functions.
    pub slots: u32,
    /// The imported functions, in order.
    pub imports: Vec<Import>,
    /// Whether it has maps, sets or other hashes.
    pub hashes: bool,
    /// The types of the values that are initialized in turn.
    pub steps: Vec<(DefId, Type)>,
    /// The session globals whose values `init` must be given to drop, if values are
    /// initialized in turn.
    pub old: Vec<String>,
}

/// What a function in the table that drops a block finds there.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Holder {
    /// The environment of a function, with what follows its first word.
    Environment(Vec<Type>),
    /// The arguments of a call that hasn't started, or what one borrows, with their offset.
    Arguments(Type, u32),
    /// The frame of a function that waits: for each place, where values are.
    Frame(Vec<(u32, Vec<(u32, Type)>)>),
    /// The frame of `Op::Finally`.
    Finally,
}

/// Where the arguments of `Holder::Arguments` are.
const ARGUMENTS: u32 = runtime::layout::leaf::ARGS;

/// The module of a session's functions for streams and futures. `new` is followed by the name
/// of what it makes. The others get the number of an end and, except for those that only
/// drop it, where the items are and how many.
pub const CHANNEL: &str = "channel";
/// The same for what replaces the standard streams in a session, by the names of
/// `Standard::name`.
pub const STANDARD: &str = "standard";
/// The one there that drops a resource, given its number.
pub const DROP_RESOURCE: &str = "drop-resource";

/// The function that puts back what `with-redefs` replaced.
pub const RESTORE: &str = "with-redefs-end";

/// Choices for testing.
#[derive(Clone, Copy, Debug, Default)]
pub struct Options {
    /// Overwrites freed memory, and traps when it is used.
    pub checked: bool,
    /// A mistake to make, which the checks must find.
    pub fault: Option<Fault>,
    /// Names the functions in the module, as in sessions and checked builds.
    pub names: bool,
    /// Leaves out what only saves work: borrowing, taking parts and copies for known functions.
    pub naive: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// Values that are no longer needed aren't dropped.
    Leak,
    /// They are dropped twice.
    DropTwice,
}

fn val_type(prim: Prim) -> Option<ValType> {
    Some(match prim {
        Prim::S64 | Prim::U64 => ValType::I64,
        Prim::F32 => ValType::F32,
        Prim::F64 => ValType::F64,
        Prim::Unit => return None,
        _ => ValType::I32,
    })
}

/// The export of a session module that initializes values.
pub const INIT: &str = "init";
/// The export of a macro's module that expands it.
pub const MACRO: &str = "macro";
/// The canonical ABI's allocation function.
pub const REALLOC: &str = "cabi_realloc";
/// The export of a session module that evaluates an expression.
pub const EVAL: &str = "eval";
/// The export of a session module that drops the result of `eval`, if that is needed.
pub const RELEASE: &str = "release";
/// The export of a session module that hands over the result of `eval` if that can wait.
pub const FINISH: &str = "finish";
/// The functions that the host of a session uses to run tasks. See `runtime.wat`.
pub const TASKS: [&str; 5] =
    ["fiber_deliver", "fiber_proceed", "fiber_interrupt", "fiber_lost", "fiber_bury"];
/// How the exports start that initialize each value in turn, if one of them can wait. Such
/// a value also has an export to keep it once it is there.
pub const INIT_ONE: &str = "init-";
pub const KEEP_ONE: &str = "keep-";
/// How the names of exported globals start that must be zero when no code is running.
/// A trap can leave them in another state.
pub const RESET: &str = "reset-";
/// The module name of what a session's modules share.
pub const SESSION: &str = "session";
pub const TABLE: &str = "table";
pub const MEMORY: &str = "memory";

/// The import name of a session global, which holds one flat part of a value.
pub fn global_name(global: u32, part: usize) -> String {
    format!("global-{global}-{part}")
}

/// The function of WASI that gives a component the key for its hashes. A module imports it if it
/// can and needs hashes. Otherwise the key is always the same.
pub fn hash_seed() -> Import {
    Import {
        module: "wasi:random/insecure-seed@0.3.0".into(),
        name: "get-insecure-seed".into(),
        suspends: false,
    }
}

fn program<'a>(state: &'a State, exports: &[(String, DefId)], options: Options) -> Lowering<'a> {
    let exports: Vec<_> = exports.iter().map(|(_, id)| *id).collect();
    Lowering::program(state, &exports, options.naive)
}

/// Emits a module that exports `exports` and contains only what they use. It can import what
/// `imports` has.
pub fn component(
    state: &State,
    exports: &[(String, DefId)],
    imports: &[Import],
    options: Options,
) -> Output {
    let mut emitter = Emitter::new(state, false, options);
    emitter.lowering = program(state, exports, options);
    emitter.find_channels(exports, imports);
    emitter.find_replacements(exports);
    emitter.find_weak(exports.iter().map(|(_, id)| *id));
    emitter.has_seed = imports.contains(&hash_seed());
    let mut exports: Vec<_> =
        exports.iter().flat_map(|(name, id)| emitter.export(name, *id)).collect();
    exports.extend(emitter.destructors());
    emitter.finish(exports, &[], &[])
}

/// Emits a session's module that exports `cabi_realloc`, for the host to make values, and
/// the functions for running tasks.
pub fn support(options: Options) -> Vec<u8> {
    let state = State::default();
    let mut emitter = Emitter::new(&state, true, options);
    let names = [REALLOC].into_iter().chain(TASKS);
    let exports = names.map(|name| (name.to_owned(), emitter.runtime_function(name))).collect();
    emitter.finish(exports, &[], &[]).wasm
}

/// Emits a module that exports a macro as `MACRO`, and an allocator for its arguments.
pub fn macro_module(state: &State, id: DefId) -> Output {
    let mut emitter = Emitter::new(state, false, Options::default());
    emitter.lowering = Lowering::program(state, &[id], false);
    emitter.find_weak([id].into_iter());
    emitter.uses_realloc = true;
    emitter.direct = true;
    let function = emitter.function(Key::Def(id, 0));
    emitter.finish(vec![(MACRO.to_owned(), function)], &[], &[])
}

/// Like `component`, but for a host that uses the module directly, for testing. For an
/// export `f` whose result must be dropped, it adds `release-f` to do that.
pub fn module(state: &State, exports: &[(String, DefId)], options: Options) -> Output {
    let mut emitter = Emitter::new(state, false, options);
    emitter.lowering = program(state, exports, options);
    emitter.find_replacements(exports);
    emitter.find_weak(exports.iter().map(|(_, id)| *id));
    let mut all = Vec::new();
    for (name, id) in exports {
        let key = if emitter.suspends(*id) { Key::Run(*id) } else { Key::Def(*id, 0) };
        all.push((name.clone(), emitter.function(key)));
        let ret = &state.signature(*id).ret;
        if emitter.layouts().is_counted(ret) {
            let release = emitter.function(Key::Release(ret.clone()));
            all.push((format!("{RELEASE}-{name}"), release));
        }
    }
    emitter.finish(all, &[], &[])
}

/// Emits a module that applies one evaluation to a session. Its name appears in
/// backtraces. `free_slot` is the first slot of the table that isn't in use.
pub fn session(state: &State, unit: &Unit, name: &str, free_slot: u32, options: Options) -> Output {
    let mut emitter = Emitter::new(state, true, options);
    emitter.name = name.to_owned();
    let is_installed = |id: &DefId| state.installed.contains(id);
    emitter.replacements = state.replacements.values().copied().filter(is_installed).collect();
    emitter.free_slot = free_slot;
    let mut slots = Vec::new();
    // A function can be listed twice if it was compiled and then broke.
    for id in unit.functions.iter().copied().collect::<BTreeSet<_>>() {
        let Some(DefKind::Function { slot, .. }) = &state.def(id).kind else { continue };
        let key = match state.def(id).broken {
            Some(_) => Key::Broken(id),
            None => Key::Def(id, 0),
        };
        slots.push((*slot, emitter.function(key)));
    }
    let mut exports = Vec::new();
    if let Some((ty, code)) = &unit.entry {
        emitter.lowering.entry = Some(code.clone());
        if code.functions[0].suspends {
            exports.push((EVAL.to_owned(), emitter.function(Key::StartOne(None))));
            exports.push((FINISH.to_owned(), emitter.function(Key::FinishOne(None))));
        } else {
            exports.push((EVAL.to_owned(), emitter.function(Key::Entry(0))));
        }
        if emitter.layouts().is_counted(ty) {
            let release = emitter.function(Key::Release(ty.clone()));
            exports.push((RELEASE.to_owned(), release));
        }
    }
    emitter.replaced = unit.replaced.clone();
    emitter.finish(exports, &slots, &unit.values)
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum Key {
    /// A definition's code, and an index into its functions.
    Def(DefId, usize),
    Broken(DefId),
    /// The expression being evaluated.
    Entry(usize),
    Init,
    /// Initializes one value.
    InitOne(DefId),
    /// Starts computing a value, or the expression being evaluated, which can wait.
    StartOne(Option<DefId>),
    /// Takes the result of that: keeps the value, or returns it.
    FinishOne(Option<DefId>),
    /// Drops values of these types.
    DropAll(Vec<Type>),
    /// Whether `a * b`, whose low bits are `r`, overflowed.
    MulOverflows {
        signed: bool,
    },
    /// A function of the memory runtime.
    Runtime(Runtime),
    /// Reads a variant from memory, given its address.
    Load(Type),
    /// Writes a variant to memory, given an address and the value.
    Store(Type),
    /// Add or give up the references of a variant.
    Retain(Type),
    Drop(Type),
    /// Gives up the references of any value, for the host.
    Release(Type),
    /// Moves a value to a new block and returns its address.
    Box(Type),
    /// Gives up a reference to a block that holds a value.
    DropBox(Type),
    /// Takes the value out of a box, which is freed if nothing else refers to it.
    OpenBox(Type),
    /// Gives up a reference to a function's environment.
    DropEnv,
    /// Frees an environment with these types of values.
    DropCaptures(Vec<Type>),
    /// Frees the one of `Op::OnDrop` and calls the function that it holds.
    DropGuard(Type),
    DropArray(Type),
    /// Adds references for all items of an array, given its address and count.
    RetainItems(Type),
    /// Adds an item to an array.
    Conj(Type),
    /// Adds the items of an array to another.
    Append(Type),
    /// Returns an array with the same items that nothing else refers to.
    Unique(Type),
    /// Whether two values are equal, and with `true`, whether they are the same key.
    Equal(Type, bool),
    /// Whether two arrays of a map's entries are equal, in any order if so told.
    EqualEntries(Type, bool),
    /// Adds a value to a hash.
    Hash(Type),
    /// A function that can be called through a value: a local function of a definition
    /// or of the entry, or a definition itself. Whether it is called as one that may suspend.
    Wrapper(Option<DefId>, Option<usize>, bool),
    /// A definition as the canonical ABI calls it.
    Export(DefId),
    /// Starts an async export.
    Start(DefId),
    /// Returns the result of an async export.
    Done(DefId),
    /// Calls a function that may suspend from code that can't.
    Run(DefId),
    /// Enters a function again that waited, given its frame.
    Resume(Option<DefId>, usize),
    /// Drops what such a frame holds, and the frame.
    Cancel(Option<DefId>, usize),
    /// Drops the arguments of a call of an import, given its frame.
    DropArgs(Type, Arc<[bool]>),
    /// Drops the resources that such a call borrowed, which are at an offset.
    DropLent(Type, u32),
    TakeResult(Type),
    /// Gives up a reference to a resource.
    DropResource(Type),
    /// Converts the streams, futures and resources in a value, given its address.
    Convert(Type, wit::Convert),
    /// Drops the result of such a call, which nobody will read.
    DropResult(Type),
    /// Drops a result of this type that was returned in memory.
    PostReturn(Type),
    /// Returns the address of a string, by index. Whether it is made only once.
    Literal(usize, bool),
}

/// Indices of a module's own globals start here until the number of the others, which
/// come first, is known.
const OWN_GLOBALS: u32 = 1 << 24;
/// The same for imported functions, which come before the module's own.
const IMPORTED: u32 = 1 << 24;
/// The same for globals with old values, which come between the two.
const OLD_GLOBALS: u32 = 1 << 23;

/// The function that is called once a component's imports are there.
const INITIALIZE: &str = "_initialize";

/// How many globals a helper function needs.
fn own_count(key: &Key) -> u32 {
    if matches!(key, Key::Literal(..)) { 1 } else { 2 }
}

struct Emitter<'a> {
    state: &'a State,
    /// Whether something can make weak references, which any code in a session can.
    weak: bool,
    session: bool,
    /// Whether `hash_seed` can be imported.
    has_seed: bool,
    /// Whether functions are called as if nothing suspended, and async imports trap. Macros
    /// are compiled this way, since nothing can wait while code is being compiled.
    direct: bool,
    name: String,
    lowering: Lowering<'a>,
    types: Vec<(Vec<ValType>, Vec<ValType>)>,
    functions: Vec<Key>,
    /// Imported functions with their types.
    imports: Vec<(Import, u32)>,
    /// Whether other components pass data that must be allocated here.
    uses_realloc: bool,
    index: HashMap<Key, u32>,
    /// Values in use, with the index of the first global of each.
    globals: Vec<(DefId, u32)>,
    global_count: u32,
    /// Parts of values that were replaced: the session's global, the part and its type.
    old_globals: Vec<(u32, usize, ValType)>,
    /// What other globals are for, and their indices.
    own_globals: Vec<(Key, u32)>,
    options: Options,
    tags: BTreeMap<u32, String>,
    /// Functions in the table, apart from those of a session's definitions.
    table: Vec<Key>,
    /// Where functions start that something refers to, and how many that follow each other.
    runs: BTreeMap<usize, usize>,
    uses_table: bool,
    free_slot: u32,
    uses_memory: bool,
    /// Strings that a session's module makes when they are needed.
    literals: Vec<Box<str>>,
    /// Strings in a component's memory, with their addresses, and that memory.
    strings: Vec<(Box<str>, u32)>,
    data: Vec<u8>,
    /// Globals of a session whose values must be dropped, with their types.
    replaced: Vec<(u32, Type)>,
    /// The values that hold replacements of imports and can be something else than `none`.
    replacements: BTreeSet<DefId>,
    /// The names of the async exports.
    lifted: HashMap<DefId, String>,
    /// For the items of streams or, if the first part is true, futures: the module and name of
    /// a function that has one, and which of its streams and futures it is.
    channels: HashMap<(bool, Type), (String, String, u32)>,
    old: Vec<String>,
    steps: Vec<(DefId, Type)>,
}

/// A function body under construction.
struct Body {
    /// Definition the code came from, or `None` for the entry.
    owner: Option<DefId>,
    /// Whether it came from the library.
    is_library: bool,
    /// Whether its locals are put in order at the end, so that each can be used for one thing.
    is_tidied: bool,
    /// Set for a function that may suspend.
    waiting: Option<suspend::Waiting>,
    params: u32,
    locals: Vec<ValType>,
    free: Vec<(ValType, u32)>,
    names: HashMap<LocalId, data::Slots>,
    types: HashMap<LocalId, Type>,
    /// Locals to free after the current operation.
    owned_temps: data::Slots,
    instructions: Vec<I<'static>>,
    sites: Vec<(usize, Option<Span>, Trap)>,
    /// Blocks around the current instruction.
    depth: u32,
    loops: HashMap<LoopId, u32>,
}

impl<'a> Emitter<'a> {
    /// Whether functions are made shorter at the end. That takes time that a session doesn't have.
    fn tidies(&self) -> bool {
        !self.session && !self.options.naive
    }

    fn new(state: &'a State, session: bool, options: Options) -> Self {
        Self {
            state,
            has_seed: false,
            weak: session,
            session,
            direct: false,
            name: String::new(),
            lowering: Lowering::session(state, options.naive),
            types: Vec::new(),
            functions: Vec::new(),
            imports: Vec::new(),
            uses_realloc: false,
            index: HashMap::new(),
            globals: Vec::new(),
            global_count: 0,
            old_globals: Vec::new(),
            own_globals: Vec::new(),
            options,
            tags: runtime::TAGS.map(|(tag, name)| (tag, name.to_owned())).into(),
            table: Vec::new(),
            runs: BTreeMap::new(),
            uses_table: session,
            free_slot: 1,
            uses_memory: false,
            literals: Vec::new(),
            strings: Vec::new(),
            data: Vec::new(),
            replaced: Vec::new(),
            replacements: BTreeSet::new(),
            lifted: HashMap::new(),
            channels: HashMap::new(),
            old: Vec::new(),
            steps: Vec::new(),
        }
    }

    /// Finds out which imports the code of a component can replace.
    fn find_replacements(&mut self, exports: &[(String, DefId)]) {
        let used = exports.iter().flat_map(|(_, id)| self.state.reachable(*id));
        self.replacements = used.filter(|id| self.state.replaced_import(*id).is_some()).collect();
    }

    fn hashes(&self) -> bool {
        self.index.contains_key(&Key::Runtime(Runtime::named("sip")))
    }

    fn layouts(&self) -> Layouts<'a> {
        Layouts { state: self.state, weak: self.weak }
    }

    /// Finds out whether a component makes weak references. Atoms are smaller if it doesn't.
    fn find_weak(&mut self, roots: impl Iterator<Item = DefId>) {
        let weak = self.state.core_def("weak");
        let mut used = roots.flat_map(|id| self.state.reachable(id));
        self.weak = used.any(|id| Some(self.state.origin(id)) == weak);
    }

    fn flat(&self, ty: &Type) -> Vec<ValType> {
        self.layouts().flat(ty)
    }

    /// Starts a function, returning its type as well.
    fn new_function(&mut self, params: Vec<ValType>, results: Vec<ValType>) -> (u32, Body) {
        let mut body = Body::new(None, self.tidies());
        body.params = params.len() as u32;
        (self.type_index(params, results), body)
    }

    /// Whether blocks say what type they are for, which only sessions and tests ask.
    fn keeps_tags(&self) -> bool {
        self.session || self.options.checked
    }

    fn runtime_function(&mut self, name: &str) -> u32 {
        self.uses_memory = true;
        let name = match name {
            "alloc" if self.keeps_tags() => "tagged_alloc",
            "fiber_stop" if self.lowering.binds(None) => "fiber_stop_bound",
            _ => name,
        };
        self.function(Key::Runtime(Runtime::named(name)))
    }

    fn imported_function(&mut self, import: &Import, ty: u32) -> u32 {
        let index = self.imports.iter().position(|(known, _)| known == import);
        IMPORTED
            + index.unwrap_or_else(|| {
                self.imports.push((import.clone(), ty));
                self.imports.len() - 1
            }) as u32
    }

    /// Puts a function in the table, returning an instruction that pushes its index.
    fn table_slot(&mut self, key: Key) -> I<'static> {
        self.table_slots(vec![key])
    }

    /// Puts functions in the table one after another, returning an instruction that pushes the
    /// index of the first.
    fn table_slots(&mut self, keys: Vec<Key>) -> I<'static> {
        keys.iter().for_each(|key| _ = self.function(key.clone()));
        let index = self.table.windows(keys.len()).position(|slots| slots == keys);
        let index = index.unwrap_or(self.table.len());
        if index == self.table.len() {
            self.table.extend_from_slice(&keys);
        }
        let run = self.runs.entry(index).or_default();
        *run = keys.len().max(*run);
        self.uses_table = true;
        // This becomes a constant when it is encoded.
        I::RefFunc(self.free_slot + index as u32)
    }

    /// The first global that belongs to a helper function.
    fn module_global(&mut self, key: Key) -> u32 {
        if let Some((_, index)) = self.own_globals.iter().find(|(k, _)| *k == key) {
            return OWN_GLOBALS + index;
        }
        let next = self.own_globals.last().map_or(0, |(key, index)| index + own_count(key));
        self.own_globals.push((key, next));
        OWN_GLOBALS + next
    }

    /// The index of a function, adding it to the module if it is new.
    fn function(&mut self, key: Key) -> u32 {
        *self.index.entry(key).or_insert_with_key(|key| {
            self.functions.push(key.clone());
            self.functions.len() as u32 - 1
        })
    }

    fn type_index(&mut self, params: Vec<ValType>, results: Vec<ValType>) -> u32 {
        let ty = (params, results);
        let found = self.types.iter().position(|t| *t == ty).unwrap_or_else(|| {
            self.types.push(ty);
            self.types.len() - 1
        });
        found as u32
    }

    fn signature_index(&mut self, signature: &Signature) -> u32 {
        let params = signature.params.iter().flat_map(|ty| self.flat(ty)).collect();
        let results = self.flat(&signature.ret);
        self.type_index(params, results)
    }

    fn block_type(&mut self, ty: &Type) -> BlockType {
        match self.flat(ty)[..] {
            [] => BlockType::Empty,
            [one] => BlockType::Result(one),
            ref all => {
                let all = all.to_vec();
                BlockType::FunctionType(self.type_index(Vec::new(), all))
            }
        }
    }

    /// The parts of a value definition.
    fn global(&mut self, id: DefId) -> data::Slots {
        let flat = self.flat(self.type_of(id));
        let found = self.globals.iter().find(|(known, _)| *known == id).map(|(_, first)| *first);
        let first = found.unwrap_or_else(|| {
            let first = self.global_count;
            self.globals.push((id, first));
            self.global_count += flat.len() as u32;
            first
        });
        flat.into_iter().zip(first..).map(|(ty, i)| (I::GlobalGet(i), ty)).collect()
    }

    /// The initial values of a component's globals that need no code to initialize.
    fn constant(&mut self, id: DefId) -> Option<Vec<ConstExpr>> {
        let code = self.lowering.code(Some(id));
        let body = &code.functions[0].body;
        if let ExprKind::String(text) = &body.kind {
            self.uses_memory = true;
            let address = match text.is_empty() {
                true => runtime::layout::state::EMPTY,
                false => self.static_string(text),
            };
            let parts = [address, text.len() as u32];
            return Some(parts.map(|part| ConstExpr::i32_const(part as i32)).to_vec());
        }
        if let ExprKind::Unit = &body.kind {
            return Some(Vec::new());
        }
        constant(body).map(|value| vec![value])
    }

    fn finish(
        mut self,
        mut exports: Vec<(String, u32)>,
        slots: &[(u32, u32)],
        values: &[DefId],
    ) -> Output {
        for id in values {
            self.global(*id);
        }
        let mut bodies: Vec<(u32, Body)> = Vec::new();
        let mut seen_globals = 0;
        // Compiling a function can add others, and so can initializing a value.
        loop {
            self.compile(&mut bodies);
            if self.session || seen_globals == self.globals.len() {
                break;
            }
            let (id, _) = self.globals[seen_globals];
            seen_globals += 1;
            if self.constant(id).is_none() {
                self.function(Key::Def(id, 0));
            }
        }
        let mut init: Vec<DefId> = match self.session {
            true => values.to_vec(),
            false => {
                let all: Vec<_> = self.globals.iter().map(|(id, _)| *id).collect();
                all.into_iter().filter(|id| self.constant(*id).is_none()).collect()
            }
        };
        init.sort_by_key(|id| match self.state.def(*id).kind {
            Some(DefKind::Value { order, .. }) => order,
            _ => unreachable!(),
        });
        let replaced = std::mem::take(&mut self.replaced);
        let counted = |(_, ty): &&(u32, Type)| self.layouts().is_counted(ty);
        let replaced: Vec<_> = replaced.iter().filter(counted).cloned().collect();
        if init.iter().any(|id| self.suspends(*id)) {
            // The host runs the steps, since it has to wait between some of them.
            for (step, id) in init.iter().enumerate() {
                self.steps.push((*id, self.type_of(*id).clone()));
                let first = match self.suspends(*id) {
                    true => {
                        let keep = self.function(Key::FinishOne(Some(*id)));
                        exports.push((format!("{KEEP_ONE}{step}"), keep));
                        Key::StartOne(Some(*id))
                    }
                    false => Key::InitOne(*id),
                };
                exports.push((format!("{INIT_ONE}{step}"), self.function(first)));
            }
            for (global, ty) in &replaced {
                let parts = 0..self.flat(ty).len();
                self.old.extend(parts.map(|part| global_name(*global, part)));
            }
            let types = replaced.into_iter().map(|(_, ty)| ty).collect();
            exports.push((INIT.to_owned(), self.function(Key::DropAll(types))));
            self.compile(&mut bodies);
        } else if !init.is_empty() || !replaced.is_empty() {
            let index = self.function(Key::Init);
            let (ty, mut body) = self.new_function(Vec::new(), Vec::new());
            // Old values are dropped only once nothing can go wrong, so that they can
            // be restored.
            let mut old = Vec::new();
            for (global, ty) in &replaced {
                let flat = self.flat(ty);
                for (part, ty) in flat.iter().enumerate() {
                    let index = self.imported_global(*global, part, *ty);
                    body.push(I::GlobalGet(index));
                }
                old.push(body.pop(&flat));
            }
            for id in init {
                self.initialize(&mut body, id);
            }
            for (slots, (_, ty)) in old.iter().zip(&replaced) {
                self.drop(&mut body, slots, ty);
            }
            bodies.push((ty, body));
            // In a session, the initializers themselves are compiled only now.
            self.compile(&mut bodies);
            exports.push((if self.session { INIT } else { INITIALIZE }.to_owned(), index));
        }
        if self.has_seed && self.hashes() {
            // The key must be there before the first value.
            let ty = self.type_index(vec![ValType::I32], Vec::new());
            let import = self.imported_function(&hash_seed(), ty);
            let key = [I::I32Const(runtime::layout::state::HASH_KEY as i32), I::Call(import)];
            match self.index.get(&Key::Init) {
                Some(index) => bodies[*index as usize].1.prepend(&key),
                None => {
                    let index = self.function(Key::Init);
                    let (ty, mut body) = self.new_function(Vec::new(), Vec::new());
                    body.extend(key);
                    bodies.push((ty, body));
                    exports.push((INITIALIZE.to_owned(), index));
                }
            }
        }
        if self.uses_realloc && !self.session {
            exports.push((REALLOC.to_owned(), self.runtime_function(REALLOC)));
            self.compile(&mut bodies);
        }
        self.assemble(bodies, exports, slots)
    }

    /// Computes a value and keeps it.
    fn initialize(&mut self, body: &mut Body, id: DefId) {
        let function = self.function(Key::Def(id, 0));
        body.push(I::Call(function));
        self.set_global(body, id);
    }

    /// Moves the value on the stack to where a definition has it.
    fn set_global(&mut self, body: &mut Body, id: DefId) {
        for (get, _) in self.global(id).into_iter().rev() {
            let I::GlobalGet(global) = get else { unreachable!() };
            body.push(I::GlobalSet(global));
        }
    }

    /// Compiles the functions that were added and what those add.
    fn compile(&mut self, bodies: &mut Vec<(u32, Body)>) {
        while bodies.len() < self.functions.len() {
            let key = self.functions[bodies.len()].clone();
            let body = self.body(key);
            bodies.push(body);
        }
    }

    /// The index of a session's global that holds part of a value that was replaced.
    fn imported_global(&mut self, global: u32, part: usize, ty: ValType) -> u32 {
        for (id, first) in &self.globals {
            if matches!(self.state.def(*id).kind, Some(DefKind::Value { global: g, .. }) if g == global)
            {
                return first + part as u32;
            }
        }
        let known = self.old_globals.iter().position(|g| (g.0, g.1) == (global, part));
        let index = known.unwrap_or_else(|| {
            self.old_globals.push((global, part, ty));
            self.old_globals.len() - 1
        });
        OLD_GLOBALS + index as u32
    }

    fn type_of(&self, id: DefId) -> &'a Type {
        self.state.value_type(id)
    }

    fn assemble(
        mut self,
        mut bodies: Vec<(u32, Body)>,
        mut exports: Vec<(String, u32)>,
        slots: &[(u32, u32)],
    ) -> Output {
        if self.tidies() {
            for (ty, body) in &mut bodies {
                body.tidy(&self.types[*ty as usize].0);
            }
        }
        if !self.session && !self.options.checked {
            bodies = self.share(bodies, &mut exports);
        }
        let mut module = Module::new();
        let mut types = TypeSection::new();
        for (params, results) in &self.types {
            types.ty().function(params.iter().copied(), results.iter().copied());
        }
        module.section(&types);

        let table_size = u64::from(self.free_slot) + self.table.len() as u64;
        let table_type = TableType {
            element_type: RefType::FUNCREF,
            table64: false,
            minimum: if self.session { 0 } else { table_size },
            maximum: (!self.session).then_some(table_size),
            shared: false,
        };
        let mut globals = GlobalSection::new();
        let mut imports = ImportSection::new();
        for (import, ty) in &self.imports {
            let prefix = if import.suspends { "[async-lower]" } else { "" };
            let name = format!("{prefix}{}", import.name);
            imports.import(&import.module, &name, EntityType::Function(*ty));
        }
        // Imported and value globals come first, in the order they were numbered.
        if self.session {
            imports.import(SESSION, TABLE, EntityType::Table(table_type));
            if self.uses_memory {
                imports.import(SESSION, MEMORY, EntityType::Memory(runtime::memory_type()));
            }
            let mut import = |global: u32, part: usize, val_type: ValType| {
                let ty = GlobalType { val_type, mutable: true, shared: false };
                imports.import(SESSION, &global_name(global, part), EntityType::Global(ty));
            };
            for (id, _) in &self.globals {
                let Some(DefKind::Value { ty, global, .. }) = &self.state.def(*id).kind else {
                    unreachable!()
                };
                for (part, val_type) in self.flat(ty).into_iter().enumerate() {
                    import(*global, part, val_type);
                }
            }
            for (global, part, ty) in &self.old_globals {
                import(*global, *part, *ty);
            }
        } else {
            for (id, _) in self.globals.clone() {
                let flat = self.flat(self.type_of(id));
                let constant = self.constant(id);
                let mutable = constant.is_none();
                let zeros = || flat.iter().map(|ty| zero_constant(*ty)).collect();
                for (val_type, value) in flat.iter().zip(constant.unwrap_or_else(zeros)) {
                    globals
                        .global(GlobalType { val_type: *val_type, mutable, shared: false }, &value);
                }
            }
        }
        if !imports.is_empty() {
            module.section(&imports);
        }
        let old_base = self.global_count;
        let own_base = old_base + self.old_globals.len() as u32;
        let own: u32 = self.own_globals.iter().map(|(key, _)| own_count(key)).sum();
        for _ in 0..own {
            let ty = GlobalType { val_type: ValType::I32, mutable: true, shared: false };
            globals.global(ty, &ConstExpr::i32_const(0));
        }
        let global_index = |index: u32| match index {
            OWN_GLOBALS.. => index - OWN_GLOBALS + own_base,
            OLD_GLOBALS.. => index - OLD_GLOBALS + old_base,
            _ => index,
        };

        let own_functions = self.imports.len() as u32;
        let function_index = |index: u32| match index {
            IMPORTED.. => index - IMPORTED,
            _ => index + own_functions,
        };

        let mut functions = FunctionSection::new();
        let mut code = CodeSection::new();
        let mut sites = Vec::new();
        let mut parts = Vec::new();
        for (index, (ty, body)) in bodies.into_iter().enumerate() {
            functions.function(ty);
            let index = function_index(index as u32);
            let function = body.encode(index, &mut sites, global_index, function_index);
            if !self.session {
                parts.push(function.byte_len());
            }
            code.function(&function);
        }
        module.section(&functions);
        if !self.session && self.uses_table {
            let mut tables = TableSection::new();
            tables.table(table_type);
            module.section(&tables);
        }
        if self.uses_memory && !self.session {
            module.section(&runtime::memory(self.data.len() as u32));
        }
        if !globals.is_empty() {
            module.section(&globals);
        }
        let mut section = ExportSection::new();
        for (name, index) in &exports {
            section.export(name, ExportKind::Func, function_index(*index));
        }
        if self.uses_memory && !self.session {
            section.export(MEMORY, ExportKind::Memory, 0);
        }
        if self.session {
            for (key, index) in &self.own_globals {
                if !matches!(key, Key::Literal(..)) {
                    for index in *index..index + own_count(key) {
                        let name = format!("{RESET}{index}");
                        section.export(&name, ExportKind::Global, own_base + index);
                    }
                }
            }
        }
        module.section(&section);
        let own_slots =
            (self.table.iter().zip(self.free_slot..)).map(|(key, slot)| (slot, self.index[key]));
        let all_slots: Vec<_> = slots.iter().copied().chain(own_slots).collect();
        if !all_slots.is_empty() {
            let mut elements = ElementSection::new();
            // Slots that follow each other are filled together.
            for slots in all_slots.chunk_by(|a, b| a.0 + 1 == b.0) {
                let offset = ConstExpr::i32_const(slots[0].0 as i32);
                let functions: Vec<_> = slots.iter().map(|(_, f)| function_index(*f)).collect();
                elements.active(None, &offset, Elements::Functions(functions.into()));
            }
            module.section(&elements);
        }
        if !self.literals.is_empty() {
            module.section(&DataCountSection { count: self.literals.len() as u32 });
        }
        module.section(&code);
        if !self.literals.is_empty() {
            let mut data = DataSection::new();
            for text in &self.literals {
                data.passive(text.bytes());
            }
            module.section(&data);
        }
        if self.uses_memory && !self.session {
            module.section(&runtime::data(&self.data));
        }
        if self.session || self.options.checked || self.options.names {
            let mut names = NameMap::new();
            for (index, (import, _)) in self.imports.iter().enumerate() {
                names.append(index as u32, &format!("{}#{}", import.module, import.name));
            }
            for (index, key) in self.functions.iter().enumerate() {
                names.append(function_index(index as u32), &self.function_name(key));
            }
            let mut section = NameSection::new();
            section.module(&self.name);
            section.functions(&names);
            module.section(&section);
        }
        let wasm = module.finish();
        debug_assert!(
            wasmparser::validate(&wasm).map_err(|e| eprintln!("invalid module: {e}")).is_ok()
        );
        let mut holders = Vec::new();
        let mut restores = Vec::new();
        for (key, slot) in self.table.iter().zip(self.free_slot..) {
            let holder = match key {
                Key::DropCaptures(types) => Holder::Environment(types.clone()),
                Key::DropGuard(ty) => Holder::Environment(vec![ty.clone()]),
                Key::DropArgs(ty, _) => Holder::Arguments(ty.clone(), ARGUMENTS),
                Key::DropLent(ty, offset) => Holder::Arguments(ty.clone(), *offset),
                Key::Cancel(owner, index) => Holder::Frame(self.saved(*owner, *index)),
                Key::Runtime(function) if function.name() == "fiber_guard_cancel" => {
                    Holder::Finally
                }
                Key::Wrapper(owner, Some(index), _)
                    if self.lowering.code(*owner).functions[*index].name.ends_with(RESTORE) =>
                {
                    restores.push(slot);
                    continue;
                }
                _ => continue,
            };
            holders.push((slot, holder));
        }
        let parts = self.functions.iter().zip(parts);
        let parts = parts.map(|(key, size)| self.describe(key, size)).collect();
        let heap_start = runtime::heap_start(self.data.len() as u32);
        let hashes = self.hashes();
        Output {
            hashes,
            parts,
            wasm,
            sites,
            heap_start,
            tags: self.tags,
            holders,
            restores,
            slots: self.table.len() as u32,
            imports: (self.imports.into_iter())
                .map(|(import, _)| import)
                .filter(|import| !import.is_builtin())
                .collect(),
            old: self.old,
            steps: self.steps,
        }
    }

    /// Says where a function comes from.
    fn describe(&self, key: &Key, size: usize) -> Part {
        let name = self.function_name(key);
        let made = |what: &str| (None, what.to_owned());
        let (namespace, origin) = match key {
            Key::Def(id, _)
            | Key::Broken(id)
            | Key::InitOne(id)
            | Key::StartOne(Some(id))
            | Key::FinishOne(Some(id))
            | Key::Resume(Some(id), _)
            | Key::Cancel(Some(id), _) => {
                let def = self.state.def(self.state.origin(*id));
                (Some(def.namespace.clone()), def.name.clone())
            }
            Key::Export(_)
            | Key::Start(_)
            | Key::Done(_)
            | Key::Run(_)
            | Key::DropArgs(..)
            | Key::DropLent(..)
            | Key::TakeResult(_)
            | Key::Convert(..)
            | Key::DropResult(_)
            | Key::PostReturn(_) => made("calls between components"),
            Key::Wrapper(..) | Key::DropEnv | Key::DropCaptures(_) | Key::DropGuard(_) => {
                made("function values")
            }
            Key::Runtime(_) => made("runtime"),
            Key::Equal(..) | Key::EqualEntries(..) | Key::Hash(_) => made("comparing and hashing"),
            Key::RetainItems(_) | Key::Conj(_) | Key::Append(_) | Key::Unique(_) => made("arrays"),
            Key::Load(_)
            | Key::Store(_)
            | Key::Retain(_)
            | Key::Drop(_)
            | Key::Release(_)
            | Key::Box(_)
            | Key::DropBox(_)
            | Key::OpenBox(_)
            | Key::DropArray(_)
            | Key::DropResource(_)
            | Key::DropAll(_) => made("moving and dropping values"),
            _ => made("other"),
        };
        Part { namespace, origin, name, size }
    }

    fn function_name(&self, key: &Key) -> String {
        let code = |code: &Code, i: usize| code.functions[i].name.clone();
        let helper = |what: &str, ty: &Type| format!("{what} {ty}");
        match key {
            Key::Def(id, i) => {
                format!(
                    "{}/{}",
                    self.state.def(*id).namespace,
                    code(&self.lowering.code(Some(*id)), *i)
                )
            }
            Key::Broken(id) => self.state.def(*id).name.clone(),
            Key::Entry(i) => code(&self.lowering.code(None), *i),
            Key::Init | Key::DropAll(_) => "init".into(),
            Key::InitOne(id) => self.state.def(*id).name.clone(),
            Key::StartOne(owner) | Key::FinishOne(owner) => match owner {
                Some(id) => self.state.def(*id).name.clone(),
                None => code(&self.lowering.code(None), 0),
            },
            Key::MulOverflows { .. } => "mul-overflows".into(),
            Key::Runtime(function) => function.name().into(),
            Key::Load(ty) => helper("load", ty),
            Key::Store(ty) => helper("store", ty),
            Key::Retain(ty) => helper("retain", ty),
            Key::Drop(ty) | Key::Release(ty) | Key::DropArray(ty) => helper("drop", ty),
            Key::Box(ty) => helper("box", ty),
            Key::DropBox(ty) => helper("drop-box", ty),
            Key::OpenBox(ty) => helper("open-box", ty),
            Key::DropEnv | Key::DropCaptures(_) => "drop-function".into(),
            Key::DropGuard(_) => "on-drop".into(),
            Key::RetainItems(ty) => helper("retain-items", ty),
            Key::Conj(ty) => helper("conj", ty),
            Key::Append(ty) => helper("append", ty),
            Key::Unique(ty) => helper("unique", ty),
            Key::Equal(ty, _) => helper("equal", ty),
            Key::EqualEntries(ty, _) => helper("equal-entries", ty),
            Key::Hash(ty) => helper("hash", ty),
            Key::Wrapper(owner, local, _) => match (owner, local) {
                (Some(id), None) => self.state.def(*id).name.clone(),
                (owner, local) => code(&self.lowering.code(*owner), local.unwrap()),
            },
            Key::Export(id) => format!("export {}", self.state.def(*id).name),
            Key::Start(id) | Key::Done(id) | Key::Run(id) => self.state.def(*id).name.clone(),
            Key::Resume(id, i) => format!("resume {}", code(&self.lowering.code(*id), *i)),
            Key::Cancel(id, i) => format!("cancel {}", code(&self.lowering.code(*id), *i)),
            Key::DropArgs(ty, _) | Key::DropLent(ty, _) => helper("drop-args", ty),
            Key::DropResource(ty) => helper("drop", ty),
            Key::DropResult(ty) => helper("drop-result", ty),
            Key::TakeResult(ty) | Key::Convert(ty, _) => helper("convert", ty),
            Key::PostReturn(ty) => helper("post-return", ty),
            Key::Literal(..) => "literal".into(),
        }
    }

    /// Compiles one function, returning its type index and body.
    fn body(&mut self, key: Key) -> (u32, Body) {
        let (owner, index) = match key {
            Key::Def(id, index) => (Some(id), index),
            Key::Entry(index) => (None, index),
            Key::Broken(id) => return self.stub(id, Trap::Broken(id)),
            Key::MulOverflows { signed } => return self.mul_overflows(signed),
            Key::Runtime(function) => return self.runtime(function),
            Key::Export(id) => return self.export_wrapper(id),
            Key::Start(id) => return self.start(id),
            Key::Done(id) => return self.done(id),
            Key::Run(id) => return self.run(id),
            Key::Resume(id, index) => return self.resume(id, index),
            Key::Cancel(id, index) => return self.cancel(id, index),
            Key::DropArgs(ty, borrows) => return self.drop_args(&ty, &borrows),
            Key::DropLent(ty, offset) => return self.drop_lent(&ty, offset),
            Key::DropResult(ty) => return self.drop_result(&ty),
            Key::TakeResult(ty) => return self.take_result(&ty),
            Key::Convert(ty, how) => return self.converter(&ty, how),
            Key::PostReturn(ty) => return self.post_return(&ty),
            Key::InitOne(id) => {
                let (ty, mut body) = self.new_function(Vec::new(), Vec::new());
                self.initialize(&mut body, id);
                return (ty, body);
            }
            Key::StartOne(owner) => return self.start_one(owner),
            Key::FinishOne(owner) => return self.finish_one(owner),
            Key::DropAll(types) => return self.drop_all(&types),
            Key::Init => unreachable!("built by `finish`"),
            helper => return self.helper(&helper),
        };
        let code = self.lowering.code(owner);
        if let Some(id) = owner
            && self.direct
            && self.state.is_async_import(id)
        {
            return self.stub(id, Trap::Suspends(id));
        }
        let function = &code.functions[index];
        let mut params = Vec::new();
        let mut names = Vec::new();
        for local in &function.params {
            let ty = &code.locals[local.0 as usize];
            let flat = self.flat(ty);
            let first = params.len() as u32;
            let slots = flat.iter().zip(first..).map(|(ty, i)| (I::LocalGet(i), *ty)).collect();
            names.push((*local, slots, ty.clone()));
            params.extend(flat);
        }
        let suspends = function.suspends && !self.direct;
        let results = match suspends {
            true => vec![ValType::I32],
            false => self.flat(&function.ret),
        };
        let first = params.len() as u32;
        if suspends {
            params.extend([ValType::I32; 2]);
        }
        let (ty, mut body) = self.new_function(params, results);
        body.owner = owner;
        body.is_library = function.is_library || owner.is_some_and(|id| self.is_library(id));
        for (local, slots, ty) in names {
            body.names.insert(local, slots);
            body.types.insert(local, ty);
        }
        match suspends {
            true => self.suspending_body(&mut body, index, function, first),
            false => self.expr(&mut body, &function.body, true),
        }
        (ty, body)
    }

    /// A function that only traps.
    fn stub(&mut self, id: DefId, trap: Trap) -> (u32, Body) {
        let signature = self.state.signature(id);
        let (mut params, mut results) = (self.flat_params(signature), self.flat(&signature.ret));
        if self.suspends(id) {
            params.extend([ValType::I32; 2]);
            results = vec![ValType::I32];
        }
        let (ty, mut body) = self.new_function(params, results);
        body.trap(self.state.def(id).span, trap);
        (ty, body)
    }

    /// Copies a function of the runtime.
    fn runtime(&mut self, function: Runtime) -> (u32, Body) {
        let source = function.source();
        let ty = self.type_index(source.params.clone(), source.results.clone());
        let mut body = Body::new(None, self.tidies());
        body.params = source.params.len() as u32;
        body.locals = source.locals.clone();
        let mut uses_table = false;
        let is_task = function.name().starts_with("fiber");
        let checked = is_task && self.options.checked;
        let tagged = self.keeps_tags() && function.name() != "tagged_alloc";
        let binds = self.lowering.binds(None) && function.name() != "fiber_stop_bound";
        source.copy(&mut Copy { emitter: self, checked, tagged, binds }, |i| {
            uses_table |= matches!(i, I::CallIndirect { .. });
            body.push(i);
        });
        self.uses_table |= uses_table;
        let trap = match function.name() {
            "check" => Trap::UseAfterFree,
            _ => Trap::OutOfMemory,
        };
        for at in 0..body.instructions.len() {
            if let I::Unreachable = body.instructions[at] {
                // As in `trap_if`.
                let after_if = at > 0 && matches!(body.instructions[at - 1], I::If(_));
                body.sites.push((at - after_if as usize, None, trap));
            }
        }
        (ty, body)
    }

    /// Emits code that leaves the expression's value on the stack.
    fn expr(&mut self, body: &mut Body, expr: &Expr, tail: bool) {
        if body.waiting.is_some() && self.expr_around_points(body, expr, tail) {
            return;
        }
        match &expr.kind {
            ExprKind::Unit => {}
            ExprKind::Bool(value) => body.push(I::I32Const(*value as i32)),
            ExprKind::Char(c) => body.push(I::I32Const(*c as i32)),
            ExprKind::Int(value) => body.push(scalar::int_constant(*value, expr.ty.prim())),
            ExprKind::Float(bits) => body.push(match expr.ty.prim() {
                Prim::F32 => I::F32Const(f32::from_bits(*bits as u32).into()),
                _ => I::F64Const(f64::from_bits(*bits).into()),
            }),
            ExprKind::String(text) => self.string(body, text),
            ExprKind::Local(local, usage) => {
                let slots = body.names[local].clone();
                if *usage == Use::Copy {
                    self.retain(body, &slots, &expr.ty);
                }
                body.push_slots(&slots, &self.flat(&expr.ty));
            }
            ExprKind::Value(id, usage) => {
                let slots = self.global(*id);
                if *usage != Use::Borrow {
                    self.retain(body, &slots, &expr.ty);
                }
                body.push_slots(&slots, &self.flat(&expr.ty));
            }
            ExprKind::Op(Op::Recoveries, _) => {
                self.uses_memory = true;
                body.extend([I::I32Const(0), suspend::load(runtime::layout::state::RECOVERIES)]);
            }
            ExprKind::Op(Op::Fail(why), _) => body.trap(expr.span, Trap::Unable(*why)),
            ExprKind::Op(op, args) if let Some(function) = op.of_tasks() => {
                if self.direct {
                    // Macros have no tasks.
                    return body.trap(expr.span, Trap::Suspends(body.owner.unwrap()));
                }
                self.args(body, args);
                self.runtime_call(body, function);
            }
            ExprKind::Op(op, args) => {
                let on_data = args.first().is_none_or(|a| !matches!(a.ty, Type::Prim(_)));
                let on_unit = args.first().is_some_and(|a| a.ty == Type::UNIT);
                if on_data || on_unit || op.takes_any_type() {
                    self.data_op(body, *op, args, expr);
                } else {
                    self.scalar_op(body, *op, args, expr);
                }
            }
            ExprKind::Call(callee, args) => {
                self.args(body, args);
                let enters = self.enters_library(body, *callee);
                if enters {
                    // The caller stays on the stack, to be blamed for a trap in the library.
                    let at = body.instructions.len() + usize::from(self.session);
                    body.sites.push((at, Some(expr.span), Trap::Inside));
                }
                // A function that may suspend doesn't return its value directly.
                self.call_function(body, *callee, tail && !enters && body.waiting.is_none());
            }
            ExprKind::CallValue(parts) => {
                self.call_value(body, parts, &expr.ty, tail && body.waiting.is_none());
            }
            ExprKind::Await(wait) => self.wait(body, wait, tail),
            ExprKind::Closure(callee, captures) => {
                self.closure(body, &[(*callee, expr.ty.suspends())], captures);
            }
            ExprKind::Dynamic(methods, captures) => self.closure(body, methods, captures),
            ExprKind::Make(case, args) => self.make(body, &expr.ty, *case, args),
            ExprKind::Array(items) => self.array(body, &expr.ty, items),
            ExprKind::Project(place) => self.project(body, place, &expr.ty),
            ExprKind::Matches(place, pattern) => self.matches(body, place, pattern),
            ExprKind::Let(local, value, inner) => {
                self.expr(body, value, false);
                self.bind(body, *local, &value.ty);
                self.expr(body, inner, tail);
            }
            ExprKind::Do(first, last) => {
                first.iter().for_each(|expr| self.effect(body, expr));
                self.expr(body, last, tail);
            }
            ExprKind::If(condition, then, other) => {
                self.expr(body, condition, false);
                let block = self.block_type(&expr.ty);
                body.push(I::If(block));
                self.expr(body, then, tail);
                body.push(I::Else);
                self.expr(body, other, tail);
                body.push(I::End);
            }
            ExprKind::Loop(l) => {
                // Without values, these are the function's parameters.
                for (local, value) in l.params.iter().zip(&l.values) {
                    self.expr(body, value, false);
                    self.bind(body, *local, &value.ty);
                }
                let block = self.block_type(&expr.ty);
                body.push(I::Loop(block));
                body.loops.insert(l.id, body.depth);
                self.expr(body, &l.body, tail);
                body.push(I::End);
            }
            ExprKind::Recur(id, params, args) => {
                // Evaluate everything before changing anything.
                self.args(body, args);
                for (get, _) in params
                    .iter()
                    .rev()
                    .flat_map(|p| body.names[p].clone().into_iter().rev())
                    .collect::<Vec<_>>()
                {
                    let I::LocalGet(local) = get else { unreachable!() };
                    body.push(I::LocalSet(local));
                }
                body.push(I::Br(body.depth - body.loops[id]));
            }
            ExprKind::Import(import, borrows) => {
                let code = self.lowering.code(body.owner);
                let params: Vec<_> = (code.functions[0].params.iter())
                    .map(|local| (body.names[local].clone(), body.types[local].clone()))
                    .collect();
                self.import_body(body, (import, borrows), &params, &expr.ty);
            }
            ExprKind::Return(value) => {
                self.expr(body, value, true);
                if body.waiting.is_some() {
                    self.leave(body, &value.ty);
                }
                body.push(I::Return);
            }
            ExprKind::Drop(locals, inner) => {
                self.drop_locals(body, locals);
                self.expr(body, inner, tail);
            }
        }
    }

    /// Evaluates an expression and drops its value.
    fn effect(&mut self, body: &mut Body, expr: &Expr) {
        self.expr(body, expr, false);
        let flat = self.flat(&expr.ty);
        if self.layouts().is_counted(&expr.ty) {
            let value = body.pop(&flat);
            self.drop(body, &value, &expr.ty);
            body.free_slots(value);
        } else {
            body.extend(flat.iter().map(|_| I::Drop));
        }
    }

    fn drop_locals(&mut self, body: &mut Body, locals: &[LocalId]) {
        let times = match self.options.fault {
            None => 1,
            Some(Fault::Leak) => 0,
            Some(Fault::DropTwice) => 2,
        };
        for local in locals.iter().flat_map(|local| std::iter::repeat_n(local, times)) {
            let (slots, ty) = (body.names[local].clone(), body.types[local].clone());
            self.drop(body, &slots, &ty);
        }
    }

    /// Moves the value on the stack to a local.
    fn bind(&mut self, body: &mut Body, local: LocalId, ty: &Type) {
        let flat = self.flat(ty);
        // A function that waits has locals for what it saves from the start.
        let slots: data::Slots = match body.names.get(&local) {
            Some(slots) => slots.clone(),
            None => flat.iter().map(|ty| (I::LocalGet(body.new_local(*ty)), *ty)).collect(),
        };
        for (get, _) in slots.iter().rev() {
            let I::LocalGet(index) = get else { unreachable!() };
            body.push(I::LocalSet(*index));
        }
        body.names.insert(local, slots);
        body.types.insert(local, ty.clone());
    }

    fn args(&mut self, body: &mut Body, args: &[Expr]) {
        for arg in args {
            self.expr(body, arg, false);
        }
    }

    /// Whether a call leads from the user's code to the library.
    fn enters_library(&self, body: &Body, callee: Callee) -> bool {
        !body.is_library
            && match callee {
                Callee::Def(id) => self.is_library(id),
                Callee::Local(index) => self.lowering.code(body.owner).functions[index].is_library,
            }
    }

    fn is_library(&self, id: DefId) -> bool {
        self.state.is_library(self.state.origin(id))
    }

    /// The function that code in a body refers to.
    fn key(&self, body: &Body, callee: Callee) -> Key {
        match (callee, body.owner) {
            (Callee::Def(id), _) => Key::Def(id, 0),
            (Callee::Local(index), Some(owner)) => Key::Def(owner, index),
            (Callee::Local(index), None) => Key::Entry(index),
        }
    }

    /// Pushes where a session's table has a definition.
    fn slot(&self, id: DefId) -> I<'static> {
        let Some(DefKind::Function { slot, .. }) = &self.state.def(id).kind else {
            unreachable!("only functions are called")
        };
        I::I32Const(*slot as i32)
    }

    /// Calls a function whose arguments are on the stack.
    fn call_function(&mut self, body: &mut Body, callee: Callee, tail: bool) {
        let key = match (callee, body.owner) {
            (Callee::Def(id), _) if self.session => {
                let type_index = self.signature_index(self.state.signature(id));
                let slot = self.slot(id);
                body.push(slot);
                return body.push(match tail {
                    true => I::ReturnCallIndirect { type_index, table_index: 0 },
                    false => I::CallIndirect { type_index, table_index: 0 },
                });
            }
            _ => self.key(body, callee),
        };
        let index = self.function(key);
        body.push(if tail { I::ReturnCall(index) } else { I::Call(index) });
    }
}

/// Copies functions of the runtime to a module.
struct Copy<'e, 'a> {
    emitter: &'e mut Emitter<'a>,
    /// Whether to call versions that overwrite what they free.
    checked: bool,
    /// Whether to call versions that keep the tags of what they allocate.
    tagged: bool,
    /// Whether to call versions for programs that use `binding`.
    binds: bool,
}

impl runtime::Link for Copy<'_, '_> {
    fn function(&mut self, function: Runtime) -> u32 {
        let function = match function.name() {
            "free" if self.checked => Runtime::named("checked_free"),
            "alloc" if self.tagged => Runtime::named("tagged_alloc"),
            "fiber_stop" if self.binds => Runtime::named("fiber_stop_bound"),
            _ => function,
        };
        self.emitter.function(Key::Runtime(function))
    }

    fn import(&mut self, module: &str, name: &str, ty: u32) -> u32 {
        let import = Import { module: module.into(), name: name.into(), suspends: false };
        self.emitter.imported_function(&import, ty)
    }

    fn type_index(&mut self, params: &[ValType], results: &[ValType]) -> u32 {
        self.emitter.type_index(params.to_vec(), results.to_vec())
    }
}

fn zero_constant(ty: ValType) -> ConstExpr {
    match ty {
        ValType::I64 => ConstExpr::i64_const(0),
        ValType::F32 => ConstExpr::f32_const(0.0.into()),
        ValType::F64 => ConstExpr::f64_const(0.0.into()),
        _ => ConstExpr::i32_const(0),
    }
}

fn constant(expr: &Expr) -> Option<ConstExpr> {
    let Type::Prim(prim) = expr.ty else { return None };
    Some(match (&expr.kind, val_type(prim)) {
        (ExprKind::Int(value), Some(ValType::I64)) => ConstExpr::i64_const(*value as i64),
        (ExprKind::Int(value), _) => ConstExpr::i32_const(*value as i32),
        (ExprKind::Bool(value), _) => ConstExpr::i32_const(*value as i32),
        (ExprKind::Char(c), _) => ConstExpr::i32_const(*c as i32),
        (ExprKind::Float(bits), Some(ValType::F32)) => {
            ConstExpr::f32_const(f32::from_bits(*bits as u32).into())
        }
        (ExprKind::Float(bits), _) => ConstExpr::f64_const(f64::from_bits(*bits).into()),
        _ => return None,
    })
}

impl Body {
    fn new(owner: Option<DefId>, is_tidied: bool) -> Self {
        Self {
            owner,
            is_tidied,
            is_library: false,
            waiting: None,
            params: 0,
            locals: Vec::new(),
            free: Vec::new(),
            names: HashMap::new(),
            types: HashMap::new(),
            owned_temps: Vec::new(),
            instructions: Vec::new(),
            sites: Vec::new(),
            depth: 0,
            loops: HashMap::new(),
        }
    }

    fn push(&mut self, instruction: I<'static>) {
        match instruction {
            I::If(_) | I::Loop(_) | I::Block(_) => self.depth += 1,
            I::End => self.depth -= 1,
            _ => {}
        }
        self.instructions.push(instruction);
    }

    /// Puts instructions before the others.
    fn prepend(&mut self, instructions: &[I<'static>]) {
        self.instructions.splice(0..0, instructions.iter().cloned());
        self.sites.iter_mut().for_each(|site| site.0 += instructions.len());
    }

    fn extend(&mut self, instructions: impl IntoIterator<Item = I<'static>>) {
        for instruction in instructions {
            self.push(instruction);
        }
    }

    fn new_local(&mut self, ty: ValType) -> u32 {
        self.locals.push(ty);
        self.params + self.locals.len() as u32 - 1
    }

    /// A local for use within one operation.
    fn temp(&mut self, ty: ValType) -> u32 {
        match self.free.iter().position(|(t, _)| *t == ty) {
            Some(i) if !self.is_tidied => self.free.swap_remove(i).1,
            _ => self.new_local(ty),
        }
    }

    fn trap(&mut self, span: Span, trap: Trap) {
        self.sites.push((self.instructions.len(), Some(span), trap));
        self.push(I::Unreachable);
    }

    /// Traps if the condition on the stack is true.
    fn trap_if(&mut self, span: Span, trap: Trap) {
        self.sites.push((self.instructions.len(), Some(span), trap));
        self.extend([I::If(BlockType::Empty), I::Unreachable, I::End]);
    }

    fn encode(
        self,
        index: u32,
        sites: &mut Vec<Site>,
        global_index: impl Fn(u32) -> u32,
        function_index: impl Fn(u32) -> u32,
    ) -> Function {
        let mut function = Function::new_with_locals_types(self.locals);
        let mut pending = self.sites.into_iter().peekable();
        for (i, instruction) in self.instructions.iter().enumerate() {
            while let Some((_, span, trap)) = pending.next_if(|(at, _, _)| *at == i) {
                let start = function.byte_len() as u32;
                // `unreachable` follows an `if`, which takes two bytes.
                let offsets = match (trap, instruction) {
                    (Trap::Broken(_) | Trap::Suspends(_), _) => (0, u32::MAX),
                    (_, I::If(_)) => (start, start + 2),
                    _ => (start, start),
                };
                sites.push(Site { function: index, offsets, span, trap });
            }
            function.instruction(&match instruction {
                I::GlobalGet(index) => I::GlobalGet(global_index(*index)),
                I::GlobalSet(index) => I::GlobalSet(global_index(*index)),
                I::Call(index) => I::Call(function_index(*index)),
                I::ReturnCall(index) => I::ReturnCall(function_index(*index)),
                I::RefFunc(slot) => I::I32Const(*slot as i32),
                instruction => instruction.clone(),
            });
        }
        function.instruction(&I::End);
        function
    }
}

/// A module that exports runtime functions, for testing them as they are used.
#[cfg(test)]
pub(crate) fn runtime_module(functions: &[(&str, Runtime)]) -> Vec<u8> {
    let state = State::default();
    let mut emitter = Emitter::new(&state, false, Options::default());
    let exports = (functions.iter())
        .map(|(name, f)| (name.to_string(), emitter.function(Key::Runtime(*f))))
        .collect();
    emitter.uses_memory = !functions.is_empty();
    emitter.finish(exports, &[], &[]).wasm
}
