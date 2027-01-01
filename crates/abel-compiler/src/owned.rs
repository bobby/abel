//! Checks values that have one owner.
//!
//! At run time such values are counted like others, so a function that only looks at one can
//! be given a reference of its own, and calls work the same way for all. This pass makes
//! sure that nobody gives one away twice, or uses it after that. It follows the code in
//! the order in which it runs and keeps track of what has been given away.
//!
//! A function takes over an argument if it gives it away in turn, and otherwise only
//! borrows it. `Checker::settle` finds out which, starting with the assumption that
//! everything is borrowed, unless the program says so with `^:borrow` or `^:take`.
//!
//! Function values are compared with what is expected where they go: one that takes over an
//! argument can't be where this is only lent. A parameter that is a function and has no
//! annotation gets such a requirement when the code around a call of it needs one.

use crate::ir::{Callee, Code, Expr, ExprKind, LoopId, Place, locals_in};
use crate::layout::Layouts;
use crate::modes::{Declared, Mark, Modes, Param};
use crate::op::Op;
use crate::protocol::Part;
use crate::resolve::DYNAMIC;
use crate::state::{Def, DefKind, State, TypeKind};
use crate::types::{Con, Type};
use crate::{DefId, LocalId};
use abel_syntax::{Diagnostic, Span};
use serde::{Deserialize, Serialize};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::Arc;

/// The mark of a type whose values have one owner.
pub(crate) const OWNED: &str = "owned";
/// The mark of a library function that does with owned values what others can't.
const TRUSTED: &str = "trusted";

/// The library function that borrows what a `Shared` holds.
pub(crate) const SHARED_VALUE: &str = "shared-value";

/// Library functions that run a function they are given before they return.
const NOW: &[&str] = &["with-scope*", "binding*", "par*", "select*", "select-start"];
/// Library functions that run it once, at some time.
const ONCE: &[&str] = &["spawn*", "par-start", "par-try"];

/// Whether a definition's name has a mark such as `^:private`.
pub(crate) fn has_mark(form: &abel_syntax::Form, mark: &str) -> bool {
    let name = form.list().and_then(|items| items.get(1));
    name.is_some_and(|name| crate::meta::find_mark(name, mark).is_some())
}

impl State {
    /// Whether values of a type have one owner.
    pub fn is_owned(&self, ty: &Type) -> bool {
        self.holds_owned(ty, &mut HashSet::new())
    }

    fn holds_owned(&self, ty: &Type, seen: &mut HashSet<Type>) -> bool {
        let Type::Con(con, parts) = ty else { return false };
        match con {
            // Nobody owns something through a weak reference.
            Con::Fn | Con::String | Con::Weak | Con::Suspension(_) => false,
            Con::Named(_) if self.is_shared(ty) => false,
            Con::Named(named) => {
                self.type_def(named.id).is_owned
                    || (seen.insert(ty.clone())
                        && Layouts::new(self).cases(ty).is_some_and(|cases| {
                            let mut slots = cases.cases.iter().flatten();
                            slots.any(|slot| self.holds_owned(&slot.ty, seen))
                        }))
            }
            Con::Atom | Con::Array | Con::Tuple | Con::Option | Con::Result => {
                parts.iter().any(|part| self.holds_owned(part, seen))
            }
        }
    }

    /// Whether a type is that of `share`, which counts who uses an owned value.
    pub(crate) fn is_shared(&self, ty: &Type) -> bool {
        self.is_library_type(ty, "Shared")
    }

    /// Whether a function takes over an argument, so that its caller has it no more.
    pub fn takes(&self, id: DefId, index: usize) -> bool {
        self.def(id).ownership.takes(index)
    }

    /// Writes the type of a function with what it borrows.
    pub fn show_function(&self, id: DefId) -> String {
        let def = self.def(id);
        let known = &def.ownership;
        match def.kind() {
            DefKind::Function { signature, .. } => {
                let modes = Checker::new(self).function_modes(known, &signature.ty(), 0);
                self.show_modes(&signature.ty(), &modes)
            }
            // What it does depends on the types it is used with, so show what was written.
            DefKind::Generic { generic, group, index } => {
                let body = group.get(*index).map(|input| &input.body);
                let modes = body.map_or(Modes::Plain, |body| {
                    let function = &body.functions[0];
                    let params = function.params.iter().map(|param| {
                        let local = &body.locals[param.0 as usize];
                        local.declared().unwrap_or_default().param()
                    });
                    let ret = function.ret.as_ref().map(|ret| ret.modes.clone());
                    Modes::function(params.collect(), ret.unwrap_or_default())
                });
                generic.show(&modes)
            }
            DefKind::Method { generic, declared, ret_modes, .. } => {
                let params = declared.iter().map(Declared::param).collect();
                generic.show(&Modes::function(params, ret_modes.clone()))
            }
            _ => unreachable!("it isn't a function"),
        }
    }

    /// Writes the type of a function's result.
    pub fn show_result(&self, id: DefId) -> String {
        self.show_modes(&self.signature(id).ret, &self.def(id).ownership.ret)
    }

    /// Writes the type of a definition's value.
    pub fn show_value(&self, id: DefId) -> String {
        let def = self.def(id);
        let ty = def.value_type().expect("it is a value");
        match def.is_lazy() {
            true => self.show_type(ty),
            false => self.show_modes(ty, &def.ownership.ret),
        }
    }

    fn is_lazy_type(&self, ty: &Type) -> bool {
        self.is_library_type(ty, "Lazy")
    }

    /// The part of a type that would share an owned value, and that value's type.
    fn sharing(&self, ty: &Type) -> Option<(Type, Type)> {
        let Type::Con(con, parts) = ty else { return None };
        let shares = match con {
            Con::Atom | Con::Array => true,
            Con::Fn => return None,
            Con::Named(_) if self.is_shared(ty) => return None,
            Con::Named(_) => self.collection(con).is_some() || self.is_lazy_type(ty),
            _ => false,
        };
        if shares && let Some(owned) = parts.iter().find(|part| self.is_owned(part)) {
            return Some((ty.clone(), owned.clone()));
        }
        parts.iter().find_map(|part| self.sharing(part))
    }
}

/// What a function does with owned values.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub(crate) struct Ownership {
    /// Which arguments it takes over, if any.
    pub takes: Vec<bool>,
    /// What functions among its arguments must only borrow, if any.
    pub needs: Vec<Modes>,
    /// What is known about functions in its result, or in the value of a definition.
    pub ret: Modes,
    /// Why a library function can't be used for its types.
    pub misuse: Option<Arc<str>>,
}

impl Ownership {
    fn takes(&self, index: usize) -> bool {
        self.takes.get(index).copied().unwrap_or(false)
    }

    fn needs(&self, index: usize) -> Modes {
        self.needs.get(index).cloned().unwrap_or_default()
    }

    /// Makes one that takes nothing equal to one that was never set.
    pub fn normal(mut self) -> Self {
        if !self.takes.contains(&true) {
            self.takes.clear();
        }
        if self.needs.iter().all(|modes| *modes == Modes::Plain) {
            self.needs.clear();
        }
        self
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Root {
    Local(LocalId),
    Global(DefId),
    /// What some `Shared` holds.
    Shared,
}

/// A value or a part of it.
type Path = (Root, Vec<(usize, usize)>);

/// Where a value went.
#[derive(Clone, Debug)]
struct Gone {
    span: Span,
    how: How,
}

/// How a value is given away.
#[derive(Clone, Debug)]
struct How {
    /// Says so in a message.
    text: String,
    /// The parameter that it is an argument of, with its position there. If necessary, that
    /// function is required to borrow it.
    asks: Option<(LocalId, usize)>,
    note: Option<String>,
}

impl From<&str> for How {
    fn from(text: &str) -> Self {
        text.to_owned().into()
    }
}

impl From<String> for How {
    fn from(text: String) -> Self {
        Self { text, asks: None, note: None }
    }
}

/// How a function value doesn't fit where it goes.
struct Clash {
    /// The argument that it takes over, unless the problem is one of a function in it.
    takes: Option<usize>,
}

/// What has been given away, or nothing in code that isn't reached.
type Flow = Option<BTreeMap<Path, Gone>>;

/// What is done with a value.
#[derive(Clone, Copy)]
enum Want<'a> {
    Look,
    Take(&'a How),
}

/// How often what functions return is looked at again.
const MAX_ROUNDS: usize = 8;

/// What is wrong in a definition.
type Mistakes = (DefId, Vec<Diagnostic>);

const GIVEN: &str = "given away here";
const AGAIN: &str = "the loop takes it over here";

pub(crate) struct Checker<'a> {
    state: &'a State,
    known: HashMap<DefId, Ownership>,
    /// Whether functions in results are no longer looked at, so that nothing is known about
    /// them without an annotation.
    is_plain: bool,
    owned: RefCell<HashMap<Type, bool>>,
    /// Types whose values have functions in them.
    functions: RefCell<HashMap<Type, bool>>,
}

impl<'a> Checker<'a> {
    pub fn new(state: &'a State) -> Self {
        Self {
            state,
            known: HashMap::new(),
            is_plain: false,
            owned: RefCell::default(),
            functions: RefCell::default(),
        }
    }

    /// Finds out what functions do with their arguments. Returns those for which that is new,
    /// and the mistakes in each.
    pub fn settle(mut self, ids: &BTreeSet<DefId>) -> (Vec<(DefId, Ownership)>, Vec<Mistakes>) {
        let codes: Vec<_> =
            ids.iter().filter_map(|id| Some((*id, code(self.state.def(*id))?))).collect();
        self.known.extend(codes.iter().map(|(id, _)| (*id, Ownership::default())));
        let mut rounds = 0;
        loop {
            let (mut is_done, mut results) = (true, Vec::new());
            for (id, code) in &codes {
                let (mut new, _) = self.function(Some(*id), code);
                let old = &self.known[id];
                if old.ret != new.ret {
                    results.push((*id, std::mem::replace(&mut new.ret, old.ret.clone())));
                }
                if *old == new {
                    continue;
                }
                is_done = false;
                let starts_over = old.needs != new.needs;
                self.known.insert(*id, new);
                if starts_over {
                    self.start_over();
                }
            }
            if !is_done {
                continue;
            }
            // What functions return follows from what they take over, and that in turn from
            // what others return. It ends sooner or later, but not for all that can be written.
            if results.is_empty() || self.is_plain {
                break;
            }
            rounds += 1;
            self.is_plain = rounds > MAX_ROUNDS;
            for (id, ret) in results {
                let is_annotated = || {
                    let code = &codes.iter().find(|(other, _)| *other == id).unwrap().1;
                    code.functions[0].ret_modes.is_some()
                };
                let is_kept = !self.is_plain || is_annotated();
                self.known.get_mut(&id).unwrap().ret = if is_kept { ret } else { Modes::Plain };
            }
            self.start_over();
        }
        let mut mistakes = Vec::new();
        for (id, code) in &codes {
            let (_, found) = self.function(Some(*id), code);
            if !found.is_empty() && !self.state.is_library(self.state.origin(*id)) {
                mistakes.push((*id, found));
            }
        }
        let is_new = |(id, new): &(DefId, Ownership)| self.state.def(*id).ownership != *new;
        (self.known.into_iter().filter(is_new).collect(), mistakes)
    }

    /// The mistakes in an expression's code.
    pub fn entry(&self, code: &Code) -> (Modes, Vec<Diagnostic>) {
        let (known, mistakes) = self.function(None, code);
        (known.ret, mistakes)
    }

    fn has_function(&self, ty: &Type) -> bool {
        if matches!(ty, Type::Prim(_)) {
            return false;
        }
        if let Some(known) = self.functions.borrow().get(ty) {
            return *known;
        }
        // Those in an atom don't matter to the layouts.
        let in_parts =
            matches!(ty, Type::Con(_, parts) if parts.iter().any(|part| self.has_function(part)));
        let has = in_parts || Layouts::new(self.state).has_function(ty);
        self.functions.borrow_mut().insert(ty.clone(), has);
        has
    }

    /// Whether functions of which something is known can be where others are expected.
    fn compare(&self, ty: &Type, given: &Modes, expected: &Modes) -> Result<(), Clash> {
        let Type::Con(con, parts) = ty else { return Ok(()) };
        if given == expected {
            return Ok(());
        }
        let inner = |_| Clash { takes: None };
        match (con, &**parts) {
            (Con::Fn, [params @ .., ret, _]) => {
                for (index, ty) in params.iter().enumerate() {
                    let (given, expected) = (given.param(index), expected.param(index));
                    if expected.borrows && !given.borrows && self.is_owned(ty) {
                        return Err(Clash { takes: Some(index) });
                    }
                    // What calls it can pass anything that fits what is expected.
                    self.compare(ty, &expected.modes, &given.modes).map_err(inner)?;
                }
                self.compare(ret, &given.ret(), &expected.ret()).map_err(inner)
            }
            _ => {
                let is_fixed = matches!(con, Con::Option | Con::Result | Con::Tuple | Con::Array);
                for (index, ty) in parts.iter().enumerate() {
                    let (given, expected) = (given.part(index), expected.part(index));
                    self.compare(ty, &given, &expected).map_err(inner)?;
                    if !is_fixed {
                        // Something could put another function there.
                        self.compare(ty, &expected, &given).map_err(inner)?;
                    }
                }
                Ok(())
            }
        }
    }

    /// What is known about the function that replaces an import, as an option.
    fn replaced(&self, held: DefId, ty: &Type) -> Modes {
        let Some(import) = self.state.replaced_import(held) else { return Modes::Plain };
        let Type::Con(Con::Option, parts) = ty else { unreachable!() };
        Modes::parts(vec![self.function_modes(self.known(import), &parts[0], 0)])
    }

    /// What is known about a function as a value, whose first arguments it has already.
    fn function_modes(&self, known: &Ownership, ty: &Type, captures: usize) -> Modes {
        let Type::Con(Con::Fn, parts) = ty else { unreachable!() };
        let params = parts[..parts.len() - 2].iter().enumerate().map(|(index, ty)| {
            let index = index + captures;
            let borrows = self.is_owned(ty) && !known.takes(index);
            Param { borrows, modes: known.needs(index) }
        });
        Modes::function(params.collect(), known.ret.clone())
    }

    /// Requires what is expected of a function, in addition to what is already.
    fn require(&self, ty: &Type, old: &Modes, expected: &Modes) -> Modes {
        let Type::Con(con, parts) = ty else { return Modes::Plain };
        if let (Con::Fn, [params @ .., ret, _]) = (con, &**parts) {
            let params = params.iter().enumerate().map(|(index, ty)| {
                let (old, expected) = (old.param(index), expected.param(index));
                let borrows = old.borrows || (expected.borrows && self.is_owned(ty));
                Param { borrows, modes: old.modes }
            });
            return Modes::function(
                params.collect(),
                self.require(ret, &old.ret(), &expected.ret()),
            );
        }
        let parts = parts.iter().enumerate();
        Modes::parts(
            parts.map(|(i, ty)| self.require(ty, &old.part(i), &expected.part(i))).collect(),
        )
    }

    /// Forgets what is taken over. Once something else is known to be borrowed, less may be.
    fn start_over(&mut self) {
        self.known.values_mut().for_each(|known| known.takes.clear());
    }

    fn known(&self, id: DefId) -> &Ownership {
        self.known.get(&id).unwrap_or(&self.state.def(id).ownership)
    }

    fn is_owned(&self, ty: &Type) -> bool {
        if matches!(ty, Type::Prim(_)) {
            return false;
        }
        if let Some(known) = self.owned.borrow().get(ty) {
            return *known;
        }
        let is = self.state.is_owned(ty);
        self.owned.borrow_mut().insert(ty.clone(), is);
        is
    }

    fn function(&self, id: Option<DefId>, code: &Code) -> (Ownership, Vec<Diagnostic>) {
        let def = id.map(|id| self.state.def(id));
        let in_library = id.is_some_and(|id| self.state.is_library(self.state.origin(id)));
        let is_marked = |mark| in_library && def.is_some_and(|def| has_mark(&def.form, mark));
        let shows = def.is_none_or(|def| def.name == crate::library::LAST);
        let mut walk = Walk {
            checker: self,
            code,
            trusted: is_marked(TRUSTED)
                || id.is_some_and(|id| {
                    let origin = self.state.origin(id);
                    // What is wrong with a dynamic value is reported where it is expected.
                    self.state.is_derived(origin) || self.state.makes_dynamic(origin)
                }),
            is_value: def.is_some_and(|def| def.class == crate::state::Class::Value),
            is_method: def.is_some_and(|def| matches!(def.part, Some(Part::Implementation(..)))),
            lent: def.map_or(&[], |def| &def.borrows),
            local: vec![Ownership::default(); code.functions.len()],
            why: HashMap::new(),
            results: vec![Modes::Plain; code.functions.len()],
            is_plain: self.is_plain,
            index: 0,
            flow: None,
            aliases: HashMap::new(),
            modes: HashMap::new(),
            functions: HashMap::new(),
            asked: false,
            loops: HashMap::new(),
            found: BTreeMap::new(),
        };
        if let Some(id) = id {
            walk.local[0].needs = self.known(id).needs.clone();
        }
        // A function's own local functions can call each other too.
        let mut rounds = 0;
        loop {
            let before = walk.local.clone();
            walk.found.clear();
            for index in (0..code.functions.len()).rev() {
                walk.function(index, shows && index == 0);
            }
            let is_settled = walk.local == before;
            if std::mem::take(&mut walk.asked) {
                walk.start_over();
            } else if is_settled {
                let same = walk.local.iter().zip(&walk.results).all(|(l, ret)| l.ret == *ret);
                if same {
                    break;
                }
                rounds += 1;
                walk.is_plain |= rounds > MAX_ROUNDS;
                for (local, ret) in walk.local.iter_mut().zip(&walk.results) {
                    local.ret = ret.clone();
                }
                walk.start_over();
            }
        }
        let Ownership { takes, needs, ret, .. } = walk.local.swap_remove(0);
        let mut found: Vec<_> = walk.found.into_values().collect();
        let mut misuse = None;
        if let Some(def) = def
            && let Some(instance) = &def.instance
            && !found.is_empty()
        {
            let types: Vec<_> = instance.args.iter().filter(|ty| self.is_owned(ty)).collect();
            let types = types.iter().map(|ty| format!("`{}`", self.state.show_type(ty)));
            let types = types.collect::<Vec<_>>().join(" and ");
            if in_library {
                misuse = Some(format!("`{}` can't be used with {types}", def.name).into());
            }
            if !types.is_empty() {
                let note = format!("this is so when `{}` is used with {types}", def.name);
                found = found.into_iter().map(|error| error.note(note.clone())).collect();
            }
        }
        (Ownership { takes, needs, ret, misuse }.normal(), found)
    }
}

fn code(def: &Def) -> Option<Arc<Code>> {
    match def.kind.as_ref()? {
        DefKind::Function { code, .. } | DefKind::Value { code, .. } => {
            // One that is broken has none.
            Some(code.clone()).filter(|code| !code.functions.is_empty())
        }
        _ => None,
    }
}

struct Walk<'a, 'b> {
    checker: &'b Checker<'a>,
    code: &'b Code,
    trusted: bool,
    is_value: bool,
    /// Whether it implements a protocol's method.
    is_method: bool,
    /// Which parameters a WIT world only lends the definition.
    lent: &'b [bool],
    /// What each of the definition's functions does with its parameters.
    local: Vec<Ownership>,
    /// Where these functions give a parameter away.
    why: HashMap<(usize, usize), Span>,
    /// What the last pass found out about functions in the results of each.
    results: Vec<Modes>,
    /// Whether that isn't looked at any more.
    is_plain: bool,
    index: usize,
    flow: Flow,
    /// Locals that are other names for something.
    aliases: HashMap<LocalId, Path>,
    /// What is known about functions in locals.
    modes: HashMap<LocalId, Modes>,
    /// Locals that are parameters whose functions can still be required to borrow.
    functions: HashMap<LocalId, LocalId>,
    /// Whether something new was required.
    asked: bool,
    /// For each loop, the locals that are new each time, and what was gone before it.
    loops: HashMap<LoopId, (BTreeSet<LocalId>, BTreeSet<Path>)>,
    /// Mistakes by where they are.
    found: BTreeMap<(u32, u32), Diagnostic>,
}

impl Walk<'_, '_> {
    fn start_over(&mut self) {
        self.local.iter_mut().for_each(|local| local.takes.clear());
    }

    fn function(&mut self, index: usize, shows: bool) {
        let function = &self.code.functions[index];
        self.index = index;
        self.local[index].takes.resize(function.params.len(), false);
        self.local[index].needs.resize(function.params.len(), Modes::Plain);
        self.flow = Some(BTreeMap::new());
        self.aliases.clear();
        self.loops.clear();
        self.modes.clear();
        self.functions.clear();
        if let ExprKind::Import(_, borrows) = &function.body.kind {
            let owned = |l: &LocalId| self.is_owned(&self.code.locals[l.0 as usize]);
            let params = function.params.iter().zip(&**borrows);
            self.local[index].takes = params.map(|(l, borrows)| owned(l) && !borrows).collect();
            return;
        }
        for (position, param) in function.params.iter().enumerate() {
            let ty = &self.code.locals[param.0 as usize];
            self.sharing(ty, function.body.span);
            if !self.checker.has_function(ty) {
                continue;
            }
            // Where a function is created, what it captures is compared with what it needs.
            let declared = self.code.declared.get(param).and_then(|d| d.modes.clone());
            match declared.filter(|_| position >= function.captures) {
                Some(modes) => self.local[index].needs[position] = modes,
                None => {
                    self.functions.insert(*param, *param);
                }
            }
            self.modes.insert(*param, self.local[index].needs[position].clone());
        }
        let is_value = self.is_value && index == 0;
        // What is only shown stays where it is.
        let how = if is_value { "defined as this" } else { "returned here" }.into();
        let want = match function.body.kind {
            ExprKind::Value(..) if shows => Want::Look,
            _ => Want::Take(&how),
        };
        self.expr(&function.body, want);
        if self.checker.has_function(&function.ret) {
            self.results[index] = match &function.ret_modes {
                None if !self.is_plain => self.modes_of(&function.body),
                modes => {
                    let modes = modes.clone().unwrap_or_default();
                    self.fits(&function.body, &modes, None);
                    modes
                }
            };
        }
        for (position, param) in function.params.iter().enumerate().skip(function.captures) {
            let ty = &self.code.locals[param.0 as usize];
            let takes = match self.mark(*param) {
                // Those that call a method only know what the protocol says.
                None if self.is_method && index == 0 => self.is_owned(ty),
                None => continue,
                Some((Mark::Borrow, _)) => false,
                Some((Mark::Take, _)) => self.is_owned(ty),
                Some((Mark::TakeOwned, _)) => match ty {
                    Type::Con(_, parts) => parts.iter().any(|part| self.is_owned(part)),
                    Type::Prim(_) | Type::Var(_) => false,
                },
            };
            self.local[index].takes[position] = takes;
        }
    }

    fn mark(&self, local: LocalId) -> Option<(Mark, Span)> {
        self.code.declared.get(&local)?.mark
    }

    fn is_owned(&self, ty: &Type) -> bool {
        self.checker.is_owned(ty)
    }

    fn report(&mut self, diagnostic: Diagnostic) {
        if !self.trusted {
            let span = diagnostic.labels[0].span;
            self.found.entry((span.start, span.end)).or_insert(diagnostic);
        }
    }

    /// Reports a type that would share an owned value.
    fn sharing(&mut self, ty: &Type, span: Span) {
        if !self.trusted && !matches!(ty, Type::Prim(_)) && self.is_owned(ty) {
            let state = self.checker.state;
            let Some((holder, owned)) = state.sharing(ty) else { return };
            let is_lazy = state.is_lazy_type(&holder);
            let (holder, owned) = (state.show_type(&holder), state.show_type(&owned));
            let message = format!("a `{owned}` can't be in something that is shared");
            let label = match is_lazy {
                true => "each use of a lazy value shares it".into(),
                false => format!("this has a `{holder}`"),
            };
            let note = format!(
                "a `{owned}` has one owner, which a local, record, variant or tuple can be"
            );
            self.report(Diagnostic::at(span, message, label).note(note));
        }
    }

    fn path(&self, local: LocalId, path: &[(usize, usize)]) -> Path {
        let (root, start) = match self.aliases.get(&local) {
            Some((root, start)) => (*root, start.clone()),
            None => (Root::Local(local), Vec::new()),
        };
        (root, start.into_iter().chain(path.iter().copied()).collect())
    }

    fn name(&self, root: Root) -> String {
        let name = match root {
            Root::Local(local) => {
                self.code.names.get(local.0 as usize).cloned().unwrap_or_default()
            }
            Root::Global(id) => self.checker.state.def(id).name.clone(),
            Root::Shared => return "a shared value".into(),
        };
        // The reader and macros make names that no program has.
        match name.is_empty() || name.contains("__") {
            true => "this value".into(),
            false => format!("`{name}`"),
        }
    }

    /// Something uses a value. What isn't owned itself is there even if a part of it is gone.
    fn look(&mut self, (root, path): &Path, span: Span, whole: bool) {
        let Some(gone) = &self.flow else { return };
        let overlaps = |(other, gone): &&Path| {
            other == root && (path.starts_with(gone) || (whole && gone.starts_with(path)))
        };
        let Some(place) = gone.keys().find(overlaps) else { return };
        let (part, Gone { span: at, how }) = (place.1.len() > path.len(), gone[place].clone());
        if self.ask(&how) {
            return;
        }
        let name = self.name(*root);
        let what = if part { format!("a part of {name}") } else { name };
        let diagnostic =
            Diagnostic::at(span, format!("{what} is used after it was given away"), "used here")
                .label(at, how.text)
                .note("it has one owner at a time, and that is no longer this code");
        self.report(with_note(diagnostic, how.note));
    }

    /// Requires the parameter that would take over a value to borrow it instead, if there is
    /// one that can still be required to.
    fn ask(&mut self, how: &How) -> bool {
        let Some((param, index)) = how.asks.filter(|_| !self.trusted) else { return false };
        let mut params = vec![Param::default(); index + 1];
        params[index].borrows = true;
        self.require(param, &Modes::function(params, Modes::Plain));
        true
    }

    fn require(&mut self, param: LocalId, expected: &Modes) {
        let ty = &self.code.locals[param.0 as usize];
        let params = &self.code.functions[self.index].params;
        let position = params.iter().position(|p| *p == param).expect("it is a parameter");
        let needs = &mut self.local[self.index].needs[position];
        let new = self.checker.require(ty, needs, expected);
        if *needs != new {
            *needs = new.clone();
            self.modes.insert(param, new);
            self.asked = true;
        }
    }

    fn take(&mut self, place: Path, span: Span, how: &How) {
        self.look(&place, span, true);
        let is_param = |local| self.code.functions[self.index].params.contains(&local);
        let borrowed = match place.0 {
            Root::Local(local) if is_param(local) => match self.mark(local) {
                Some((Mark::Borrow, span)) => Some(Some(span)),
                _ => None,
            },
            Root::Local(_) => None,
            Root::Global(_) | Root::Shared => Some(None),
        };
        if borrowed.is_some() && self.ask(how) {
            return;
        }
        let note = how.note.clone();
        if let Some(Some(borrowed)) = borrowed {
            let message = format!("{} can't be given away", self.name(place.0));
            let diagnostic = Diagnostic::at(span, message, how.text.clone())
                .label(borrowed, "this says that it is only borrowed");
            return self.report(with_note(diagnostic, note));
        }
        if let Root::Global(_) = place.0 {
            let message = format!("{} can't be given away", self.name(place.0));
            let diagnostic = Diagnostic::at(span, message, how.text.clone())
                .note("the value of a `def` stays there, so that others can use it later");
            return self.report(with_note(diagnostic, note));
        }
        if let Root::Shared = place.0 {
            let diagnostic =
                Diagnostic::at(span, "a shared value can't be given away", how.text.clone())
                    .note("`@` only borrows it, because others can still use it");
            return self.report(with_note(diagnostic, note));
        }
        if let Root::Local(local) = place.0
            && let Some(index) =
                self.code.functions[self.index].params.iter().position(|p| *p == local)
            && self.flow.is_some()
        {
            let is_lent = self.index == 0 && self.lent.get(index) == Some(&true);
            if is_lent && self.ask(how) {
                return;
            }
            self.local[self.index].takes[index] = true;
            self.why.entry((self.index, index)).or_insert(span);
            if is_lent {
                let message = format!("{} can't be given away", self.name(place.0));
                let diagnostic = Diagnostic::at(span, message, how.text.clone())
                    .note("the WIT world only lends it: there, the parameter is a `borrow`");
                self.report(diagnostic);
            }
        }
        if let Some(gone) = &mut self.flow {
            gone.entry(place).or_insert(Gone { span, how: how.clone() });
        }
    }

    /// What an expression names, if that has an owner.
    fn named(&self, expr: &Expr) -> Option<Path> {
        if !self.is_owned(&expr.ty) {
            return None;
        }
        match &expr.kind {
            ExprKind::Local(local, _) => Some(self.path(*local, &[])),
            ExprKind::Project(place) => Some(self.path(place.local, &place.path)),
            ExprKind::Value(id, _) => Some((Root::Global(*id), Vec::new())),
            _ if self.shared(expr).is_some() => Some((Root::Shared, Vec::new())),
            _ => None,
        }
    }

    /// What `@` is applied to, if that is a `Shared`.
    fn shared<'e>(&self, expr: &'e Expr) -> Option<&'e Expr> {
        let ExprKind::Call(Callee::Def(id), args) = &expr.kind else { return None };
        let state = self.checker.state;
        (state.core_def(SHARED_VALUE) == Some(state.origin(*id))).then(|| &args[0])
    }

    fn place(&mut self, place: &Place, span: Span) {
        if self.is_owned(&self.code.locals[place.local.0 as usize]) {
            self.look(&self.path(place.local, &place.path), span, false);
        }
    }

    /// Evaluates the parts of a call. What it borrows must still be there when it begins.
    fn operands(&mut self, all: &[Expr], want: &dyn Fn(usize) -> Option<How>) {
        let mut borrowed = Vec::new();
        for (index, expr) in all.iter().enumerate() {
            match want(index) {
                Some(how) => self.expr(expr, Want::Take(&how)),
                None => {
                    self.expr(expr, Want::Look);
                    borrowed.extend(self.named(expr).map(|place| (place, expr.span)));
                }
            }
        }
        for (place, span) in borrowed {
            self.look(&place, span, true);
        }
    }

    /// Reports a value with one owner that would become dynamic.
    fn not_dynamic(&mut self, ty: &Type, span: Span) {
        let ty = self.checker.state.show_type(ty);
        let message = format!("a `{ty}` can't be a dynamic value");
        let diagnostic = Diagnostic::at(span, message, "")
            .note("it has one owner, but a dynamic value can have several")
            .note(format!("a record with a `(Shared {ty})` can implement the protocol instead"));
        self.report(diagnostic);
    }

    /// Creates a function value. If it is only run once, it can hold owned values.
    fn closure(&mut self, expr: &Expr, once: Option<bool>) {
        let ExprKind::Closure(callee, captures) = &expr.kind else {
            return self.expr(expr, Want::Take(&GIVEN.into()));
        };
        if let Callee::Def(id) = callee {
            return self.misuse(*id, expr.span);
        }
        let Callee::Local(index) = *callee else { unreachable!() };
        for (position, capture) in captures.iter().enumerate() {
            if self.checker.has_function(&capture.ty) {
                let needs = self.local[index].needs(position);
                self.fits(capture, &needs, None);
            }
            let Some(place) = self.named(capture) else { continue };
            let takes = self.local[index].takes(position);
            match once {
                _ if self.trusted => self.look(&place, capture.span, true),
                Some(true) if !takes => self.look(&place, capture.span, true),
                Some(true) => self.take(place, capture.span, &GIVEN.into()),
                Some(false) => {
                    self.take(place, capture.span, &"a task takes it over here".into());
                }
                None if self.is_dynamic(capture) => self.not_dynamic(&capture.ty, capture.span),
                None => {
                    let name = self.name(place.0);
                    let message = format!("a function value can't hold {name}");
                    let ty = self.checker.state.show_type(&capture.ty);
                    let diagnostic = Diagnostic::at(capture.span, message, "made here")
                        .note(format!(
                            "a `{ty}` has one owner, but the function could be called again"
                        ))
                        .note("pass it as an argument, or use a loop");
                    self.report(diagnostic);
                }
            }
        }
    }

    /// Whether a value is what `dyn` was given.
    fn is_dynamic(&self, capture: &Expr) -> bool {
        let ExprKind::Local(local, _) = &capture.kind else { return false };
        self.code.names.get(local.0 as usize).is_some_and(|name| name == DYNAMIC)
    }

    fn misuse(&mut self, id: DefId, span: Span) {
        if let Some(misuse) = self.checker.known(id).misuse.clone() {
            let note = "it would share a value that has one owner, or use it twice";
            self.report(Diagnostic::at(span, &*misuse, "").note(note));
        }
    }

    /// The parameter that an expression names, if it has functions that can still be required
    /// to borrow.
    fn parameter(&self, expr: &Expr) -> Option<LocalId> {
        let ExprKind::Local(local, _) = &expr.kind else { return None };
        self.functions.get(local).copied()
    }

    /// What is known about functions in the value of an expression whose parts were checked.
    fn modes_of(&mut self, expr: &Expr) -> Modes {
        if !self.checker.has_function(&expr.ty) {
            return Modes::Plain;
        }
        match &expr.kind {
            ExprKind::Local(local, _) => self.modes.get(local).cloned().unwrap_or_default(),
            ExprKind::Project(place) => self.modes_at(place),
            ExprKind::Value(id, _) => self.checker.known(*id).ret.clone(),
            ExprKind::Closure(callee, captures) => {
                self.checker.function_modes(&self.known(*callee), &expr.ty, captures.len())
            }
            ExprKind::Call(callee, _) => self.known(*callee).ret,
            ExprKind::CallValue(all) => self.modes_of(&all[0]).ret(),
            ExprKind::Op(Op::Replace(held), _) => self.checker.replaced(*held, &expr.ty),
            ExprKind::Await(wait) => self.modes_of(&wait.call),
            ExprKind::Let(_, _, value) | ExprKind::Do(_, value) | ExprKind::Drop(_, value) => {
                self.modes_of(value)
            }
            ExprKind::If(_, then, other) => {
                let (then_modes, other_modes) = (self.modes_of(then), self.modes_of(other));
                match () {
                    _ if matches!(then.kind, ExprKind::Return(_) | ExprKind::Recur(..)) => {
                        other_modes
                    }
                    _ if matches!(other.kind, ExprKind::Return(_) | ExprKind::Recur(..)) => {
                        then_modes
                    }
                    _ if then_modes == other_modes => then_modes,
                    _ => {
                        self.fits(expr, &Modes::Plain, None);
                        Modes::Plain
                    }
                }
            }
            ExprKind::Make(case, all) => {
                let Type::Con(con, parts) = &expr.ty else { unreachable!() };
                let mut known = vec![Modes::Plain; parts.len()];
                match con {
                    Con::Option | Con::Result | Con::Tuple => {
                        for (index, value) in all.iter().enumerate() {
                            known[part_of(con, *case, index)] = self.modes_of(value);
                        }
                    }
                    _ => self.fits(expr, &Modes::Plain, None),
                }
                Modes::parts(known)
            }
            _ => {
                self.fits(expr, &Modes::Plain, None);
                Modes::Plain
            }
        }
    }

    fn known(&self, callee: Callee) -> Ownership {
        match callee {
            Callee::Def(id) => self.checker.known(id).clone(),
            Callee::Local(index) => self.local[index].clone(),
        }
    }

    /// What is known about functions in a part of a local.
    fn modes_at(&self, place: &Place) -> Modes {
        let state = self.checker.state;
        let mut ty = self.code.locals[place.local.0 as usize].clone();
        let mut modes = self.modes.get(&place.local).cloned().unwrap_or_default();
        for (case, index) in &place.path {
            modes = self.field(&ty, *case, *index, &modes);
            ty = match state.dynamic_protocol(&ty) {
                Some(_) => state.record(&ty).expect("it has methods")[*index].ty.clone(),
                None => {
                    let cases = Layouts::new(state).cases(&ty).expect("it has parts").cases;
                    cases[*case][*index].ty.clone()
                }
            };
        }
        modes
    }

    /// What is known about functions in a field, given what is about the whole value.
    fn field(&self, ty: &Type, case: usize, index: usize, whole: &Modes) -> Modes {
        let Type::Con(con, _) = ty else { unreachable!() };
        let Con::Named(named) = con else { return whole.part(part_of(con, case, index)) };
        let fields = match &self.checker.state.type_def(named.id).kind {
            TypeKind::Record(fields) => fields,
            TypeKind::Variant(cases) => &cases[case].fields,
        };
        fields[index].modes.substitute(&fields[index].ty, whole)
    }

    /// Checks that functions in a value do what is expected where it goes. `place` is where
    /// that was declared, with what it is.
    fn fits(&mut self, expr: &Expr, expected: &Modes, place: Option<(Span, &str)>) {
        if !self.checker.has_function(&expr.ty) {
            return;
        }
        match &expr.kind {
            ExprKind::Let(_, _, value) | ExprKind::Do(_, value) | ExprKind::Drop(_, value) => {
                self.fits(value, expected, place);
            }
            ExprKind::If(_, then, other) => {
                self.fits(then, expected, place);
                self.fits(other, expected, place);
            }
            ExprKind::Loop(l) => self.fits(&l.body, expected, place),
            // These have no value here.
            ExprKind::Return(_) | ExprKind::Recur(..) => {}
            ExprKind::Make(case, all) => {
                for (index, value) in all.iter().enumerate() {
                    let expected = self.field(&expr.ty, *case, index, expected);
                    self.fits(value, &expected, place);
                }
            }
            ExprKind::Array(all) => {
                all.iter().for_each(|value| self.fits(value, &expected.part(0), place));
            }
            // What an operation is given was compared with nothing being known.
            ExprKind::Op(..) if *expected == Modes::Plain => {}
            _ => {
                let mut given = self.modes_of(expr);
                let Err(clash) = self.checker.compare(&expr.ty, &given, expected) else { return };
                if let Some(param) = self.parameter(expr).filter(|_| !self.trusted) {
                    self.require(param, expected);
                    given = self.modes_of(expr);
                    if self.checker.compare(&expr.ty, &given, expected).is_ok() {
                        return;
                    }
                }
                self.clash(expr, &given, expected, clash, place);
            }
        }
    }

    fn clash(
        &mut self,
        expr: &Expr,
        given: &Modes,
        expected: &Modes,
        clash: Clash,
        place: Option<(Span, &str)>,
    ) {
        let state = self.checker.state;
        let name = match &expr.kind {
            ExprKind::Closure(Callee::Def(id), _) => format!("`{}`", state.def(*id).name),
            ExprKind::Local(local, _) => match self.name(Root::Local(*local)) {
                name if name == "this value" => "this function".into(),
                name => name,
            },
            _ => "this function".into(),
        };
        let [shown, wanted] = [given, expected].map(|modes| state.show_modes(&expr.ty, modes));
        let mut diagnostic = match clash.takes {
            Some(index) => {
                let message = format!("{name} takes over an argument that is only lent to it");
                let mut diagnostic = Diagnostic::at(expr.span, message, "given here");
                if let ExprKind::Closure(callee, captures) = &expr.kind {
                    let index = index + captures.len();
                    let why = match *callee {
                        Callee::Local(local) => self.why.get(&(local, index)).copied(),
                        Callee::Def(id) => state.def(id).param_spans.get(index).copied(),
                    };
                    if let Some(why) = why {
                        let label = match callee {
                            Callee::Local(_) => "given away here",
                            Callee::Def(_) => "this is taken over",
                        };
                        diagnostic = diagnostic.label(why, label);
                    }
                }
                diagnostic
            }
            None => {
                let message = format!("{name} doesn't fit, because of what functions borrow");
                Diagnostic::at(expr.span, message, "given here")
            }
        };
        if let Some((span, label)) = place {
            let label = if clash.takes.is_some() { label } else { "declared here" };
            diagnostic = diagnostic.label(span, label);
        }
        self.report(diagnostic.note(format!("expected `{wanted}`, found `{shown}`")));
    }

    fn expr(&mut self, expr: &Expr, want: Want) {
        self.sharing(&expr.ty, expr.span);
        if let Some(shared) = self.shared(expr) {
            self.expr(shared, Want::Look);
        }
        if let Some(place) = self.named(expr) {
            return match want {
                Want::Look => self.look(&place, expr.span, true),
                Want::Take(how) => self.take(place, expr.span, how),
            };
        }
        match &expr.kind {
            ExprKind::Project(place) | ExprKind::Matches(place, _) => self.place(place, expr.span),
            ExprKind::Op(Op::Finally, all) => {
                all.iter().for_each(|part| self.closure(part, Some(true)));
            }
            ExprKind::Op(op, all) => {
                self.operands(all, &|index| (!op.borrows(index)).then(|| GIVEN.into()));
                let expected = match op {
                    // What replaces an import must do the same with its arguments.
                    Op::Replace(held) => self.checker.replaced(*held, &all[0].ty),
                    _ => Modes::Plain,
                };
                all.iter().for_each(|part| self.fits(part, &expected, None));
            }
            ExprKind::Call(callee, all) => self.call(*callee, all, expr.span),
            ExprKind::CallValue(all) => self.call_value(all),
            ExprKind::Closure(..) => self.closure(expr, None),
            ExprKind::Make(_, all) | ExprKind::Array(all) => {
                self.operands(all, &|_| Some("put into another value here".into()));
            }
            ExprKind::Let(local, value, body) => {
                match self.named(value) {
                    // Another name for the same thing.
                    Some(place) => {
                        self.sharing(&value.ty, value.span);
                        if let Some(shared) = self.shared(value) {
                            self.expr(shared, Want::Look);
                        }
                        self.look(&place, value.span, true);
                        self.aliases.insert(*local, place);
                    }
                    None => {
                        self.expr(value, Want::Take(&GIVEN.into()));
                        self.forget(&BTreeSet::from([*local]));
                    }
                }
                if self.checker.has_function(&value.ty) {
                    let modes = match self.code.declared.get(local) {
                        Some(Declared { modes: Some(modes), .. }) => {
                            self.fits(value, modes, None);
                            modes.clone()
                        }
                        _ => {
                            if let Some(param) = self.parameter(value) {
                                self.functions.insert(*local, param);
                            }
                            self.modes_of(value)
                        }
                    };
                    self.modes.insert(*local, modes);
                }
                self.expr(body, want);
            }
            ExprKind::Do(first, last) => {
                first.iter().for_each(|expr| self.expr(expr, Want::Look));
                self.expr(last, want);
            }
            ExprKind::If(condition, then, other) => {
                self.expr(condition, Want::Look);
                let before = self.flow.clone();
                self.expr(then, want);
                let after = std::mem::replace(&mut self.flow, before);
                self.expr(other, want);
                match (&mut self.flow, after) {
                    (Some(flow), Some(after)) => {
                        after.into_iter().for_each(|(path, gone)| {
                            flow.entry(path).or_insert(gone);
                        });
                    }
                    (flow @ None, after) => *flow = after,
                    (Some(_), None) => {}
                }
            }
            ExprKind::Loop(l) => {
                let mut kept: BTreeSet<_> = l.params.iter().copied().collect();
                changed_params(&l.body, l.id, &mut kept);
                for (param, value) in l.params.iter().zip(&l.values) {
                    match self.named(value) {
                        // It stays the same.
                        Some(place) if kept.contains(param) => {
                            self.look(&place, value.span, true);
                            self.aliases.insert(*param, place);
                        }
                        _ => self.expr(value, Want::Take(&AGAIN.into())),
                    }
                    if self.checker.has_function(&value.ty) {
                        let modes = match self.code.declared.get(param) {
                            Some(Declared { modes: Some(modes), .. }) => modes.clone(),
                            _ if kept.contains(param) => self.modes_of(value),
                            _ => Modes::Plain,
                        };
                        self.fits(value, &modes, None);
                        self.modes.insert(*param, modes);
                    }
                }
                let (mut used, mut new) = (BTreeSet::new(), BTreeSet::new());
                locals_in(&l.body, &mut used, &mut new);
                if !l.values.is_empty() {
                    self.forget(&l.params.iter().copied().collect());
                }
                let gone = self.flow.iter().flat_map(|flow| flow.keys().cloned()).collect();
                self.loops.insert(l.id, (new, gone));
                self.expr(&l.body, want);
            }
            ExprKind::Recur(id, params, all) => {
                let (mut again, mistakes) = (BTreeSet::new(), self.found.len());
                for (param, value) in params.iter().zip(all) {
                    match (&value.kind, self.named(value)) {
                        (ExprKind::Local(local, _), Some(place)) if local == param => {
                            self.look(&place, value.span, true);
                        }
                        _ => {
                            self.expr(value, Want::Take(&AGAIN.into()));
                            again.insert(*param);
                        }
                    }
                    let modes = self.modes.get(param).cloned().unwrap_or_default();
                    self.fits(value, &modes, None);
                }
                let (new, before) = &self.loops[id];
                let is_lost = |(path, _): &(&Path, &Gone)| match path.0 {
                    _ if before.contains(path) => false,
                    Root::Local(local) => !new.contains(&local) && !again.contains(&local),
                    Root::Global(_) | Root::Shared => false,
                };
                let lost = self.flow.iter().flatten().find(is_lost);
                if let Some((path, gone)) = lost
                    && self.found.len() == mistakes
                {
                    let message = format!("{} is given away in a loop", self.name(path.0));
                    let Gone { span, how } = gone.clone();
                    if !self.ask(&how) {
                        let diagnostic = Diagnostic::at(span, message, how.text)
                            .label(expr.span, "the loop repeats here")
                            .note("it would no longer be there the next time");
                        self.report(with_note(diagnostic, how.note));
                    }
                }
                self.flow = None;
            }
            ExprKind::Await(wait) => self.expr(&wait.call, want),
            ExprKind::Return(value) => {
                self.expr(value, Want::Take(&"returned here".into()));
                let modes = self.local[self.index].ret.clone();
                self.fits(value, &modes, None);
                self.flow = None;
            }
            ExprKind::Drop(_, value) => self.expr(value, want),
            ExprKind::Dynamic(..) => unreachable!("this comes before `lower`"),
            ExprKind::Unit
            | ExprKind::Bool(_)
            | ExprKind::Char(_)
            | ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::String(_)
            | ExprKind::Local(..)
            | ExprKind::Value(..)
            | ExprKind::Import(..) => {}
        }
    }

    fn call_value(&mut self, all: &[Expr]) {
        let modes = self.modes_of(&all[0]);
        let param = self.parameter(&all[0]);
        let how = |index: usize| {
            let ty = &all[index].ty;
            if index == 0 || modes.param(index - 1).borrows || !self.checker.is_owned(ty) {
                return None;
            }
            // Say how its type would have to be.
            let mut params = vec![Param::default(); index];
            params[index - 1].borrows = true;
            let borrows = Modes::function(params, Modes::Plain);
            let borrows = self.checker.require(&all[0].ty, &modes, &borrows);
            let ty = self.checker.state.show_modes(&all[0].ty, &borrows);
            Some(How {
                text: "a function that isn't known takes it over here".into(),
                asks: param.map(|param| (param, index - 1)),
                note: Some(format!("a function that only borrows it has the type `{ty}`")),
            })
        };
        let hows: Vec<_> = (0..all.len()).map(how).collect();
        self.operands(all, &|index| hows[index].clone());
        for (index, value) in all.iter().enumerate().skip(1) {
            self.fits(value, &modes.param(index - 1).modes, None);
        }
    }

    /// Locals get new values.
    fn forget(&mut self, locals: &BTreeSet<LocalId>) {
        if let Some(flow) = &mut self.flow {
            flow.retain(|(root, _), _| !matches!(root, Root::Local(l) if locals.contains(l)));
        }
    }

    fn call(&mut self, callee: Callee, all: &[Expr], span: Span) {
        let state = self.checker.state;
        let Callee::Def(id) = callee else {
            let Callee::Local(index) = callee else { unreachable!() };
            let known = self.local[index].clone();
            self.operands(all, &|i| known.takes(i).then(|| GIVEN.into()));
            for (i, value) in all.iter().enumerate() {
                self.fits(value, &known.needs(i), None);
            }
            return;
        };
        let origin = state.origin(id);
        if state.core_def("lazy-value") == Some(origin) {
            // If this is wrong, so is its definition.
            return;
        }
        let is_one = |names: &[&str]| {
            state.is_library(origin) && names.iter().any(|n| state.core_def(n) == Some(origin))
        };
        let once = if is_one(NOW) {
            Some(true)
        } else if is_one(ONCE) {
            Some(false)
        } else {
            None
        };
        if once.is_some() {
            return all.iter().for_each(|part| match part.kind {
                ExprKind::Closure(..) => self.closure(part, once),
                _ => self.expr(part, Want::Look),
            });
        }
        let checker = self.checker;
        if state.makes_dynamic(origin)
            && let [value] = all
            && self.is_owned(&value.ty)
        {
            self.not_dynamic(&value.ty, span);
            return self.expr(value, Want::Take(&GIVEN.into()));
        }
        let known = checker.known(id);
        let Def { name, param_spans, .. } = state.def(id);
        let mistakes = self.found.len();
        self.operands(all, &|i| {
            known.takes(i).then(|| format!("`{name}` takes it over here").into())
        });
        let label = format!("what `{name}` gives to this is only lent");
        for (i, value) in all.iter().enumerate() {
            let place = param_spans.get(i).map(|span| (*span, &*label));
            self.fits(value, &known.needs(i), place);
        }
        if self.found.len() == mistakes {
            self.misuse(id, span);
        }
    }
}

/// Which argument of a type that isn't defined the type of a field is.
fn part_of(con: &Con, case: usize, index: usize) -> usize {
    match con {
        Con::Result => case,
        Con::Tuple => index,
        _ => 0,
    }
}

fn with_note(diagnostic: Diagnostic, note: Option<String>) -> Diagnostic {
    match note {
        Some(note) => diagnostic.note(note),
        None => diagnostic,
    }
}

/// Leaves the parameters of a loop that are the same each time.
fn changed_params(expr: &Expr, id: LoopId, kept: &mut BTreeSet<LocalId>) {
    if let ExprKind::Recur(other, params, all) = &expr.kind
        && *other == id
    {
        for (param, value) in params.iter().zip(all) {
            if !matches!(value.kind, ExprKind::Local(local, _) if local == *param) {
                kept.remove(param);
            }
        }
    }
    expr.parts(&mut |part| changed_params(part, id, kept));
}
