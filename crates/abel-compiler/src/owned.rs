//! Checks values that have one owner.
//!
//! At run time such values are counted like others, so a function that only looks at one can
//! be given a reference of its own, and calls work the same way for all. This pass makes
//! sure that nobody gives one away twice, or uses it after that. It follows the code in
//! the order in which it runs and keeps track of what has been given away.
//!
//! A function takes over an argument if it gives it away in turn, and otherwise only
//! borrows it. Programs don't say which: `Checker::settle` finds out, starting with the
//! assumption that everything is borrowed.

use crate::ir::{Callee, Code, Expr, ExprKind, LoopId, Place};
use crate::layout::Layouts;
use crate::op::Op;
use crate::own::locals_in;
use crate::state::{Def, DefKind, State};
use crate::types::{Con, Type};
use crate::{DefId, LocalId};
use abel_syntax::{Diagnostic, Kind, Span};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::Arc;

/// The mark of a type whose values have one owner.
pub(crate) const OWNED: &str = "owned";
/// The mark of a library function that does with owned values what others can't.
const TRUSTED: &str = "trusted";
/// The mark of such a function that takes over its arguments.
const TAKES: &str = "takes";

/// The same if the type of an argument is applied to one whose values have one owner.
const TAKES_OWNED: &str = "takes-owned";

/// The library function that borrows what a `Shared` holds.
pub(crate) const SHARED_VALUE: &str = "shared-value";

/// Library functions that run a function they are given before they return.
const NOW: &[&str] = &["with-scope*", "par*", "select*", "select-start"];
/// Library functions that run it once, at some time.
const ONCE: &[&str] = &["spawn*", "par-start", "par-try"];

/// Whether a definition's name has a mark such as `^:private`.
pub(crate) fn has_mark(form: &abel_syntax::Form, mark: &str) -> bool {
    let name = form.list().and_then(|items| items.get(1));
    let is_mark =
        |meta: &abel_syntax::Form| matches!(&meta.kind, Kind::Keyword(k) if *k.name == *mark);
    name.is_some_and(|name| name.meta.iter().any(is_mark))
}

impl State {
    /// Whether values of a type have one owner.
    pub fn is_owned(&self, ty: &Type) -> bool {
        self.holds_owned(ty, &mut HashSet::new())
    }

    fn holds_owned(&self, ty: &Type, seen: &mut HashSet<Type>) -> bool {
        let Type::Con(con, parts) = ty else { return false };
        match con {
            Con::Fn | Con::String | Con::Suspension(_) => false,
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
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct Ownership {
    /// Which arguments it takes over, if any.
    pub takes: Vec<bool>,
    /// Why a library function can't be used for its types.
    pub misuse: Option<Arc<str>>,
}

impl Ownership {
    fn takes(&self, index: usize) -> bool {
        self.takes.get(index).copied().unwrap_or(false)
    }

    /// Makes one that takes nothing equal to one that was never set.
    pub fn normal(mut self) -> Self {
        if !self.takes.contains(&true) {
            self.takes.clear();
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
    /// Says so in a message.
    how: String,
}

/// What has been given away, or nothing in code that isn't reached.
type Flow = Option<BTreeMap<Path, Gone>>;

/// What is done with a value.
#[derive(Clone, Copy)]
enum Want<'a> {
    Look,
    Take(&'a str),
}

/// What is wrong in a definition.
type Mistakes = (DefId, Vec<Diagnostic>);

const GIVEN: &str = "given away here";

pub(crate) struct Checker<'a> {
    state: &'a State,
    known: HashMap<DefId, Ownership>,
    owned: RefCell<HashMap<Type, bool>>,
}

impl<'a> Checker<'a> {
    pub fn new(state: &'a State) -> Self {
        Self { state, known: HashMap::new(), owned: RefCell::default() }
    }

    /// Finds out what functions do with their arguments. Returns those for which that is new,
    /// and the mistakes in each.
    pub fn settle(mut self, ids: &BTreeSet<DefId>) -> (Vec<(DefId, Ownership)>, Vec<Mistakes>) {
        let codes: Vec<_> =
            ids.iter().filter_map(|id| Some((*id, code(self.state.def(*id))?))).collect();
        self.known.extend(codes.iter().map(|(id, _)| (*id, Ownership::default())));
        loop {
            let mut is_done = true;
            for (id, code) in &codes {
                let (new, _) = self.function(Some(*id), code);
                if self.known[id] != new {
                    self.known.insert(*id, new);
                    is_done = false;
                }
            }
            if is_done {
                break;
            }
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
    pub fn entry(&self, code: &Code) -> Vec<Diagnostic> {
        self.function(None, code).1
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
                || id.is_some_and(|id| self.state.is_derived(self.state.origin(id))),
            is_value: def.is_some_and(|def| def.class == crate::state::Class::Value),
            lent: def.map_or(&[], |def| &def.borrows),
            local: vec![Vec::new(); code.functions.len()],
            index: 0,
            flow: None,
            aliases: HashMap::new(),
            loops: HashMap::new(),
            found: BTreeMap::new(),
        };
        // A function's own local functions can call each other too.
        loop {
            let before = walk.local.clone();
            walk.found.clear();
            for index in (0..code.functions.len()).rev() {
                walk.function(index, shows && index == 0);
            }
            if walk.local == before {
                break;
            }
        }
        let mut takes = walk.local.swap_remove(0);
        let mut found: Vec<_> = walk.found.into_values().collect();
        if is_marked(TAKES) {
            let owned = |l: &LocalId| self.is_owned(&code.locals[l.0 as usize]);
            takes = code.functions[0].params.iter().map(owned).collect();
        }
        if is_marked(TAKES_OWNED) {
            let holds_owned = |l: &LocalId| match &code.locals[l.0 as usize] {
                Type::Con(_, parts) => parts.iter().any(|part| self.is_owned(part)),
                Type::Prim(_) | Type::Var(_) => false,
            };
            takes = code.functions[0].params.iter().map(holds_owned).collect();
        }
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
        (Ownership { takes, misuse }.normal(), found)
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
    /// Which parameters a WIT world only lends the definition.
    lent: &'b [bool],
    /// Which parameters each of the definition's functions takes over.
    local: Vec<Vec<bool>>,
    index: usize,
    flow: Flow,
    /// Locals that are other names for something.
    aliases: HashMap<LocalId, Path>,
    /// For each loop, the locals that are new each time, and what was gone before it.
    loops: HashMap<LoopId, (BTreeSet<LocalId>, BTreeSet<Path>)>,
    /// Mistakes by where they are.
    found: BTreeMap<(u32, u32), Diagnostic>,
}

impl Walk<'_, '_> {
    fn function(&mut self, index: usize, shows: bool) {
        let function = &self.code.functions[index];
        self.index = index;
        self.local[index].resize(function.params.len(), false);
        self.flow = Some(BTreeMap::new());
        self.aliases.clear();
        self.loops.clear();
        if let ExprKind::Import(_, borrows) = &function.body.kind {
            let owned = |l: &LocalId| self.is_owned(&self.code.locals[l.0 as usize]);
            let params = function.params.iter().zip(&**borrows);
            self.local[index] = params.map(|(l, borrows)| owned(l) && !borrows).collect();
            return;
        }
        for param in &function.params {
            self.sharing(&self.code.locals[param.0 as usize], function.body.span);
        }
        // What is only shown stays where it is.
        let want = match function.body.kind {
            ExprKind::Value(_) if shows => Want::Look,
            _ => Want::Take(if self.is_value && index == 0 {
                "defined as this"
            } else {
                "returned here"
            }),
        };
        self.expr(&function.body, want);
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
        let (part, Gone { span: at, how }) = (place.1.len() > path.len(), &gone[place]);
        let name = self.name(*root);
        let what = if part { format!("a part of {name}") } else { name };
        let diagnostic =
            Diagnostic::at(span, format!("{what} is used after it was given away"), "used here")
                .label(*at, how.clone())
                .note("it has one owner at a time, and that is no longer this code");
        self.report(diagnostic);
    }

    fn take(&mut self, place: Path, span: Span, how: &str) {
        self.look(&place, span, true);
        if let Root::Global(_) = place.0 {
            let message = format!("{} can't be given away", self.name(place.0));
            let diagnostic = Diagnostic::at(span, message, how)
                .note("the value of a `def` stays there, so that others can use it later");
            return self.report(diagnostic);
        }
        if let Root::Shared = place.0 {
            let diagnostic = Diagnostic::at(span, "a shared value can't be given away", how)
                .note("`@` only borrows it, because others can still use it");
            return self.report(diagnostic);
        }
        if let Root::Local(local) = place.0
            && let Some(index) =
                self.code.functions[self.index].params.iter().position(|p| *p == local)
            && self.flow.is_some()
        {
            self.local[self.index][index] = true;
            if self.index == 0 && self.lent.get(index) == Some(&true) {
                let message = format!("{} can't be given away", self.name(place.0));
                let diagnostic = Diagnostic::at(span, message, how)
                    .note("the WIT world only lends it: there, the parameter is a `borrow`");
                self.report(diagnostic);
            }
        }
        if let Some(gone) = &mut self.flow {
            gone.entry(place).or_insert(Gone { span, how: how.to_owned() });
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
            ExprKind::Value(id) => Some((Root::Global(*id), Vec::new())),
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
    fn operands(&mut self, all: &[Expr], want: &dyn Fn(usize) -> Option<String>) {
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

    /// Creates a function value. If it is only run once, it can hold owned values.
    fn closure(&mut self, expr: &Expr, once: Option<bool>) {
        let ExprKind::Closure(callee, captures) = &expr.kind else {
            return self.expr(expr, Want::Take(GIVEN));
        };
        if let Callee::Def(id) = callee {
            return self.misuse(*id, expr.span);
        }
        let Callee::Local(index) = *callee else { unreachable!() };
        for (position, capture) in captures.iter().enumerate() {
            let Some(place) = self.named(capture) else { continue };
            let takes = self.local[index].get(position).copied().unwrap_or(false);
            match once {
                _ if self.trusted => self.look(&place, capture.span, true),
                Some(true) if !takes => self.look(&place, capture.span, true),
                Some(true) => self.take(place, capture.span, GIVEN),
                Some(false) => self.take(place, capture.span, "a task takes it over here"),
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

    fn misuse(&mut self, id: DefId, span: Span) {
        if let Some(misuse) = self.checker.known(id).misuse.clone() {
            let note = "it would share a value that has one owner, or use it twice";
            self.report(Diagnostic::at(span, &*misuse, "").note(note));
        }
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
            }
            ExprKind::Call(callee, all) => self.call(*callee, all, expr.span),
            ExprKind::CallValue(all) => self.operands(all, &|index| {
                (index > 0).then(|| "a function that isn't known takes it over here".into())
            }),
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
                        self.expr(value, Want::Take(GIVEN));
                        self.forget(&BTreeSet::from([*local]));
                    }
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
                        _ => self.expr(value, Want::Take("the loop takes it over here")),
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
                            self.expr(value, Want::Take("the loop takes it over here"));
                            again.insert(*param);
                        }
                    }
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
                    let diagnostic = Diagnostic::at(gone.span, message, gone.how.clone())
                        .label(expr.span, "the loop repeats here")
                        .note("it would no longer be there the next time");
                    self.report(diagnostic);
                }
                self.flow = None;
            }
            ExprKind::Await(wait) => self.expr(&wait.call, want),
            ExprKind::Return(value) => {
                self.expr(value, Want::Take("returned here"));
                self.flow = None;
            }
            ExprKind::Drop(_, value) => self.expr(value, want),
            ExprKind::Unit
            | ExprKind::Bool(_)
            | ExprKind::Char(_)
            | ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::String(_)
            | ExprKind::Local(..)
            | ExprKind::Value(_)
            | ExprKind::Import(..) => {}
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
            let takes = self.local[index].clone();
            return self.operands(all, &|i| {
                takes.get(i).is_some_and(|takes| *takes).then(|| GIVEN.into())
            });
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
        let known = self.checker.known(id);
        let name = &state.def(id).name;
        let mistakes = self.found.len();
        self.operands(all, &|i| known.takes(i).then(|| format!("`{name}` takes it over here")));
        if self.found.len() == mistakes {
            self.misuse(id, span);
        }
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
