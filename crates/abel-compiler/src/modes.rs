//! Which arguments functions borrow, as a tree beside a type.
//!
//! A type says nothing about this, and two types that differ only in it are equal. `Modes`
//! has what `^:borrow` marks in a type, or what the pass that checks owners found out. It has
//! the shape of its type, except that a part in which nothing is borrowed is `Plain`.

use crate::quote::core_name;
use crate::resolve::suspending_result;
use crate::state::State;
use crate::types::{Con, Type};
use abel_syntax::{Diagnostic, Form, Kind, Span};
use serde::{Deserialize, Serialize};
use std::sync::Arc;

/// What is written before a parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Mark {
    /// The function only borrows it.
    Borrow,
    /// The function takes it over.
    Take,
    /// It does if the type of the argument is applied to one whose values have one owner.
    /// Only the library can say this.
    TakeOwned,
}

impl Mark {
    fn name(self) -> &'static str {
        match self {
            Mark::Borrow => "borrow",
            Mark::Take => "take",
            Mark::TakeOwned => "take-owned",
        }
    }
}

/// What a parameter or another local was declared with.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Declared {
    pub mark: Option<(Mark, Span)>,
    /// What its type says about functions in it, if it has an annotation.
    pub modes: Option<Modes>,
}

impl Declared {
    /// What it says about a parameter of a function value.
    pub(crate) fn param(&self) -> Param {
        let borrows = matches!(self.mark, Some((Mark::Borrow, _)));
        Param { borrows, modes: self.modes.clone().unwrap_or_default() }
    }
}

/// What the functions in a value of some type borrow.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub enum Modes {
    /// All of them take over their arguments.
    #[default]
    Plain,
    Fn(Arc<[Param]>, Arc<Modes>),
    /// For any other type, what its arguments say.
    Parts(Arc<[Modes]>),
}

/// A parameter of a function value.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct Param {
    pub borrows: bool,
    pub modes: Modes,
}

impl Modes {
    pub fn function(params: Vec<Param>, ret: Modes) -> Self {
        match ret == Modes::Plain && params.iter().all(|param| *param == Param::default()) {
            true => Modes::Plain,
            false => Modes::Fn(params.into(), ret.into()),
        }
    }

    pub fn parts(parts: Vec<Modes>) -> Self {
        match parts.iter().all(|part| *part == Modes::Plain) {
            true => Modes::Plain,
            false => Modes::Parts(parts.into()),
        }
    }

    pub fn param(&self, index: usize) -> Param {
        match self {
            Modes::Fn(params, _) => params.get(index).cloned().unwrap_or_default(),
            _ => Param::default(),
        }
    }

    pub fn ret(&self) -> Modes {
        match self {
            Modes::Fn(_, ret) => (**ret).clone(),
            _ => Modes::Plain,
        }
    }

    pub fn part(&self, index: usize) -> Modes {
        match self {
            Modes::Parts(parts) => parts.get(index).cloned().unwrap_or_default(),
            _ => Modes::Plain,
        }
    }

    /// Reads what a type says that was written, which must be a valid one.
    pub fn read(form: &Form) -> Self {
        let Some([head, args @ ..]) = form.list() else { return Modes::Plain };
        if head.symbol().and_then(core_name) == Some("Fn")
            && let [Form { kind: Kind::Vector(params), .. }, ret] = args
        {
            let params = params.iter().map(|form| Param {
                borrows: matches!(mark(form), Ok(Some((Mark::Borrow, _)))),
                modes: Modes::read(form),
            });
            let ret = Modes::read(suspending_result(ret).unwrap_or(ret));
            return Modes::function(params.collect(), ret);
        }
        Modes::parts(args.iter().map(Modes::read).collect())
    }

    /// What a type that has variables says, given what is known about each variable's type.
    pub fn substitute(&self, ty: &Type, args: &Modes) -> Self {
        if *args == Modes::Plain {
            return self.clone();
        }
        match ty {
            Type::Prim(_) => Modes::Plain,
            Type::Var(index) => args.part(*index as usize),
            Type::Con(Con::Fn, parts) => {
                let [params @ .., ret, _] = &**parts else { unreachable!() };
                let params = params.iter().enumerate().map(|(index, ty)| {
                    let Param { borrows, modes } = self.param(index);
                    Param { borrows, modes: modes.substitute(ty, args) }
                });
                Modes::function(params.collect(), self.ret().substitute(ret, args))
            }
            Type::Con(_, parts) => {
                let parts = parts.iter().enumerate();
                Modes::parts(parts.map(|(i, ty)| self.part(i).substitute(ty, args)).collect())
            }
        }
    }
}

/// Finds the mark of a parameter. Every form that can have metadata comes by here, so this also
/// checks that all of it means something.
pub fn mark(form: &Form) -> Result<Option<(Mark, Span)>, Diagnostic> {
    crate::meta::check(form)?;
    let mut found: Option<(Mark, Span)> = None;
    for property in crate::meta::properties(form).filter(|property| property.is_set()) {
        let all = [Mark::Borrow, Mark::Take, Mark::TakeOwned];
        let Some(mark) = all.into_iter().find(|mark| property.is(mark.name())) else { continue };
        let own = property.key.span;
        if let Some((first, span)) = found {
            let message = format!("this has `^:{}` already", first.name());
            return Err(Diagnostic::at(own, message, "remove one of them").label(span, ""));
        }
        found = Some((mark, own));
    }
    Ok(found)
}

/// Reports a mark on something that isn't a parameter.
pub fn no_mark(form: &Form) -> Result<(), Diagnostic> {
    let Some((mark, span)) = mark(form)? else { return Ok(()) };
    let message = format!("`^:{}` is only for parameters", mark.name());
    Err(Diagnostic::at(span, message, "remove this")
        .note("such as `(defn f [^:borrow item] ...)` or `(Fn [^:borrow a] b)`")
        .note("anything else always owns what it has"))
}

impl State {
    /// Writes a type with what its functions borrow.
    pub fn show_modes(&self, ty: &Type, modes: &Modes) -> String {
        write_modes(ty, modes, &|ty| self.show_type(ty))
    }
}

/// Writes a type, given how to write one in which nothing is marked.
pub(crate) fn write_modes(ty: &Type, modes: &Modes, write: &dyn Fn(&Type) -> String) -> String {
    let (Type::Con(con, parts), false) = (ty, *modes == Modes::Plain) else { return write(ty) };
    if let (Con::Fn, [params @ .., ret, suspension]) = (con, &**parts) {
        let params = params.iter().enumerate().map(|(index, ty)| {
            let Param { borrows, modes } = modes.param(index);
            let mark = if borrows { "^:borrow " } else { "" };
            format!("{mark}{}", write_modes(ty, &modes, write))
        });
        let rest = [write_modes(ret, &modes.ret(), write), suspension.to_string()];
        return con.show(&params.chain(rest).collect::<Vec<_>>());
    }
    let parts = parts.iter().enumerate().map(|(i, ty)| write_modes(ty, &modes.part(i), write));
    con.show(&parts.collect::<Vec<_>>())
}
