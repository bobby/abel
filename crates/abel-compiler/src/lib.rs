//! The compiler, from syntax to a core WebAssembly module.
//!
//! [`Compiler`] holds every definition seen so far. Builds load whole files into it,
//! and the REPL adds one form at a time. [`emit`] turns definitions into modules.
//!
//! This crate must not depend on Wasmtime. It reaches macros through a trait
//! that `abel-session` implements.

mod compiler;
pub mod emit;
mod infer;
pub mod ir;
mod op;
mod resolve;
mod runtime;
mod state;
mod types;

pub use compiler::{Compiler, ExportType, Exports, Loader, NoExports, NoLoader, Saved, Unit};
pub use state::{Broken, Def, DefKind, Export, State};
pub use types::{Con, Prim, Signature, Type};

/// A top-level definition. Redefining a name keeps its identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DefId(pub(crate) u32);

/// A parameter or local name within one definition.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LocalId(pub(crate) u32);
