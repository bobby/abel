//! The compiler, from syntax to a core WebAssembly module.
//!
//! [`Compiler`] holds every definition seen so far. Builds load whole files into it,
//! and the REPL adds one form at a time. [`emit`] turns definitions into modules.
//!
//! This crate must not depend on Wasmtime. It reaches macros through a trait
//! that `abel-session` implements.

mod calls;
mod clojure;
mod compiler;
mod derive;
mod describe;
pub mod emit;
mod expand;
mod export;
mod infer;
pub mod ir;
pub mod layout;
mod library;
mod lower;
mod matching;
mod meta;
pub mod modes;
mod op;
mod order;
mod owned;
pub mod patch;
mod protocol;
mod quote;
mod resolve;
pub mod runtime;
pub mod snapshot;
mod state;
mod types;
mod watch;
pub mod wit;

pub use compiler::{Compiler, Loader, NoLoader, Unit};
pub use describe::{Description, Suspends};
pub use expand::{Failure, Macros, NoMacros};
pub use library::{Precompiled, bundled_namespaces, is_library_file, provide};
pub use lower::suspend;
pub use op::Unable;
pub use patch::{Checkpoint, Patch, Pending, Revision};
pub use state::{Broken, Case, Class, Def, DefKind, Export, Field, State, TypeDef, TypeKind};
pub use types::{Collection, Collections, Con, Generic, Named, Prim, Signature, Type, TypeId};
pub use watch::{Binding, Target, Uses};
pub use wit::{NoWit, Wit};

use serde::{Deserialize, Serialize};
/// A top-level definition. Redefining a name keeps its identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct DefId(pub(crate) u32);

/// A parameter or local name within one definition.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct LocalId(pub(crate) u32);
