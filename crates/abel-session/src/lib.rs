//! Wasmtime host for the REPL, macros and tests.

mod adapter;
mod asm;
mod calls;
mod circles;
mod component;
mod copy;
mod flow;
mod groups;
pub mod heap;
mod host;
mod image;
mod join;
mod macros;
pub mod prelude;
mod project;
mod read;
mod runtime;
mod serve;
mod session;
pub mod standard;
mod syntax;
mod test;
mod trap;
mod value;
pub mod wasi;

pub use component::{Program, Source, stopped};
pub use host::{Host, ImportFailed};
pub use image::{Image, Open};
pub use macros::MacroHost;
pub use project::{Directory, FILE, Project, Unsaved, tidy};
pub use runtime::Restart;
pub use serve::Event;
pub use session::{Branch, Broken, Error, Evaluated, Interrupter, Observer, Outcome, Session};
pub use trap::explain;
pub use value::Value;
