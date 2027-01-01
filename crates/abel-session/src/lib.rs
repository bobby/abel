//! Wasmtime host for the REPL, macros and tests.

mod asm;
mod bridge;
mod caller;
mod calls;
mod circles;
mod component;
mod flow;
pub mod heap;
mod host;
mod join;
mod macros;
pub mod prelude;
mod project;
mod session;
pub mod standard;
mod syntax;
mod test;
mod trap;
mod value;
pub mod wasi;

pub use component::{Program, Source};
pub use host::{Host, ImportFailed};
pub use macros::MacroHost;
pub use project::{Directory, FILE, Project, Unsaved, tidy};
pub use session::{Broken, Error, Evaluated, Interrupter, Outcome, Session};
pub use trap::explain;
pub use value::Value;
