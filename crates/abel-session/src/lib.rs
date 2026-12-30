//! Wasmtime host for the REPL, macros and tests.

mod bridge;
mod component;
pub mod heap;
mod host;
mod project;
mod session;
mod syntax;
mod trap;
mod value;

pub use component::Program;
pub use host::{Host, ImportFailed};
pub use project::Project;
pub use session::{Error, Evaluated, Outcome, Session};
pub use trap::explain;
pub use value::Value;
