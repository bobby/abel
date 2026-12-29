//! Wasmtime host for the REPL, macros and tests.

mod component;
pub mod heap;
mod project;
mod session;
mod trap;
mod value;

pub use component::Program;
pub use project::Project;
pub use session::{Error, Evaluated, Outcome, Session};
pub use trap::explain;
pub use value::Value;
