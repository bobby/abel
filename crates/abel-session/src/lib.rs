//! Wasmtime host for the REPL, macros and tests.

mod component;
mod project;
mod session;
mod trap;

pub use component::Program;
pub use project::Project;
pub use session::{Error, Evaluated, Outcome, Session, Value};
