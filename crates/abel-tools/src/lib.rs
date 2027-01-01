//! What tools for people know about code: the linter and the language server.

pub mod analysis;
pub mod lint;
pub mod query;
pub mod server;
pub mod text;

pub use analysis::Analysis;
