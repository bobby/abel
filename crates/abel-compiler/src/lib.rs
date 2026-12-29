//! The compiler, from syntax to a core WebAssembly module.
//!
//! This crate must not depend on Wasmtime. It reaches macros through a trait
//! that `abel-session` implements.
