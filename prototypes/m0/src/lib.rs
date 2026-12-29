//! Milestone 0 prototypes: a session of core modules sharing one memory and
//! table, and a bridge that lets those modules call WIT functions.
//!
//! See `FINDINGS.md` for what this proved.

pub mod abi;
pub mod forward;
pub mod session;
