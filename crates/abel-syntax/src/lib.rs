//! Reader, source spans, syntax values and diagnostics.

mod diagnostic;
mod form;
mod reader;
mod source;

pub use diagnostic::{Diagnostic, Label};
pub use form::{Form, Kind, Symbol};
pub use reader::{ReadError, read_all, read_one};
pub use source::{FileId, Sources, Span};
