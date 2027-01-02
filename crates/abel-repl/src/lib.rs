//! The engine of a session: the only loop that reads and evaluates code. Clients send it requests
//! and hear events. The prompt, editors and other frontends are clients, which only translate.

mod branches;
mod client;
mod draft;
mod engine;
mod event;
mod files;
mod hub;
mod log;
mod queue;
mod replay;
mod request;
mod shadow;

pub use client::{Client, Door, Listener, Role};
pub use engine::Engine;
pub use event::{
    Answer, BranchInfo, Broken, Command, Event, Found, Granted, Moved, Outcome, Position, Stream,
    Submitted, What,
};
pub use files::{DIRECTORY, last_log, read_log, unfinished};
pub use queue::{Events, LIMIT, Queue, queue};
pub use replay::{Recording, Replayed};
pub use request::{Action, Code, Request};
pub use shadow::{Built, Size};

/// Whether some text ends within a form, so that more must follow.
pub fn is_unfinished(text: &str) -> bool {
    let file = abel_syntax::Sources::default().add("", text);
    abel_syntax::read_all(file, text).is_err_and(|error| error.incomplete)
}
