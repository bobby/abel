//! What clients hear. All of it is data that can be stored and sent, and that can be shown without
//! the session.

use abel_compiler::{Description, Suspends};
use abel_session::heap::Memory;
use abel_session::wasi::Access;
use abel_syntax::{Diagnostic, Located, Place, Sources};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Event {
    /// The request that led to it. Nobody asked for what has none, such as the failure of a task.
    pub request: Option<String>,
    pub what: What,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum What {
    /// A form was evaluated, or a file was loaded. That can break functions.
    Evaluated { outcome: Outcome, broken: Vec<Broken> },
    /// An error or a warning. What may be a mistake in a form comes before its outcome.
    Diagnostic(Located),
    /// The program wrote this.
    Output(Stream, String),
    /// Something was used that wasn't granted.
    Denied(Access),
    /// There is no function that can answer HTTP requests, so they wait.
    NoHandler,
    /// The handler can't answer HTTP requests.
    HandlerBroken(Vec<Located>),
    /// The handler returned this error.
    HandlerFailed(String),
    /// The request is done. If it couldn't be done at all, this says why.
    Done(Result<Answer, String>),
}

/// What a form did.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Outcome {
    /// A value as it is written in code, and its type.
    Value { text: String, ty: String },
    /// `suspends` is only there for functions.
    Defined { name: String, ty: String, suspends: Option<Suspends> },
    /// What `(type form)` shows.
    Type(String),
    /// The namespace that is now the current one.
    Namespace(String),
    /// A file was loaded.
    Loaded,
}

/// A function that no longer type-checks, with the reasons.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Broken {
    pub name: String,
    pub reasons: Vec<Located>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Stream {
    Output,
    Error,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Answer {
    Evaluated {
        /// Whether everything worked.
        ok: bool,
        /// The client's namespace from now on.
        namespace: String,
        /// The command that ended the evaluation.
        command: Option<Command>,
    },
    /// Nothing if the form has no type, such as `ns`.
    Type(Option<String>),
    /// There is no answer, and diagnostics say why.
    Nothing,
    Found(Option<Found>),
    /// Each text that can be inserted, with what it is.
    Names(Vec<(String, Found)>),
    Source(String),
    Memory(Memory),
    /// Whether there were any tasks.
    Cancelled(bool),
    /// Whether no task failed.
    Finished(bool),
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Command {
    /// What follows `:repl/`.
    pub name: String,
    /// The offset after it in the text of the request.
    pub end: usize,
}

/// What is known about a name.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Found {
    pub namespace: String,
    pub name: String,
    pub kind: String,
    pub ty: Option<String>,
    /// Set for functions.
    pub suspends: Option<Suspends>,
    pub docs: Option<String>,
    /// Where it is defined, unless it is part of the language.
    pub place: Option<Place>,
    pub is_broken: bool,
}

impl Found {
    pub(crate) fn new(sources: &Sources, found: &Description) -> Self {
        Self {
            namespace: found.namespace.clone(),
            name: found.name.clone(),
            kind: found.kind.to_owned(),
            ty: found.ty.clone(),
            suspends: found.suspends,
            docs: found.docs.as_deref().map(str::to_owned),
            place: found.span.map(|span| Place::new(sources, span)),
            is_broken: found.is_broken,
        }
    }
}

pub(crate) fn locate(sources: &Sources, all: &[Diagnostic]) -> Vec<Located> {
    all.iter().map(|one| one.locate(sources)).collect()
}
