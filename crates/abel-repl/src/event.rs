//! What clients hear. All of it is data that can be stored and sent, and that can be shown without
//! the session.

use crate::hub::Cause;
use crate::shadow::Built;
use abel_compiler::{Description, Revision, Suspends};
use abel_session::Restart;
use abel_session::heap::Memory;
use abel_session::wasi::Access;
use abel_syntax::{Diagnostic, Located, Place, Sources};
use serde::{Deserialize, Serialize};

/// The place of an event in the log, counting from 1.
pub type Position = u64;

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Event {
    /// Answers to questions have none, because they change nothing and aren't in the log.
    pub position: Option<Position>,
    /// When it was logged, in milliseconds since 1970.
    pub time: u64,
    /// The branch of the session in which it happened.
    pub branch: u32,
    /// The client that led to it, and its request. Nobody asked for what has none, such as the failure
    /// of a task.
    pub client: Option<u64>,
    pub request: Option<String>,
    pub what: What,
}

/// What an event counts for, besides the texts in it.
const SIZE: usize = 1 << 10;

impl Event {
    pub(crate) fn new(cause: Option<&Cause>, what: What) -> Self {
        let client = cause.map(|cause| cause.client);
        let request = cause.map(|cause| cause.request.clone());
        Self { position: None, time: 0, branch: 1, client, request, what }
    }

    /// About how many bytes it takes.
    pub(crate) fn size(&self) -> usize {
        SIZE + match &self.what {
            What::Output(_, text) | What::Read { text, .. } => text.len(),
            What::Submitted(submitted) => submitted.text.len(),
            What::Evaluated { outcome: Outcome::Value { text, .. }, .. } => text.len(),
            _ => 0,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum What {
    /// The session started, with this version of Abel.
    Started { abel: String, revision: Revision, granted: Granted },
    /// A form or file is next. `Evaluated`, `Rejected` or `Failed` says how it ended.
    Submitted(Submitted),
    /// A file was read because something needs it.
    Read { file: String, text: String },
    /// The code of a change is about to run. If the log is written to files, this has the hash of the
    /// patch.
    Prepared { revision: Revision, patch: Option<String> },
    /// A form was evaluated, or a file was loaded. That can break functions.
    Evaluated { outcome: Outcome, broken: Vec<Broken> },
    /// It doesn't compile, and nothing has changed.
    Rejected(Vec<Located>),
    /// It was stopped while it ran. Definitions are as before, but it can have had effects.
    Failed(Vec<Located>),
    /// A failure that isn't the outcome of a form, or a warning. What may be a mistake in a form comes
    /// before its outcome.
    Diagnostic(Located),
    /// The program wrote this.
    Output(Stream, String),
    /// An import failed, so components were started again. Values of the session refer to some of what
    /// was lost.
    Restarted(Restart),
    /// Something was used that wasn't granted.
    Denied(Access),
    /// There is no function that can answer HTTP requests, so they wait.
    NoHandler,
    /// The handler can't answer HTTP requests.
    HandlerBroken(Vec<Located>),
    /// The handler returned this error.
    HandlerFailed(String),
    /// This works in the session, but not in a file.
    Unbuildable(Located),
    /// A client started this branch from another one, as that was before an event or is now.
    Forked { branch: u32, from: u32, before: Option<Position> },
    /// All clients of a branch go on in this one.
    Switched { branch: u32, from: u32 },
    /// The same for a branch without the last forms of the other, which are these.
    Undone { branch: u32, from: u32, forms: Vec<String> },
    /// Nobody can use this branch any more.
    Closed(u32),
    /// Nothing more is written to the files of the log, for this reason.
    LogFailed(String),
    /// The request is done. If it couldn't be done at all, this says why.
    Done(Result<Answer, String>),
}

impl What {
    /// Whether it is only for those who want to know all that happens.
    pub(crate) fn is_record(&self) -> bool {
        use What::*;
        matches!(
            self,
            Closed(_)
                | Forked { .. }
                | Started { .. }
                | Submitted(_)
                | Read { .. }
                | Prepared { .. }
        )
    }

    pub(crate) fn ends_form(&self) -> bool {
        matches!(self, What::Evaluated { .. } | What::Rejected(_) | What::Failed(_))
    }
}

/// What the session was given when it started. The values of variables aren't there.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Granted {
    pub http: bool,
    pub net: bool,
    /// The path, the name for programs, and whether they can change it.
    pub directories: Vec<(String, String, bool)>,
    pub variables: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Submitted {
    pub namespace: String,
    pub file: String,
    /// Where the text starts in the file, counting from 1.
    pub line: usize,
    pub column: usize,
    pub text: String,
    /// Whether the text is that of the whole file, which is loaded.
    pub is_file: bool,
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
        /// The last change of definitions.
        revision: Revision,
    },
    Built(Box<Built>),
    Moved(Moved),
    Branches(Vec<BranchInfo>),
    /// Nothing was done, because the request expected another revision than this one.
    Stale(Revision),
    /// All events come from now on. Old ones that were asked for are next.
    Subscribed {
        /// The number of this client in events.
        client: u64,
        revision: Revision,
        /// The position of the last event so far.
        last: Position,
        /// Whether all old events that were asked for are still there.
        is_complete: bool,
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

/// Where a client is after `Fork`, `Switch` or `Undo`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Moved {
    pub branch: u32,
    pub revision: Revision,
    /// The client's namespace from now on.
    pub namespace: String,
    /// The forms that were undone, in order.
    pub undone: Vec<String>,
    /// The branch that still has them.
    pub back: Option<u32>,
    /// How many tasks there were that the new branch doesn't have, and how many ends of streams and
    /// resources.
    pub tasks: usize,
    pub handles: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BranchInfo {
    pub branch: u32,
    pub revision: Revision,
    /// How many forms were evaluated and files loaded, and the last of these.
    pub forms: usize,
    pub last: Option<String>,
    /// How many clients use it.
    pub clients: usize,
    pub has_tasks: bool,
    /// Whether it is that of the client who asks.
    pub is_current: bool,
    /// Whether it is that of the session's owner.
    pub is_home: bool,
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
