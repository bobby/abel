use crate::event::Position;
use abel_compiler::Revision;
use std::path::PathBuf;

/// What a client asks for.
#[derive(Clone, Debug)]
pub struct Request {
    /// The client chooses it, and all events that answer the request have it.
    pub id: String,
    /// The namespace for this request. Without one, the client stays in the one it was in.
    pub namespace: Option<String>,
    /// The branch that the client goes to first, without others. Without one, it stays where it is.
    pub branch: Option<u32>,
    /// If definitions have changed since this revision, nothing is done.
    pub expected: Option<Revision>,
    pub action: Action,
}

impl Request {
    pub fn new(id: impl Into<String>, action: Action) -> Self {
        Self { id: id.into(), namespace: None, branch: None, expected: None, action }
    }
}

#[derive(Clone, Debug)]
pub enum Action {
    /// Evaluates the forms of some code in turn.
    Eval {
        code: Code,
        /// Whether to go on with the next form after one fails.
        goes_on: bool,
        /// Whether keywords such as `:repl/help` are commands. The client does what they say: the
        /// evaluation ends at each, and its answer has the command.
        has_commands: bool,
    },
    /// Loads a file, also again. If there is an error, nothing changes.
    Load { file: String, text: String },
    /// Finds the type of an expression without evaluating it.
    Type(Code),
    /// Finds out what a name is.
    Describe(String),
    /// Finds the names that start with this.
    Complete(String),
    /// Gets a file of Abel's library.
    Source(String),
    /// Lists what is in memory.
    Memory,
    /// Cancels all tasks.
    Cancel,
    /// Lets tasks go on until none of them can, and cancels those that are left. Nothing else is
    /// done meanwhile.
    Finish,
    /// Builds the component that the session's definitions would make, and says how they differ from
    /// the files. With a path, it is also written there. Others can go on meanwhile.
    Build { path: Option<PathBuf> },
    /// Chooses whether all are told what works in the session and not in a file.
    Notes(bool),
    /// Starts another branch of the session and goes there, without other clients. It starts before the
    /// last form that has an image and a position of at most `at`, or from now.
    Fork { at: Option<Position> },
    /// Goes to another branch, with all clients of the current one.
    Switch(u32),
    /// Goes back to before the last form, with all clients of the branch. What was undone stays in
    /// the other branch. If there is no image from just before that form, this fails, unless `nearest`
    /// allows to undo more.
    Undo { nearest: bool },
    /// Forgets a branch that no client uses.
    Close(u32),
    /// Lists the branches.
    Branches,
    /// Is answered with this problem. A frontend that can't make sense of a request uses it, so that
    /// answers stay in order.
    Reject(String),
}

/// A text with forms, and where it is from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Code {
    pub file: String,
    /// Where the text starts in the file, counting from 1.
    pub line: usize,
    pub column: usize,
    pub text: String,
    /// The offset in `text` where reading starts.
    pub start: usize,
}

impl Code {
    pub fn new(file: impl Into<String>, text: impl Into<String>) -> Self {
        Self { file: file.into(), line: 1, column: 1, text: text.into(), start: 0 }
    }
}
