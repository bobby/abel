use crate::host::ImportFailed;
use crate::standard::Stopped;
use abel_compiler::emit::{Site, Trap};
use abel_compiler::{State, Unable};
use abel_syntax::{Diagnostic, Kind, Sources, Span, read_one};
use wasmtime::WasmBacktrace;

/// The message in the source of an `assert`.
fn assertion(sources: &Sources, span: Span) -> Option<String> {
    let (form, _) = read_one(span.file, &sources.text(span.file), span.start as usize).ok()??;
    match form.list()? {
        [head, _, message] if head.name() == Some("assert") => match &message.kind {
            Kind::String(text) => Some(text.to_string()),
            _ => None,
        },
        _ => None,
    }
}

/// Why code stopped, and where. Saying that to people takes the definitions and their source, which
/// whoever runs the code doesn't know.
#[derive(Clone, Debug)]
pub struct Trouble {
    cause: Cause,
    /// Where each function was that ran, innermost first, if that is known.
    sites: Vec<Option<Site>>,
}

#[derive(Clone, Debug)]
enum Cause {
    /// An import failed, which says why.
    Import(String, Vec<String>),
    /// `?` found a failure at the prompt.
    Stopped(String),
    StackOverflow,
    Interrupt,
    /// Any other error, with its text. The first site says more, if it is known.
    Other(String),
}

/// Explains a trap. `find` returns the sites of the module with a given name.
pub fn explain<'a>(
    error: &wasmtime::Error,
    state: &State,
    sources: &Sources,
    find: impl Fn(Option<&str>) -> Option<&'a [Site]>,
) -> Diagnostic {
    Trouble::new(error, find).explain(state, sources)
}

impl Trouble {
    pub fn new<'a>(
        error: &wasmtime::Error,
        find: impl Fn(Option<&str>) -> Option<&'a [Site]>,
    ) -> Self {
        let cause = match error.downcast_ref() {
            _ if let Some(ImportFailed { message, notes }) = error.downcast_ref() => {
                Cause::Import(message.clone(), notes.clone())
            }
            _ if let Some(stopped) = error.downcast_ref::<Stopped>() => {
                Cause::Stopped(stopped.to_string())
            }
            Some(wasmtime::Trap::StackOverflow) => Cause::StackOverflow,
            Some(wasmtime::Trap::Interrupt) => Cause::Interrupt,
            _ => Cause::Other(format!("{error:#}")),
        };
        // Where it was says nothing about why.
        let sites = match cause {
            Cause::Interrupt => Vec::new(),
            _ => sites(error, find),
        };
        Self { cause, sites }
    }

    /// Explains it, using the source of the instruction that caused it.
    pub fn explain(&self, state: &State, sources: &Sources) -> Diagnostic {
        explain_cause(&self.cause, self.sites.iter().map(Option::as_ref), state, sources)
    }
}

/// Finds what each function on the stack was doing.
fn sites<'a>(
    error: &wasmtime::Error,
    find: impl Fn(Option<&str>) -> Option<&'a [Site]>,
) -> Vec<Option<Site>> {
    let is_unreachable =
        matches!(error.downcast_ref(), Some(wasmtime::Trap::UnreachableCodeReached));
    let frames = error.downcast_ref::<WasmBacktrace>().map_or(&[][..], |b| b.frames());
    let sites = frames.iter().map(|frame| {
        let sites = find(frame.module().name())?;
        let offset = frame.func_offset()? as u32;
        let mut own = sites.iter().filter(|s| s.function == frame.func_index());
        own.clone().find(|s| (s.offsets.0..=s.offsets.1).contains(&offset)).or_else(|| {
            // Wasmtime traps at the branch that leads to code that does nothing else.
            own.find(|s| matches!(s.trap, Trap::Unable(_)) && s.offsets.0 > offset)
                .filter(|_| is_unreachable)
        })
    });
    sites.map(|site| site.copied()).collect()
}

fn explain_cause<'a>(
    cause: &Cause,
    mut sites: impl Iterator<Item = Option<&'a Site>>,
    state: &State,
    sources: &Sources,
) -> Diagnostic {
    if let Cause::Import(message, notes) = cause {
        return notes.iter().fold(Diagnostic::new(message), |d, note| d.note(note));
    }
    if let Cause::Stopped(message) = cause {
        // The library does this for the program's own code.
        let is_own = |span: &Span| !state.is_library_file(*span);
        let span = sites.flatten().filter_map(|site| site.span).find(is_own);
        return match span {
            Some(span) => Diagnostic::at(span, message, ""),
            None => Diagnostic::new(message),
        };
    }
    let site = sites.next().flatten().map(|site| {
        // Blame the program's own code for what the library finds wrong.
        let is_library = |site: &&Site| site.span.is_some_and(|span| state.is_library_file(span));
        let caller =
            is_library(&site).then(|| sites.flatten().find(|site| !is_library(site))).flatten();
        // After waiting, the caller isn't on the stack. The library's text helps nobody then.
        let is_shown =
            |span: &Span| !matches!(site.trap, Trap::Unable(_)) || !state.is_library_file(*span);
        (site, caller.unwrap_or(site).span.filter(is_shown))
    });
    if let Some((site, span)) = site {
        let message = match site.trap {
            Trap::Index => "the index is out of range".to_owned(),
            Trap::NoItems => "the collection is empty".to_owned(),
            Trap::Argument => "an argument is out of range".to_owned(),
            Trap::InsideCharacter => "the position is inside a character".to_owned(),
            Trap::Atom => {
                "the atom is being changed by `swap!`, or a trap interrupted that".to_owned()
            }
            Trap::Assert => match span.and_then(|span| assertion(sources, span)) {
                Some(message) => format!("the assertion failed: {message}"),
                None => "the assertion failed".to_owned(),
            },
            Trap::OutOfMemory => "out of memory".to_owned(),
            Trap::UseAfterFree => "memory was used after it was freed".to_owned(),
            Trap::Overflow => "integer overflow".to_owned(),
            Trap::DivideByZero => "division by zero".to_owned(),
            Trap::Conversion(to) => format!("the value doesn't fit in `{to}`"),
            Trap::ShiftAmount => "the shift amount is out of range".to_owned(),
            Trap::Unable(Unable::Cancelled) => "the task that this joins was cancelled".to_owned(),
            Trap::Unable(Unable::JoinsItself) => "a task can't join itself".to_owned(),
            Trap::Unable(Unable::NeedsItself) => {
                "the initializer of a lazy value needs that value".to_owned()
            }
            Trap::Unable(Unable::Busy) => "another task is using this end of the stream".to_owned(),
            Trap::Unable(Unable::Given) => {
                "this resource was given to another component, which has it now".to_owned()
            }
            Trap::Unable(Unable::Undelivered) => {
                "the promise of this future is gone without a value".to_owned()
            }
            Trap::Unable(Unable::Limit) => "`*pmap-limit*` must be at least 1".to_owned(),
            Trap::Unable(Unable::NoTask) => {
                "what this gives away needs a task to finish it, and only async exports have one"
                    .to_owned()
            }
            Trap::Inside => unreachable!("a call doesn't trap itself"),
            Trap::Suspends(id) => {
                let name = &state.def(id).name;
                format!("`{name}` has to wait, which isn't possible here")
            }
            Trap::Broken(id) => {
                let def = state.def(id);
                let message = format!("`{}` can't run because it no longer type-checks", def.name);
                let mut diagnostic = match span {
                    Some(span) => Diagnostic::at(span, message, ""),
                    None => Diagnostic::new(message),
                };
                for error in def.broken.iter().flat_map(|b| b.diagnostics.iter()) {
                    diagnostic = diagnostic.note(&error.message);
                }
                return diagnostic;
            }
        };
        return match span {
            Some(span) => Diagnostic::at(span, message, ""),
            None => Diagnostic::new(message),
        };
    }
    match cause {
        Cause::StackOverflow => Diagnostic::new("stack overflow")
            .note("a call that isn't in tail position uses stack until it returns"),
        Cause::Interrupt => Diagnostic::new("interrupted"),
        Cause::Import(text, _) | Cause::Stopped(text) | Cause::Other(text) => Diagnostic::new(text),
    }
}
