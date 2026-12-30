use crate::host::ImportFailed;
use abel_compiler::State;
use abel_compiler::emit::{Site, Trap};
use abel_syntax::Diagnostic;
use wasmtime::WasmBacktrace;

/// Explains a trap, using the source position of the instruction that caused it.
/// `find` returns the sites of the module with a given name.
pub fn explain<'a>(
    error: &wasmtime::Error,
    state: &State,
    find: impl Fn(Option<&str>) -> Option<&'a [Site]>,
) -> Diagnostic {
    if let Some(ImportFailed { message, notes }) = error.downcast_ref() {
        return notes.iter().fold(Diagnostic::new(message), |d, note| d.note(note));
    }
    let frame = error.downcast_ref::<WasmBacktrace>().and_then(|b| b.frames().first());
    let site = frame.and_then(|frame| {
        let sites = find(frame.module().name())?;
        let offset = frame.func_offset()? as u32;
        sites.iter().find(|s| {
            s.function == frame.func_index() && (s.offsets.0..=s.offsets.1).contains(&offset)
        })
    });
    if let Some(site) = site {
        let message = match site.trap {
            Trap::Index => "the index is out of range".to_owned(),
            Trap::NoItems => "the collection is empty".to_owned(),
            Trap::InsideCharacter => "the position is inside a character".to_owned(),
            Trap::Atom => {
                "the atom is being changed by `swap!`, or a trap interrupted that".to_owned()
            }
            Trap::OutOfMemory => "out of memory".to_owned(),
            Trap::UseAfterFree => "memory was used after it was freed".to_owned(),
            Trap::Overflow => "integer overflow".to_owned(),
            Trap::DivideByZero => "division by zero".to_owned(),
            Trap::Conversion(to) => format!("the value doesn't fit in `{to}`"),
            Trap::ShiftAmount => "the shift amount is out of range".to_owned(),
            Trap::Suspends(id) => {
                let name = &state.def(id).name;
                format!("`{name}` may suspend, which isn't supported in a session yet")
            }
            Trap::Broken(id) => {
                let def = state.def(id);
                let message = format!("`{}` can't run because it no longer type-checks", def.name);
                let mut diagnostic = match site.span {
                    Some(span) => Diagnostic::at(span, message, ""),
                    None => Diagnostic::new(message),
                };
                for error in def.broken.iter().flat_map(|b| b.diagnostics.iter()) {
                    diagnostic = diagnostic.note(&error.message);
                }
                return diagnostic;
            }
        };
        return match site.span {
            Some(span) => Diagnostic::at(span, message, ""),
            None => Diagnostic::new(message),
        };
    }
    match error.downcast_ref::<wasmtime::Trap>() {
        Some(wasmtime::Trap::StackOverflow) => Diagnostic::new("stack overflow")
            .note("a call that isn't in tail position uses stack until it returns"),
        Some(wasmtime::Trap::Interrupt) => Diagnostic::new("interrupted"),
        _ => Diagnostic::new(format!("{error:#}")),
    }
}
