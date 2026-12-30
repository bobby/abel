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
    let frames = error.downcast_ref::<WasmBacktrace>().map_or(&[][..], |b| b.frames());
    let mut sites = frames.iter().map(|frame| {
        let sites = find(frame.module().name())?;
        let offset = frame.func_offset()? as u32;
        sites.iter().find(|s| {
            s.function == frame.func_index() && (s.offsets.0..=s.offsets.1).contains(&offset)
        })
    });
    let site = sites.next().flatten().map(|site| {
        // Blame the program's own code for what the library finds wrong.
        let is_library = |site: &&Site| site.span.is_some_and(|span| state.is_library_file(span));
        let caller =
            is_library(&site).then(|| sites.flatten().find(|site| !is_library(site))).flatten();
        (site, caller.unwrap_or(site).span)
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
            Trap::OutOfMemory => "out of memory".to_owned(),
            Trap::UseAfterFree => "memory was used after it was freed".to_owned(),
            Trap::Overflow => "integer overflow".to_owned(),
            Trap::DivideByZero => "division by zero".to_owned(),
            Trap::Conversion(to) => format!("the value doesn't fit in `{to}`"),
            Trap::ShiftAmount => "the shift amount is out of range".to_owned(),
            Trap::Inside => unreachable!("a call doesn't trap itself"),
            Trap::Suspends(id) => {
                let name = &state.def(id).name;
                format!("`{name}` may suspend, which isn't supported in a session yet")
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
    match error.downcast_ref::<wasmtime::Trap>() {
        Some(wasmtime::Trap::StackOverflow) => Diagnostic::new("stack overflow")
            .note("a call that isn't in tail position uses stack until it returns"),
        Some(wasmtime::Trap::Interrupt) => Diagnostic::new("interrupted"),
        _ => Diagnostic::new(format!("{error:#}")),
    }
}
