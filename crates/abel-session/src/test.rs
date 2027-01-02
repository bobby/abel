//! Runs tests, which `abel.test` helps to define.

use crate::session::{Error, Session};
use crate::value::Data;
use abel_compiler::DefId;
use abel_syntax::Diagnostic;

impl Session {
    /// Every test that has been loaded, with its full name.
    pub fn tests(&self) -> Vec<(DefId, String)> {
        let state = self.compiler.state();
        let name = |id| format!("{}/{}", state.def(id).namespace, state.def(id).name);
        state.tests().map(|id| (id, name(id))).collect()
    }

    /// Runs a test, returning what is wrong. The session can run others after that.
    pub fn run_test(&mut self, id: DefId) -> Vec<Diagnostic> {
        let result = self.run(|compiler| Ok(compiler.call(id)));
        // Those that it leaves would go on during the others.
        self.cancel_tasks();
        let mut failures = self.take_failures();
        failures.extend(self.take_task_failures());
        match result {
            Ok(_) => {}
            Err(Error::Exit(_)) => unreachable!("sessions go on"),
            Err(Error::Trap(diagnostic)) => failures.push(diagnostic),
            Err(Error::Compile(all)) => failures.extend(all),
        }
        if let Err(problems) = self.check_memory() {
            let def = self.compiler.state().def(id);
            let message = format!("the test `{}` leaves memory that nothing can use", def.name);
            failures.push(
                Diagnostic::at(def.span, message, "")
                    .note(problems)
                    .note("values that refer to each other in a cycle are never freed"),
            );
            // Don't blame the next test.
            self.clean_up();
        }
        failures
    }

    /// The checks that have failed since the last time.
    pub fn take_failures(&mut self) -> Vec<Diagnostic> {
        let state = self.compiler.state();
        let (Some(failures), Some(clear)) = (state.test_def("failures"), state.test_def("clear"))
        else {
            return Vec::new();
        };
        // It is in an atom.
        let value = self.kept(failures).data;
        let [Data::Items(_, found, _, hidden)] = value.parts() else { return Vec::new() };
        if !self.takes_failures(!found.is_empty()) {
            return Vec::new();
        }
        let mut all: Vec<_> = found.iter().map(|failure| self.failure(failure)).collect();
        if *hidden > 0 {
            all.push(Diagnostic::new(format!("{hidden} more checks failed")));
        }
        self.run(|compiler| Ok(compiler.call(clear))).expect("forgetting failures can't fail");
        all
    }

    /// Describes a `Failure` of `abel.test`.
    fn failure(&self, failure: &Data) -> Diagnostic {
        let [file, start, end, contexts, message, shown] = failure.parts() else {
            return Diagnostic::new("a check failed, but too much did to show this one");
        };
        let texts =
            |value: &Data| -> Vec<String> { value.parts().iter().filter_map(Data::text).collect() };
        let span = (|| {
            let (file, start, end) = (file.integer()?, start.integer()?, end.integer()?);
            self.compiler.sources.span(file, start, end)
        })();
        let message = texts(message).pop().unwrap_or_else(|| "this check failed".to_owned());
        let mut diagnostic = match span {
            Some(span) => Diagnostic::at(span, message, ""),
            None => Diagnostic::new(message),
        };
        let shown: Vec<_> = shown.parts().iter().map(texts).filter(|s| s.len() == 2).collect();
        let width = shown.iter().map(|s| s[0].chars().count()).max().unwrap_or(0);
        for pair in &shown {
            let label = format!("{}:", pair[0]);
            diagnostic = diagnostic.note(format!("{label:<0$} {1}", width + 1, pair[1]));
        }
        let contexts = texts(contexts);
        match contexts.is_empty() {
            true => diagnostic,
            false => diagnostic.note(format!("testing {}", contexts.join(", "))),
        }
    }
}
