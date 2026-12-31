//! Runs tests.

use crate::{
    Access, Directory, Result, hints, open_project, plain, read_source, source_root, use_color,
    warn,
};
use abel_session::Session;
use abel_wit::Packages;
use std::path::Path;
use std::process::ExitCode;

/// Runs the tests whose names contain any of `filter`, or all of them if that is empty.
pub fn run(file: Option<&Path>, filter: &[String], access: &Access) -> Result<ExitCode> {
    let color = use_color(std::io::stdout());
    let mut session = load(file)?;
    access.grant(session.host())?;
    let mut tests = session.tests();
    let all = tests.len();
    tests.retain(|(_, name)| filter.is_empty() || filter.iter().any(|text| name.contains(text)));
    if tests.is_empty() && !filter.is_empty() {
        return Err(plain(format!("none of the {all} tests has such a name")));
    }
    let paint = |code: &str, text: &str| match color {
        true => format!("\x1b[{code}m{text}\x1b[0m"),
        false => text.to_owned(),
    };
    let mut failed = 0;
    for (id, name) in &tests {
        let failures = session.run_test(*id);
        if failures.is_empty() {
            println!("{}     {name}", paint("32", "ok"));
            continue;
        }
        failed += 1;
        println!("{} {name}\n", paint("1;31", "failed"));
        for failure in failures {
            println!("{}", failure.render(&session.compiler.sources, color));
        }
    }
    let passed = tests.len() - failed;
    let skipped = match all - tests.len() {
        0 => String::new(),
        skipped => format!(", {skipped} not run"),
    };
    for hint in hints(session.grants()) {
        println!("{hint}");
    }
    println!("{passed} passed, {failed} failed{skipped}");
    Ok(if failed == 0 { ExitCode::SUCCESS } else { ExitCode::FAILURE })
}

/// Starts a session with everything that can have tests.
fn load(file: Option<&Path>) -> Result<Session> {
    let color = use_color(std::io::stderr());
    let error = |e| plain(format!("{e:#}"));
    if let Some(file) = file {
        let text = read_source(file)?;
        let directory = Directory(source_root(file, &text));
        let mut session = Session::new(Box::new(directory), Packages::wasi()).map_err(error)?;
        return match session.load_file(&file.display().to_string(), &text) {
            Ok(()) => {
                let warnings = session.take_warnings();
                warn(&session.compiler.sources, warnings);
                Ok(session)
            }
            Err(error) => Err(error.render(&session.compiler.sources, color)),
        };
    }
    let mut project = open_project()?;
    project.finds_tests = true;
    let mut namespaces = project.namespaces().map_err(plain)?;
    namespaces.extend(project.test_namespaces().map_err(plain)?);
    let mut session = project.session().map_err(error)?;
    let mut errors = Vec::new();
    for namespace in namespaces {
        if let Err(error) = session.require(&namespace) {
            let error = error.render(&session.compiler.sources, color);
            // A namespace that others require fails for each of them.
            if !errors.contains(&error) {
                errors.push(error);
            }
        }
    }
    let warnings = session.take_warnings();
    warn(&session.compiler.sources, warnings);
    if errors.is_empty() { Ok(session) } else { Err(errors.join("\n")) }
}
