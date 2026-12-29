//! Runs each file in `tests/corpus` twice: form by form in a session, and compiled to
//! a component. Both must give the expected results.
//!
//! A line that starts with `;=>` says what the form above it gives: a value with its
//! type, `error: ...` or `trap: ...`. Forms without one are definitions that must work.

use abel_compiler::{Compiler, NoExports, NoLoader};
use abel_session::{Error, Program, Session, Value};
use abel_syntax::{Form, read_one};
use abel_wit::World;
use std::path::Path;

struct Case {
    source: String,
    line: usize,
    expected: Option<String>,
}

fn parse(text: &str) -> Vec<Case> {
    let mut cases: Vec<Case> = Vec::new();
    let mut offset = 0;
    let file = abel_syntax::Sources::default().add("corpus", text);
    while let Some((form, end)) = read_one(file, text, offset).expect("the corpus can be read") {
        // A form's span leaves out its metadata.
        let start = form.meta.first().map_or(form.span.start, |m| m.span.start - 1) as usize;
        let after = &text[end..];
        let after = after.split_once('\n').map_or("", |(_, rest)| rest);
        let expected = after.lines().next().and_then(|l| l.trim().strip_prefix(";=>"));
        cases.push(Case {
            source: text[start..end].to_owned(),
            line: text[..start].lines().count() + 1,
            expected: expected.map(|e| e.trim().to_owned()),
        });
        offset = end;
    }
    cases
}

fn is_definition(case: &Case) -> bool {
    ["(def ", "(defn ", "(def\n", "(defn\n"].iter().any(|p| case.source.starts_with(p))
}

fn describe(error: &Error) -> String {
    match error {
        Error::Compile(all) => format!("error: {}", all[0].message),
        Error::Trap(diagnostic) => format!("trap: {}", diagnostic.message),
    }
}

fn read(sources: &mut abel_syntax::Sources, text: &str) -> Form {
    let file = sources.add("case", text);
    read_one(file, text, 0).unwrap().unwrap().0
}

fn session_results(cases: &[Case]) -> Vec<String> {
    let mut session = Session::new(Box::new(NoLoader), Box::new(NoExports)).unwrap();
    (cases.iter())
        .map(|case| {
            let form = read(&mut session.compiler.sources, &case.source);
            match session.eval(&form) {
                Ok(_) if is_definition(case) => "defined".to_owned(),
                Ok(evaluated) => evaluated.to_string(),
                Err(error) => describe(&error),
            }
        })
        .collect()
}

fn compile(text: &str) -> Result<Compiler, Error> {
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(NoExports));
    compiler.load_file("corpus", text).map_err(Error::Compile)?;
    Ok(compiler)
}

fn component_results(cases: &[Case]) -> Vec<String> {
    let fails = |case: &Case| case.expected.as_ref().is_some_and(|e| e.starts_with("error:"));
    let wrap = |i: usize, case: &Case| format!("(defn ^:export case-{i} [] {})\n", case.source);
    // Everything that should compile goes into one component.
    let mut program = String::new();
    let mut results = vec![String::new(); cases.len()];
    for (i, case) in cases.iter().enumerate() {
        if fails(case) {
            // Compile it with the definitions before it.
            let text = match is_definition(case) {
                true => program.clone() + &case.source,
                false => program.clone() + &wrap(i, case),
            };
            results[i] = match compile(&text) {
                Ok(_) => "compiled".to_owned(),
                Err(error) => describe(&error),
            };
        } else if is_definition(case) {
            program += &case.source;
            program.push('\n');
        } else {
            program += &wrap(i, case);
        }
    }
    let compiler = match compile(&program) {
        Ok(compiler) => compiler,
        Err(error) => return vec![format!("whole program: {}", describe(&error)); cases.len()],
    };
    let component = World::for_exports(compiler.state())
        .and_then(|world| world.build(&compiler))
        .unwrap_or_else(|e| panic!("{}", Error::Compile(e).render(&compiler.sources, false)));
    let running = Program::new(&component.bytes).unwrap();
    for (i, case) in cases.iter().enumerate().filter(|(_, c)| !fails(c)) {
        results[i] = match is_definition(case) {
            true => "defined".to_owned(),
            false => {
                let source = Some((compiler.state(), &component.sites[..]));
                match running.invoke(&format!("case-{i}"), &[], source) {
                    Ok(value) => {
                        let value = value.as_ref().map_or(Value::UNIT, Value::from);
                        format!("{value} : {}", value.ty)
                    }
                    Err(error) => describe(&error),
                }
            }
        };
    }
    results
}

/// Explains every case whose two results differ from each other or from what is expected.
fn failures(name: &str, cases: &[Case], session: &[String], component: &[String]) -> String {
    let mut report = String::new();
    for (i, case) in cases.iter().enumerate() {
        let expected = case.expected.as_deref().unwrap_or("defined");
        if session[i] != expected || component[i] != expected {
            report += &format!(
                "{name}:{}: {}\n  expected:  {expected}\n  session:   {}\n  component: {}\n",
                case.line, case.source, session[i], component[i]
            );
        }
    }
    report
}

fn check(name: &str, text: &str) -> String {
    let cases = parse(text);
    failures(name, &cases, &session_results(&cases), &component_results(&cases))
}

#[test]
fn corpus() {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/corpus");
    let mut files: Vec<_> = directory.read_dir().unwrap().map(|e| e.unwrap().path()).collect();
    files.sort();
    assert!(!files.is_empty());
    let mut report = String::new();
    for path in files {
        let name = path.file_name().unwrap().to_str().unwrap();
        report += &check(name, &std::fs::read_to_string(&path).unwrap());
    }
    assert!(report.is_empty(), "\n{report}");
}

#[test]
fn the_harness_detects_failures() {
    assert_eq!(
        check("ok", "(def x 1)\n(+ x 1)\n;=> 2 : s64\n(quot x 0)\n;=> trap: division by zero"),
        ""
    );
    assert!(check("wrong", "(+ 1 1)\n;=> 3 : s64").contains("session:   2 : s64"));
    assert!(check("unexpected", "(+ 1 true)\n;=> 1 : s64").contains("error: expected a number"));
    // A difference between the paths shows both, even if one of them is as expected.
    let cases = parse("(f)\n;=> 1 : s64");
    let report = failures("paths", &cases, &["1 : s64".into()], &["2 : s64".into()]);
    assert!(report.contains("session:   1 : s64") && report.contains("component: 2 : s64"));
}
