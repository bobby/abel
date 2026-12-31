//! Runs random programs that use counted values in every way, and checks after each
//! that memory holds exactly what it should.

mod random;

use self::random::{Generator, TYPES};
use abel_compiler::NoLoader;
use abel_compiler::emit::{Fault, Options};
use abel_session::{Error, Session};
use abel_syntax::read_all;
use abel_wit::Packages;

fn eval(session: &mut Session, text: &str) -> Result<String, String> {
    let file = session.compiler.sources.add("test", text);
    let mut last = String::new();
    for form in read_all(file, text).unwrap() {
        last = match session.eval(&form) {
            Ok(evaluated) => evaluated.to_string(),
            Err(Error::Trap(diagnostic)) => return Err(diagnostic.message),
            Err(error) => {
                panic!("{}\n{text}", error.render(&session.compiler.sources, false))
            }
        };
    }
    Ok(last)
}

fn run(seeds: std::ops::Range<u64>, fault: Option<Fault>) -> Result<(), String> {
    let options = Options { checked: true, fault, names: false };
    let mut session =
        Session::with_options(Box::new(NoLoader), Packages::default(), options).unwrap();
    eval(&mut session, TYPES).unwrap();
    for seed in seeds {
        let body = Generator::program(seed, false, false);
        let program = format!(
            "(defn f ^(Option string) [^string text ^Item item ^List list] {body})
             (array (f \"\" shared shared-list)
                    (f (str \"te\" \"xt\") (->Item \"i\" 3 (none)) (cons shared (empty))))"
        );
        if let Err(error) = eval(&mut session, &program) {
            return Err(format!("seed {seed}: {error}\n{program}"));
        }
        if let Err(problems) = session.check_memory() {
            return Err(format!("seed {seed}: {problems}\n{program}"));
        }
    }
    Ok(())
}

// In parts, so that they run in parallel.
#[test]
fn random_programs_1() {
    run(0..150, None).unwrap_or_else(|e| panic!("{e}"));
}

#[test]
fn random_programs_2() {
    run(1000..1150, None).unwrap_or_else(|e| panic!("{e}"));
}

#[test]
fn random_programs_3() {
    run(2000..2150, None).unwrap_or_else(|e| panic!("{e}"));
}

#[test]
fn random_programs_4() {
    run(3000..3150, None).unwrap_or_else(|e| panic!("{e}"));
}

/// These programs also find compilers that forget values or drop them twice.
#[test]
fn mistakes_are_found() {
    let leak = run(0..20, Some(Fault::Leak)).unwrap_err();
    assert!(leak.contains("leaked"), "{leak}");
    let twice = run(0..20, Some(Fault::DropTwice)).unwrap_err();
    assert!(twice.contains("after it was freed") || twice.contains("count of"), "{twice}");
}
