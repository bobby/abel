//! Runs random programs that use counted values in every way, and checks after each
//! that memory holds exactly what it should.

mod random;

use self::random::{Generator, TYPES};
use abel_compiler::emit::{self, Fault, Options};
use abel_compiler::{Compiler, NoLoader, runtime};
use abel_session::{Error, Session, heap};
use abel_syntax::read_all;
use abel_wit::Packages;
use wasmtime::{Engine, Linker, Module, Store, Val};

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
    let options = Options { checked: true, fault, names: false, naive: false };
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

/// Compiles whole programs, where functions borrow from each other, with and without that.
/// Both must give the same results and leave nothing behind.
fn run_whole(seeds: std::ops::Range<u64>) {
    for seed in seeds {
        let functions = Generator::whole_program(seed);
        let calls: String = (0..6)
            .map(|index| {
                format!(
                    "(defn ^:export case-{index} []
                       (let [item (->Item (str \"i\" \"\") 3 (some shared))]
                         (hash (help-{index} 3 (str \"te\" \"xt\") item (cons item (empty))))))\n"
                )
            })
            .collect();
        let program = format!("{TYPES}{functions}{calls}");
        let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(Packages::default()));
        if let Err(errors) = compiler.load_file("test", &program) {
            panic!("{}\n{program}", Error::Compile(errors).render(&compiler.sources, false));
        }
        let [borrowing, naive] = [false, true].map(|naive| {
            let options = Options { checked: true, naive, ..Options::default() };
            whole_results(&compiler, options)
                .unwrap_or_else(|e| panic!("seed {seed}, naive: {naive}: {e}\n{program}"))
        });
        assert_eq!(borrowing, naive, "seed {seed}\n{program}");
    }
}

fn whole_results(compiler: &Compiler, options: Options) -> Result<Vec<i64>, String> {
    let state = compiler.state();
    let exports: Vec<_> = (state.defs())
        .filter(|(_, def)| def.export.is_some())
        .map(|(id, def)| (def.name.clone(), id))
        .collect();
    let output = emit::module(state, &exports, options);
    let engine = Engine::default();
    let module = Module::new(&engine, &output.wasm).map_err(|e| format!("{e:?}"))?;
    let mut store = Store::new(&engine, ());
    let mut linker = Linker::new(&engine);
    linker.define_unknown_imports_as_traps(&module).unwrap();
    let instance = linker.instantiate(&mut store, &module).unwrap();
    if let Some(initialize) = instance.get_func(&mut store, "_initialize") {
        initialize.call(&mut store, &[], &mut []).unwrap();
    }
    let memory = instance.get_memory(&mut store, emit::MEMORY).unwrap();
    let mut results = Vec::new();
    for (name, _) in &exports {
        let before = runtime::blocks(memory.data(&store), output.heap_start)?;
        let function = instance.get_func(&mut store, name).unwrap();
        let mut result = [Val::I64(0)];
        function.call(&mut store, &[], &mut result).map_err(|e| format!("{name}: {e:?}"))?;
        let after = runtime::blocks(memory.data(&store), output.heap_start)?;
        heap::difference(&before, &after, &output.tags).map_err(|e| format!("{name}: {e}"))?;
        results.push(result[0].i64().unwrap_or_else(|| result[0].unwrap_i32().into()));
    }
    Ok(results)
}

/// Lending what is new in each round would leave work to do after each call.
#[test]
fn functions_that_call_each_other_last_need_no_more_stack() {
    let program = "
        (defn tick ^s64 [^s64 n ^string text]
          (if (= n 0) (byte-count text) (tock (dec n) (str \"t\" \"ick\"))))
        (defn tock ^s64 [^s64 n ^string text]
          (if (= n 0) (byte-count text) (tick (dec n) (str \"t\" \"ock!\"))))
        (defn ^:export case-0 ^s64 [] (tick 500001 (str \"a\" \"b\")))";
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(Packages::default()));
    compiler.load_file("test", program).unwrap();
    for naive in [false, true] {
        let options = Options { checked: true, naive, ..Options::default() };
        assert_eq!(whole_results(&compiler, options), Ok(vec![4]));
    }
}

#[test]
fn random_whole_programs_1() {
    run_whole(0..25);
}

#[test]
fn random_whole_programs_2() {
    run_whole(1000..1025);
}

#[test]
fn random_whole_programs_3() {
    run_whole(2000..2025);
}

#[test]
fn random_whole_programs_4() {
    run_whole(3000..3025);
}
