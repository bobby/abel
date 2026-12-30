//! What generated modules contain, and what they leave out.

use abel_compiler::emit::{self, Options};
use abel_compiler::{Compiler, NoLoader, NoWit};
use std::collections::BTreeSet;
use wasmparser::{Operator, Parser, Payload};

struct Contents {
    size: usize,
    functions: u32,
    indirect_calls: usize,
    /// Which of these it has: a table, a memory, globals.
    sections: BTreeSet<&'static str>,
}

/// Compiles definitions of which the one named `main` is exported.
fn compile(text: &str) -> Contents {
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(NoWit));
    compiler.load_file("test", text).unwrap_or_else(|e| panic!("{e:?}"));
    let state = compiler.state();
    let main = state.defs().find(|(_, def)| def.name == "main").unwrap().0;
    let wasm = emit::component(state, &[("main".into(), main)], &[], Options::default()).wasm;
    let mut found =
        Contents { size: wasm.len(), functions: 0, indirect_calls: 0, sections: BTreeSet::new() };
    for payload in Parser::new(0).parse_all(&wasm) {
        match payload.unwrap() {
            Payload::TableSection(_) => _ = found.sections.insert("table"),
            Payload::MemorySection(_) => _ = found.sections.insert("memory"),
            Payload::GlobalSection(_) => _ = found.sections.insert("globals"),
            Payload::FunctionSection(section) => found.functions = section.count(),
            Payload::CodeSectionEntry(body) => {
                for operator in body.get_operators_reader().unwrap() {
                    if let Operator::CallIndirect { .. } | Operator::ReturnCallIndirect { .. } =
                        operator.unwrap()
                    {
                        found.indirect_calls += 1;
                    }
                }
            }
            _ => {}
        }
    }
    found
}

#[test]
fn scalars_need_no_memory() {
    let found = compile(
        "(defrecord Point [^s64 x ^s64 y])
         (defn unused [] \"text\")
         (defn add [^Point a ^Point b] (->Point (+ (:x a) (:x b)) (+ (:y a) (:y b))))
         (defn main ^s64 [^s64 n] (:x (add (->Point n 1) (->Point 2 3))))",
    );
    assert_eq!(found.functions, 2);
    assert!(found.sections.is_empty(), "{:?}", found.sections);
}

#[test]
fn known_functions_are_called_directly() {
    let found = compile(
        "(defn helper [f] (+ f 1))
         (defn main ^s64 [^s64 n]
           (let [add (fn [x] (+ x n))
                 down (fn down ^s64 [^s64 i] (if (zero? i) (add i) (down (dec i))))]
             (helper (add (down n)))))",
    );
    assert_eq!((found.functions, found.indirect_calls), (4, 0));
    assert!(found.sections.is_empty(), "{:?}", found.sections);
    // Only a function that is used as a value goes through the table.
    let found = compile(
        "(defn twice ^s64 [^(Fn [s64] s64) f ^s64 x] (f (f x)))
         (defn main ^s64 [^s64 n] (twice inc n))",
    );
    assert!(found.indirect_calls >= 2);
    assert!(found.sections.contains("table"));
}

/// A program carries only the parts of the runtime that it uses.
#[test]
fn small_programs_stay_small() {
    let literal = compile("(defn main ^s64 [] (byte-count \"text\"))");
    let strings = compile("(defn main ^string [^string a ^string b] (str a b))");
    println!("literal: {} bytes, joining strings: {} bytes", literal.size, strings.size);
    assert!(literal.size < 400);
    assert!(strings.size < 1000);
}

/// Each type that a generic function is used with adds one function, and types that only
/// unused code needs add none.
#[test]
fn only_reachable_specializations_are_emitted() {
    let text = |main: &str| {
        format!(
            "(defn id [x] x)
             (defn twice [x] (id (id x)))
             (defn unused [] (twice \"text\"))
             (defn unused-generic [x] (tuple (twice x) (twice (some x))))
             (defn main ^s64 [^s64 n] {main})"
        )
    };
    let functions = |main: &str| compile(&text(main)).functions;
    assert_eq!(functions("n"), 1);
    assert_eq!(functions("(id n)"), 2);
    assert_eq!(functions("(twice (twice n))"), 3);
    assert_eq!(functions("(if (twice true) (twice n) (id 1))"), 5);
    assert!(compile(&text("(twice n)")).sections.is_empty());
}
