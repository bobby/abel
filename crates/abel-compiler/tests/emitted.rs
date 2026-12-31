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
    // `add` takes the place of its only call.
    assert_eq!(found.functions, 1);
    assert!(found.sections.is_empty(), "{:?}", found.sections);
}

/// Versions of a function for types that look the same are one, also if they call each other.
#[test]
fn equal_functions_are_shared() {
    let text = |second: &str| {
        format!(
            "(defrecord A [^s64 a]) (defrecord B [^s64 b])
             (defn last-of [items i] (if (< (+ i 1) (count items)) (last-of items (+ i 1)) (nth items i)))
             (defn main ^s64 [^s64 n]
               (+ (:a (last-of [(->A n) (->A 2)] 0)) {second}))"
        )
    };
    let (same, equal, other) = (
        compile(&text("(:a (last-of [(->A n) (->A 3)] 0))")),
        compile(&text("(:b (last-of [(->B n) (->B 3)] 0))")),
        compile(&text("(if (last-of [true false] 0) 1 2)")),
    );
    // Small ones can take the place of calls instead, so the numbers of functions can differ.
    println!("same: {}, equal: {}, other: {}", same.size, equal.size, other.size);
    assert!(equal.size < same.size + same.size / 20);
    assert!(other.size > same.size + same.size / 5);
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
    // Only what is called twice, or calls itself, is a function of its own.
    assert_eq!((found.functions, found.indirect_calls), (3, 0));
    assert!(found.sections.is_empty(), "{:?}", found.sections);
    // Also one that is given to another function, even if functions make it.
    let twice = "(defn twice ^s64 [^(Fn [s64] s64) f ^s64 x] (f (f x)))";
    let found = compile(&format!("{twice} (defn main ^s64 [^s64 n] (twice (comp inc dec) n))"));
    assert_eq!(found.indirect_calls, 0);
    assert!(found.sections.is_empty(), "{:?}", found.sections);
    // Only one that isn't known goes through the table.
    let found = compile(&format!(
        "{twice} (defn main ^s64 [^s64 n] (twice (nth (array inc dec) (rem n 2)) n))"
    ));
    assert!(found.indirect_calls >= 2);
    assert!(found.sections.contains("table"));
}

/// Copies of functions for others that they are given can't get out of hand. Here, each level
/// calls the one below twice, with functions that contain more and more others.
#[test]
fn copies_for_known_functions_are_limited() {
    let program = |levels: usize| {
        let mut text = "(defn level0 ^s64 [^(Fn [s64] s64) f ^s64 x] (f (f x)))".to_owned();
        for level in 1..=levels {
            let below = level - 1;
            text += &format!(
                "(defn level{level} ^s64 [^(Fn [s64] s64) f ^s64 x]
                   (level{below} (fn [y] (+ (f y) (level{below} f {level}))) (level{below} f x)))"
            );
        }
        text + &format!("(defn main ^s64 [^s64 n] (level{levels} (fn [x] (+ x n)) n))")
    };
    let sizes = [4, 8, 16, 32].map(|levels| compile(&program(levels)).size);
    println!("{sizes:?}");
    assert!(sizes[3] < 40 * 1024, "{sizes:?}");
}

/// A program carries only the parts of the runtime that it uses.
#[test]
fn small_programs_stay_small() {
    let literal = compile("(defn main ^s64 [] (byte-count \"text\"))");
    let strings = compile("(defn main ^string [^string a ^string b] (str a b))");
    println!("literal: {} bytes, joining strings: {} bytes", literal.size, strings.size);
    assert!(literal.size < 100);
    assert!(strings.size < 1450);
}

/// Functions that only look at a value, also recursive ones, don't count references.
#[test]
fn what_is_only_looked_at_is_not_counted() {
    let program = |body: &str| {
        let text = format!(
            "(defvariant Chain (end) (link [^string text ^Chain rest]))
             (defn links ^s64 [^Chain chain]
               (match chain (end) 0 (link _ rest) (+ 1 (links rest))))
             (defn longest ^s64 [^Chain chain ^s64 most]
               (match chain (end) most
                 (link text rest) (longest rest (max most (byte-count text)))))
             (defn main [^Chain chain] {body})"
        );
        let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(NoWit));
        compiler.load_file("test", &text).unwrap_or_else(|e| panic!("{e:?}"));
        let main = compiler.state().defs().find(|(_, def)| def.name == "main").unwrap().0;
        let exports = [("main".to_owned(), main)];
        [false, true].map(|naive| {
            let options = Options { names: true, naive, ..Options::default() };
            let wasm = emit::module(compiler.state(), &exports, options).wasm;
            // The names say whether the function that counts is there at all.
            wasm.windows(6).any(|window| window == b"retain")
        })
    };
    assert_eq!(program("(+ (links chain) (links chain) (longest chain 0))"), [false, true]);
    // This one needs a second owner.
    assert_eq!(program("(tuple chain chain)"), [true, true]);
}

/// Each type that a generic function is used with adds one function, if there are several calls,
/// and types that only unused code needs add none.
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
    assert_eq!(functions("(id n)"), 1);
    assert_eq!(functions("(+ (id n) (id n))"), 2);
    assert_eq!(functions("(twice (twice n))"), 3);
    assert_eq!(functions("(if (= (twice true) (twice false)) (twice (twice n)) (id 1))"), 5);
    assert!(compile(&text("(twice n)")).sections.is_empty());
}
