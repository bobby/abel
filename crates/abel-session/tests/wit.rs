//! Builds components for WIT worlds.

use abel_compiler::{Compiler, NoLoader};
use abel_session::{Error, Program};
use abel_wit::Packages;

const WIT: &str = "
package demo:math@1.2.0;

interface types {
  type count = u32;
}

interface api {
  use types.{count};
  add: func(a: s64, b: s64) -> s64;
  half: func(n: count) -> count;
  is-big: func(x: f32) -> bool;
}

interface other {
  add: func(a: u8, b: u8) -> u8;
}

world math {
  export api;
  export next: func(c: char) -> char;
  export ignore: func(x: s8);
}

world two { export api; export other; }
world hard { export text: func(s: string); export mode: func(m: mode); flags mode { a }
  export error: func(e: error-context); }
";

const MATH: &str = "
(def one 1)
(def two (+ one one))
(defn unused [x] (* x 12345))
(defn ^:export add [a b] (+ a b))
(defn ^:export half [n] (quot n 2))
(defn ^:export is-big [x] (> x 100))
(defn ^{:export \"next\"} following [c] (char (+ (u32 c) 1)))
(defn ^:export ignore [x] unit)
";

fn build(world: &str, text: &str) -> Result<(Compiler, abel_wit::Component), String> {
    let world = Packages::parse(WIT, Some(world)).unwrap();
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(world.clone()));
    let built = compiler.load_file("math.abel", text).and_then(|_| world.build(&compiler));
    match built {
        Ok(component) => Ok((compiler, component)),
        Err(e) => Err(Error::Compile(e).render(&compiler.sources, false)),
    }
}

fn error(world: &str, text: &str) -> String {
    build(world, text).err().expect("the build should fail")
}

#[test]
fn a_scalar_world() {
    let (_, component) = build("math", MATH).unwrap_or_else(|e| panic!("{e}"));
    let program = Program::new(&component.bytes).unwrap();
    let call = |text| program.call(text, None).unwrap();
    assert_eq!(call("add(1, -2)").as_deref(), Some("-1"));
    // `half` works on `u32`, which only the WIT says.
    assert_eq!(call("half(4294967295)").as_deref(), Some("2147483647"));
    assert_eq!(call("demo:math/api@1.2.0#is-big(100.5)").as_deref(), Some("true"));
    assert_eq!(call("next('a')").as_deref(), Some("'b'"));
    assert_eq!(call("next(',')").as_deref(), Some("'-'"));
    assert_eq!(call("ignore(-1)"), None);
    for (call, message) in [
        ("add(1)", "needs 2 arguments, found 1"),
        ("add(1, x)", "invalid argument `x` for `b`"),
        ("nope()", "doesn't export `nope`"),
        ("add", "expected a call"),
        ("add(9223372036854775807, 1)", "unreachable"),
    ] {
        let Err(Error::Trap(diagnostic)) = program.call(call, None) else { panic!("{call}") };
        assert!(diagnostic.message.contains(message), "{call}: {}", diagnostic.message);
    }
}

/// Only reachable code is in the output, and a small world stays small.
#[test]
fn size() {
    let (_, component) = build("math", MATH).unwrap_or_else(|e| panic!("{e}"));
    println!("core module: {} bytes", component.core_size);
    assert!(component.core_size < 2048);
    let without = build("math", &MATH.replace("(defn unused [x] (* x 12345))\n", "")).ok().unwrap();
    assert_eq!(component.core_size, without.1.core_size);
    // Building twice gives the same bytes.
    assert_eq!(component.bytes, build("math", MATH).ok().unwrap().1.bytes);
}

#[test]
fn values_are_initialized_when_the_component_is() {
    let world = "package a:b; world w { export get: func() -> s64; }";
    let world = Packages::parse(world, Some("w")).unwrap();
    let text =
        "(def c (* b 2)) (def a 20) (def b (f a)) (defn f [x] (+ x 1)) (defn ^:export get [] c)";
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(world.clone()));
    compiler.load_file("a.abel", text).unwrap();
    let component = world.build(&compiler).unwrap();
    let program = Program::new(&component.bytes).unwrap();
    assert_eq!(program.call("get()", None).unwrap().as_deref(), Some("42"));
}

#[test]
fn mismatched_exports() {
    let cases = [
        ("(defn ^:export subtract [a b] (- a b))", "the world `math` doesn't export `subtract`"),
        ("(defn ^:export add [a] a)", "has 2 parameters, but this function has 1"),
        ("(defn ^:export add [a b] true)", "expected `s64`, found `bool`"),
        ("(defn ^:export add [^u8 a b] a)", "expected `s64`, found `u8`"),
        ("(def ^:export add 1)", "only functions and types can be exported"),
        ("(defn ^{:export 5} add [a b] a)", "`:export` needs a string"),
        (
            "(defn ^{:export \"demo:math/nope#add\"} add [a b] a)",
            "doesn't export `demo:math/nope#add`",
        ),
    ];
    for (text, message) in cases {
        let error = error("math", text);
        assert!(error.contains(message) && error.contains("--> math.abel:1:"), "{text}: {error}");
    }
}

#[test]
fn missing_and_duplicate_exports() {
    let missing = error("math", &MATH.replace("^:export half", "half"));
    assert!(missing.contains("nothing implements `demo:math/api@1.2.0#half`"), "{missing}");
    assert!(missing.contains("math.abel:6:7") && missing.contains("add `^:export`"), "{missing}");
    let twice = error("math", &format!("{MATH}(defn ^{{:export \"next\"}} again [c] c)"));
    assert!(twice.contains("`next` is exported twice"), "{twice}");
}

#[test]
fn ambiguous_names_need_an_interface() {
    let ambiguous = error("two", "(defn ^:export add [a b] (+ a b))");
    assert!(ambiguous.contains("several exported interfaces have a function `add`"), "{ambiguous}");
    let text = "
(defn ^{:export \"demo:math/api#add\"} add [a b] (+ a b))
(defn ^{:export \"demo:math/other@1.2.0#add\"} add-small [a b] (+ a b))
(defn ^:export half [n] n)
(defn ^:export is-big [x] true)";
    let (compiler, component) = build("two", text).unwrap_or_else(|e| panic!("{e}"));
    let program = Program::new(&component.bytes).unwrap();
    let source = Some((compiler.state(), &compiler.sources, &component.sites[..]));
    let call = |text| program.call(text, source);
    assert_eq!(call("demo:math/api@1.2.0#add(200, 100)").unwrap().as_deref(), Some("300"));
    let Err(Error::Trap(trap)) = call("demo:math/other@1.2.0#add(200, 100)") else { panic!() };
    assert_eq!(trap.message, "integer overflow");
    let Err(Error::Trap(trap)) = call("add(1, 2)") else { panic!() };
    assert!(trap.message.contains("ambiguous"));
}

#[test]
fn unsupported_types_say_so() {
    let text = error("hard", "(defn ^:export text [s] unit)");
    assert!(!text.contains("can't export `text`"), "{text}");
    let mode = error("hard", "(defn ^:export mode [m] (assert (:a m)))");
    assert!(!mode.contains("can't export `mode`"), "{mode}");
    let context = error("hard", "(defn ^:export error [e] unit)");
    assert!(context.contains("`error-context` values aren't supported yet"), "{context}");
}
