//! Runs the `abel` command as a user would.

use std::io::Write;
use std::path::Path;
use std::process::{Command, Output, Stdio};

struct Project(tempfile::TempDir);

const WIT: &str = "
package demo:math;
interface api { add: func(a: u32, b: u32) -> u32; }
world math { export api; export is-even: func(n: s64) -> bool; }
";

impl Project {
    fn empty() -> Self {
        Self(tempfile::tempdir().unwrap())
    }

    fn math() -> Self {
        let project = Self::empty();
        project.write("abel.edn", "{:paths [\"src\"] :wit [\"wit\"] :world \"demo:math/math\"}");
        project.write("wit/math.wit", WIT);
        project.write(
            "src/math/core.abel",
            "(ns math.core (:require [math.parity :as p]))
             (defn ^:export add [a b] (+ a b))
             (defn ^:export is-even [n] (p/even? n))",
        );
        project
            .write("src/math/parity.abel", "(ns math.parity)\n(defn even? [n] (zero? (mod n 2)))");
        project
    }

    fn write(&self, path: &str, text: &str) {
        let path = self.0.path().join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }

    fn path(&self) -> &Path {
        self.0.path()
    }

    fn abel(&self, args: &[&str]) -> Output {
        self.abel_with(args, "")
    }

    fn abel_with(&self, args: &[&str], input: &str) -> Output {
        self.abel_in("", args, input)
    }

    /// Records a session in one of its directories, and replays it where nothing of the project is.
    /// Returns what the session printed.
    fn recorded(&self, directory: &str, input: &str) -> String {
        let shown = stdout(self.abel_in(directory, &["repl", "--log=effects"], input));
        let logs = self.path().join(directory).join(".abel/sessions");
        let log = std::fs::read_dir(logs).unwrap().next().unwrap().unwrap().path();
        let elsewhere = Self::empty();
        std::fs::rename(log, elsewhere.path().join("log")).unwrap();
        let replayed = stdout(elsewhere.abel(&["replay", "log"]));
        assert!(replayed.ends_with(", with the same results.\n"), "{replayed}");
        shown
    }

    /// Runs `abel` in one of the project's directories.
    fn abel_in(&self, directory: &str, args: &[&str], input: &str) -> Output {
        let mut child = Command::new(env!("CARGO_BIN_EXE_abel"))
            .args(args)
            .current_dir(self.path().join(directory))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(input.as_bytes()).unwrap();
        child.wait_with_output().unwrap()
    }
}

fn stdout(output: Output) -> String {
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{error}");
    String::from_utf8(output.stdout).unwrap()
}

fn stderr(output: Output) -> String {
    assert_eq!(output.status.code(), Some(1));
    String::from_utf8(output.stderr).unwrap()
}

#[test]
fn a_source_file() {
    let project = Project::empty();
    project.write(
        "hello.abel",
        "(defn ^:export main [] (triple 14))\n(defn ^:export triple [x] (* x 3))",
    );
    assert_eq!(stdout(project.abel(&["run", "hello.abel"])), "42\n");
    assert_eq!(stdout(project.abel(&["run", "hello.abel", "--invoke", "triple(-5)"])), "-15\n");
    let error =
        stderr(project.abel(&["run", "hello.abel", "--invoke", "triple(9223372036854775807)"]));
    assert!(error.contains("error: integer overflow\n --> hello.abel:2:"), "{error}");
    assert!(stdout(project.abel(&["build", "hello.abel"])).starts_with("wrote hello.wasm ("));
    assert_eq!(stdout(project.abel(&["run", "hello.wasm", "--invoke", "triple(2)"])), "6\n");
}

#[test]
fn what_makes_a_component_large() {
    let project = Project::empty();
    project.write(
        "main.abel",
        "(ns main)
         (defn twice [text] (str text text))
         (defn ^:export greet [^string name] (twice (str \"Hello \" name)))",
    );
    let text = stdout(project.abel(&["build", "main.abel", "--sizes"]));
    let sizes: Vec<usize> = (text.lines().skip_while(|line| !line.contains("bytes  ")).skip(1))
        .take_while(|line| !line.is_empty())
        .map(|line| line.split_whitespace().next().unwrap().parse().unwrap())
        .collect();
    let total = text.split("of which ").nth(1).unwrap().split(' ').next().unwrap();
    assert_eq!(sizes.iter().sum::<usize>(), total.parse().unwrap(), "{text}");
    for part in ["the compiler", "main/greet (", "runtime ("] {
        assert!(text.contains(part), "{part}: {text}");
    }
    assert!(!stdout(project.abel(&["build", "main.abel"])).contains("runtime"));
}

#[test]
fn a_file_finds_its_neighbors() {
    let project = Project::empty();
    project.write(
        "lib/a/main.abel",
        "(ns a.main (:require [a.b :as b]))\n(defn ^:export main [] (b/f))",
    );
    project.write("lib/a/b.abel", "(ns a.b)\n(defn f [] 5)");
    assert_eq!(stdout(project.abel(&["run", "lib/a/main.abel"])), "5\n");
}

#[test]
fn a_project() {
    let project = Project::math();
    assert_eq!(stdout(project.abel(&["check"])), "");
    assert!(!project.path().join("target").exists());
    assert_eq!(stdout(project.abel(&["run", "--invoke", "is-even(7)"])), "false\n");
    stdout(project.abel(&["build", "-o", "out/math.wasm"]));
    let file = project.path().join("out/math.wasm");
    assert_eq!(stdout(project.abel(&["run", "out/math.wasm", "--invoke", "add(1, 2)"])), "3\n");
    // The standard command can run it too.
    if let Ok(output) =
        Command::new("wasmtime").args(["run", "--invoke", "add(1, 2)"]).arg(file).output()
    {
        assert_eq!(stdout(output), "3\n");
    }
}

#[test]
fn a_project_with_errors() {
    let project = Project::math();
    project.write(
        "src/math/parity.abel",
        "(ns math.parity)\n(defn even? [n] (mod n 2))\n(defn f [] x)",
    );
    let error = stderr(project.abel(&["build"]));
    assert!(error.contains("--> src/math/parity.abel:3:12"), "{error}");
    assert!(!project.path().join("target").exists());
    project.write("src/math/parity.abel", "(ns math.parity)\n(defn even? [n] (mod n 2))");
    let error = stderr(project.abel(&["check"]));
    assert!(error.contains("expected `bool`") && error.contains("is-even"), "{error}");
    // The REPL starts anyway.
    assert_eq!(stdout(project.abel_with(&["repl"], "(+ 1 2)")), "3\n");
}

#[test]
fn mistakes_in_the_project_file() {
    let project = Project::math();
    for (text, message) in [
        ("{:paths [\"sources\"]}", "abel.edn:1:10"),
        ("{:path [\"src\"]}", "unknown setting `:path`"),
        ("[]", "must contain one map"),
        ("{:world \"demo:math/math\"}", "`:world` needs `:wit`"),
        ("{:wit [\"wit\"] :world \"demo:math/nope\"}", "nope"),
    ] {
        project.write("abel.edn", text);
        let error = stderr(project.abel(&["check"]));
        assert!(error.contains(message), "{text}: {error}");
    }
    let error = stderr(Project::empty().abel(&["check"]));
    assert!(error.contains("name a file"), "{error}");
}

#[test]
fn a_piped_session() {
    let project = Project::math();
    let input = "(ns user (:require [math.core :as m]))\n(m/add 1 2)\n(def x\n  5)\n(bit-and x 1.5)\nx :repl/quit x";
    let output = project.abel_with(&["repl"], input);
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.starts_with("; in user\n3\n; x : s64\nerror: expected an integer"), "{text}");
    assert!(text.ends_with("\n5\n"), "{text}");
}

/// What a task waits for isn't stopped between forms.
#[test]
fn tasks_wait_between_forms() {
    let input = "(ns user (:require [abel.time :as time]))
        (def t (spawn (time/sleep (time/ms 20)) (+ 1 2)))
        (+ 1 1)
        (join t)
        (do (spawn (time/sleep (time/ms 20)) (println \"last\")) unit)";
    let shown = stdout(Project::empty().abel_with(&["repl"], input));
    assert_eq!(shown, "; in user\n; t : (Task s64)\n2\n3\nunit\nlast\n");
}

/// A task that waits keeps what is bound in it, unless the definition gets another type.
#[test]
fn bindings_outlive_a_definition() {
    let text = "(ns user (:require [abel.time :as time]))
(def ^:dynamic *limit* 16)
(defn limit [] (str *limit*))
(defn later [] (binding [*limit* 5] (spawn (do (time/sleep (time/ms 30)) (limit)))))
(def kept (later))
(def ^:dynamic *limit* 20)
(str (join kept) \" \" (limit))
(def old (later))
(def ^:dynamic *limit* [\"none\"])
(str (join old) \" \" (limit))
";
    let output = stdout(Project::empty().abel_with(&["repl"], text));
    assert!(output.contains("\"5 20\""), "{output}");
    assert!(output.contains("\"[\\\"none\\\"] [\\\"none\\\"]\""), "{output}");
}

/// A form that fails takes nothing from the tasks that it started, although it was the first to
/// print.
#[test]
fn tasks_outlive_a_form_that_fails() {
    let input = "(ns user (:require [abel.time :as time]))
        (do (spawn (time/sleep (time/ms 30)) (println \"still\"))
            (time/sleep (time/ms 1))
            (? (none))
            unit)
        (time/sleep (time/ms 60))
        (println \"end\")";
    let shown = String::from_utf8(Project::empty().abel_with(&["repl"], input).stdout).unwrap();
    assert!(shown.starts_with("; in user\nerror: this failed with `(none)`\n"), "{shown}");
    assert!(shown.ends_with("\nstill\nunit\nend\nunit\n"), "{shown}");
}

#[test]
fn the_example_works() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/math");
    let run = |call| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_abel"));
        stdout(command.args(["run", "--invoke", call]).current_dir(&root).output().unwrap())
    };
    assert_eq!(run("gcd(48, 18)"), "6\n");
    assert_eq!(run("is-prime(91)"), "false\n");
}

/// Tests in the example are run too.
#[test]
fn the_example_passes_its_tests() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/math");
    let mut command = Command::new(env!("CARGO_BIN_EXE_abel"));
    let text = stdout(command.arg("test").current_dir(&root).output().unwrap());
    assert!(text.ends_with(" passed, 0 failed\n"), "{text}");
}

#[test]
fn the_service_works() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/shop");
    let run = |args: &[&str]| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_abel"));
        stdout(command.args(args).current_dir(&root).output().unwrap())
    };
    let tea = r#"{"name":"tea","price":{"cents":450,"currency":"EUR"},"tags":[]}"#;
    let answer = run(&["run", "--", "post", "/items", tea]);
    assert!(answer.starts_with("201\n{\"id\":1,"), "{answer}");
    let text = run(&["test"]);
    assert!(text.ends_with(" passed, 0 failed\n"), "{text}");
}

/// Tests of the library that are written in Abel.
#[test]
fn the_library_has_tests() {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/library");
    let mut count = 0;
    for entry in directory.read_dir().unwrap() {
        let mut command = Command::new(env!("CARGO_BIN_EXE_abel"));
        let text = stdout(command.arg("test").arg(entry.unwrap().path()).output().unwrap());
        assert!(text.ends_with(" passed, 0 failed\n"), "{text}");
        count += 1;
    }
    assert!(count >= 2);
}

const SHOP_WIT: &str = "package demo:shop;
interface clock { now: func() -> u64; later: async func() -> u64; }
world shop { import clock; export age: func(born: u64) -> u64; }";

fn shop_with_tests(tests: &str) -> Project {
    let project = Project::empty();
    project.write("abel.edn", "{:wit [\"shop.wit\"] :world \"shop\"}");
    project.write("shop.wit", SHOP_WIT);
    project.write(
        "src/shop/core.abel",
        "(ns shop.core (:require [\"demo:shop/clock\" :as clock]))
(defn ^:export age [born] (- (clock/now) born))",
    );
    let header = "(ns shop.core-test
  (:require [abel.test :refer [deftest is testing]]
            [shop.core :as shop]
            [\"demo:shop/clock\" :as clock]))";
    project.write("test/shop/core-test.abel", &format!("{header}\n{tests}"));
    project
}

#[test]
fn passing_tests() {
    let project = shop_with_tests(
        "(deftest sums (is (= 3 (+ 1 2))) (is (< 1 2 3) \"order\") (is (not false)))
(deftest ages
  (let [calls (atom 0)]
    (with-redefs [clock/now (fn [] (swap! calls inc) 42)]
      (is (= 2 (shop/age 40))))
    (is (= 1 @calls))))",
    );
    let all = "ok     shop.core-test/sums\nok     shop.core-test/ages\n2 passed, 0 failed\n";
    assert_eq!(stdout(project.abel(&["test"])), all);
    let one = "ok     shop.core-test/ages\n1 passed, 0 failed, 1 not run\n";
    assert_eq!(stdout(project.abel(&["test", "--filter", "age"])), one);
    assert_eq!(stdout(project.abel(&["test", "-f", "sums", "-f", "ages"])), all);
    let error = stderr(project.abel(&["test", "-f", "nothing"]));
    assert_eq!(error, "error: none of the 2 tests has such a name\n");
    // They aren't a part of the program.
    stdout(project.abel(&["build"]));
    project.write("test/shop/bad.abel", "(ns shop.bad)\n(defn f [] (+ 1 \"\"))");
    stdout(project.abel(&["build"]));
    let error = stderr(project.abel(&["test"]));
    assert!(error.contains("--> test/shop/bad.abel:2:"), "{error}");
    project.write("test/shop/bad.abel", "(ns shop.bad)");
    project.write("test/shop/core.abel", "(ns shop.core)");
    let error = stderr(project.abel(&["test"]));
    assert!(error.contains("both have the namespace `shop.core`"), "{error}");
}

#[test]
fn failing_tests() {
    let project = shop_with_tests(
        "(defrecord Node [^(Atom (Option Node)) next])
(deftest checks
  (let [x 5]
    (testing \"numbers\"
      (is (= 3 (+ 1 x)) \"sums\")
      (testing \"order\" (is (< 9 x (+ x 1)))))
    (is (= [\"a\"] [(str \"b\" x)]))
    (is (zero? x))))
(deftest traps
  (with-redefs [clock/now (fn [] 1)]
    (is (= 1 2))
    (shop/age 40)))
(deftest unreplaced (shop/age 1))
(deftest leaks
  (let [node (->Node (atom (none)))]
    (reset! (:next node) (some node))
    unit))
(deftest last (is true))",
    );
    let output = project.abel(&["test"]);
    assert_eq!(output.status.code(), Some(1));
    let expected = "\
failed shop.core-test/checks

error: sums
 --> test/shop/core-test.abel:9:11
9 |       (is (= 3 (+ 1 x)) \"sums\")
  |           ^^^^^^^^^^^^^
  = expected: 3
  = actual:   6
  = testing numbers

error: this check failed
  --> test/shop/core-test.abel:10:28
10 |       (testing \"order\" (is (< 9 x (+ x 1)))))
   |                            ^^^^^^^^^^^^^^^
   = x:       5
   = (+ x 1): 6
   = testing numbers, order

error: this check failed
  --> test/shop/core-test.abel:11:9
11 |     (is (= [\"a\"] [(str \"b\" x)]))
   |         ^^^^^^^^^^^^^^^^^^^^^^^
   = expected: [\"a\"]
   = actual:   [\"b5\"]

error: this check failed
  --> test/shop/core-test.abel:12:9
12 |     (is (zero? x))))
   |         ^^^^^^^^^

failed shop.core-test/traps

error: this check failed
  --> test/shop/core-test.abel:15:9
15 |     (is (= 1 2))
   |         ^^^^^^^
   = expected: 1
   = actual:   2

error: integer overflow
 --> src/shop/core.abel:2:27
2 | (defn ^:export age [born] (- (clock/now) born))
  |                           ^^^^^^^^^^^^^^^^^^^^

failed shop.core-test/unreplaced

error: nothing implements `demo:shop/clock#now`
  = list a component that exports it in `:components` in `abel.edn`

failed shop.core-test/leaks

error: the test `leaks` leaves memory that nothing can use
  --> test/shop/core-test.abel:18:10
18 | (deftest leaks
   |          ^^^^^
   = 1 x leaked `(Atom (Option Node))`
   = values that refer to each other in a cycle are never freed

ok     shop.core-test/last
1 passed, 4 failed
";
    let text = String::from_utf8(output.stdout).unwrap();
    assert_eq!(text, expected, "{text}");
}

#[test]
fn tests_in_a_file() {
    let project = Project::empty();
    project.write(
        "a.abel",
        "(ns a (:require [abel.test :refer [deftest is]]))
(defn half [n] (quot n 2))
(deftest halves (is (= 2 (half 4))))
(defn ^:test by-hand [] (is (= 1 (half 3))))",
    );
    let text = stdout(project.abel(&["test", "a.abel"]));
    assert_eq!(text, "ok     a/halves\nok     a/by-hand\n2 passed, 0 failed\n");
    project.write("b.abel", "(defn f [] 1)");
    assert_eq!(stdout(project.abel(&["test", "b.abel"])), "0 passed, 0 failed\n");
    assert!(stderr(project.abel(&["test"])).contains("name a file"));
}

#[test]
fn tests_at_the_prompt() {
    let project = shop_with_tests("(deftest wrong (is (= 1 2)))");
    let input = "(ns user (:require [shop.core-test :as t] [abel.test :refer [is]]))
(t/wrong)
(is (= 1 1))
(def a (atom 0))
(dotimes [i 5] (swap! a inc))
@a
(assert (= @a 6))";
    let output = project.abel_with(&["repl"], input);
    assert_eq!(output.status.code(), Some(1));
    let text = String::from_utf8(output.stdout).unwrap();
    let expected = "\
; in user
error: this check failed
 --> test/shop/core-test.abel:5:20
5 | (deftest wrong (is (= 1 2)))
  |                    ^^^^^^^
  = expected: 1
  = actual:   2

unit
true
; a : (Atom s64)
unit
5
error: the assertion failed
 --> stdin:7:1
7 | (assert (= @a 6))
  | ^^^^^^^^^^^^^^^^^

";
    assert_eq!(text, expected, "{text}");
}

/// One project implements an interface that the other imports.
#[test]
fn a_project_that_uses_a_component() {
    let wit = "package demo:shop;
interface stock {
  record item { name: string, cents: s64 }
  find: func(name: string) -> option<item>;
}
world shop { export stock; }
world till { import stock; export price: func(name: string) -> string; }";
    let shop = Project::empty();
    shop.write("abel.edn", "{:wit [\"shop.wit\"] :world \"shop\"}");
    shop.write("shop.wit", wit);
    shop.write(
        "src/shop.abel",
        "(ns shop (:require [\"demo:shop/stock\" :as stock]))
         (def tea (stock/->item \"tea\" 450))
         (defn ^:export find [name] (if (= name (:name tea)) (some tea) (none)))",
    );
    stdout(shop.abel(&["build", "--output", "shop.wasm"]));

    let till = Project::empty();
    till.write("till.wit", wit);
    std::fs::copy(shop.path().join("shop.wasm"), till.path().join("shop.wasm")).unwrap();
    till.write("abel.edn", "{:wit [\"till.wit\"] :world \"till\" :components [\"shop.wasm\"]}");
    till.write(
        "src/till.abel",
        "(ns till (:require [\"demo:shop/stock\" :as stock]))
         (defn ^:export price [name]
           (if-let [item (stock/find name)] (if (> (:cents item) 400) \"high\" \"low\") \"unknown\"))",
    );
    assert_eq!(stdout(till.abel(&["run", "--invoke", "price(\"tea\")"])), "\"high\"\n");
    assert_eq!(stdout(till.abel(&["run", "--invoke", "price(\"pie\")"])), "\"unknown\"\n");
    let input = "(ns user (:require [\"demo:shop/stock\" :as s] [till]))
(s/find \"tea\")
(till/price \"tea\")";
    let expected = "; in user\n(some (s/->item \"tea\" 450))\n\"high\"\n";
    assert_eq!(stdout(till.abel_with(&["repl"], input)), expected);
    assert_eq!(till.recorded("", input), expected);
}

/// A project uses the source, the WIT and the components of others.
#[test]
fn projects_that_depend_on_others() {
    let shop = "package demo:shop@1.0.0;
interface stock { find: func(name: string) -> option<s64>; }
world shop { export stock; }";
    let all = Project::empty();
    let abel = |directory: &str, args: &[&str], input: &str| all.abel_in(directory, args, input);
    all.write("shop/abel.edn", "{:wit [\"shop.wit\"] :world \"shop\"}");
    all.write("shop/shop.wit", shop);
    all.write(
        "shop/src/shop.abel",
        "(ns shop) (defn ^:export find [name] (if (= name \"tea\") (some 450) (none)))",
    );
    stdout(abel("shop", &["build", "-o", "../pricing/shop.wasm"], ""));

    // Its own export matters only when it is built itself.
    all.write("money/abel.edn", "{}");
    all.write(
        "money/src/money.abel",
        "(ns money) (defn ^:export show [^s64 cents] (str \"$\" (quot cents 100)))
         (defn ^:main demo [] (println (show 100)))",
    );
    all.write(
        "pricing/abel.edn",
        "{:deps [\"../money\"] :wit [\"wit\"] :components [\"shop.wasm\"]}",
    );
    all.write("pricing/wit/shop.wit", shop);
    all.write(
        "pricing/src/pricing/core.abel",
        "(ns pricing.core (:require [money] [\"demo:shop/stock\" :as stock]))
         (defn price [name] (if-let [cents (stock/find name)] (money/show cents) \"unknown\"))",
    );
    let till = "{:deps [\"../pricing\" \"../money\"] :wit [\"till.wit\"] :world \"till\"}";
    all.write("till/abel.edn", till);
    all.write(
        "till/till.wit",
        "package demo:till; world till { import demo:shop/stock@1.0.0;
           export price: func(name: string) -> string; }
         package demo:shop@1.0.0 { interface stock { find: func(name: string) -> option<s64>; }
           world shop { export stock; } }",
    );
    all.write(
        "till/src/till.abel",
        "(ns till (:require [pricing.core :as pricing] [money]))
         (defn ^:export price [name] (str (pricing/price name) \"!\"))",
    );
    let call = ["run", "--invoke", "price(\"tea\")"];
    assert_eq!(stdout(abel("till", &call, "")), "\"$4!\"\n");
    let input = "(ns user (:require [till] [money]))\n(till/price \"pie\")\n(money/show 200)";
    let expected = "; in user\n\"unknown!\"\n\"$2\"\n";
    assert_eq!(stdout(abel("till", &["repl"], input)), expected);
    assert_eq!(all.recorded("till", input), expected);

    // Two namespaces require one with a mistake, which is reported once.
    let money = std::fs::read_to_string(all.path().join("money/src/money.abel")).unwrap();
    all.write("money/src/money.abel", &money.replace("quot", "quit"));
    let error = stderr(abel("till", &["check"], ""));
    assert_eq!(error.matches("error").count(), 1, "{error}");
    assert!(error.contains("--> ../money/src/money.abel:1:"), "{error}");
    all.write("money/src/money.abel", &money);

    // The component of `pricing` is a part of what is built.
    let output = stdout(abel("till", &["build", "-o", "till.wasm"], ""));
    assert!(output.contains(", with ../pricing/shop.wasm)"), "{output}");
    let call = ["run", "till.wasm", "--invoke", "price(\"tea\")"];
    let alone = Project::empty();
    std::fs::copy(all.path().join("till/till.wasm"), alone.path().join("till.wasm")).unwrap();
    assert_eq!(stdout(alone.abel(&call)), "\"$4!\"\n");
    let output = stdout(abel("till", &["build", "-o", "till.wasm", "--no-components"], ""));
    assert!(!output.contains("with"), "{output}");
    let error = stderr(abel("till", &call, ""));
    assert!(error.contains("demo:shop/stock@1.0.0"), "{error}");

    // Another version of the component than what the program needs.
    let newer = shop.replace("1.0.0", "1.1.0");
    all.write("shop/shop.wit", &newer);
    stdout(abel("shop", &["build", "-o", "../pricing/shop.wasm"], ""));
    let error = stderr(abel("till", &["build"], ""));
    assert!(error.contains("several versions of `demo:shop/stock`"), "{error}");
    let core = std::fs::read_to_string(all.path().join("pricing/src/pricing/core.abel")).unwrap();
    all.write("pricing/src/pricing/core.abel", &core.replace("/stock\"", "/stock@1.0.0\""));
    let error = stderr(abel("till", &["build"], ""));
    let message = "the program needs `demo:shop/stock@1.0.0`, but ../pricing/shop.wasm has \
                   another version: `demo:shop/stock@1.1.0`";
    assert!(error.contains(message), "{error}");

    all.write("pricing/wit/shop.wit", &newer);
    let error = stderr(abel("till", &["check"], ""));
    let message = "this project and `../pricing` need different versions of a WIT package: \
                   `demo:shop@1.0.0` and `demo:shop@1.1.0`";
    assert!(error.contains(message), "{error}");
    all.write("pricing/wit/shop.wit", &shop.replace("s64", "s32"));
    let error = stderr(abel("till", &["check"], ""));
    assert!(error.contains("the WIT packages of `../pricing` don't fit"), "{error}");
    assert!(error.contains("`demo:shop/stock@1.0.0#find` has another type"), "{error}");

    all.write("pricing/wit/shop.wit", shop);
    all.write("till/src/money.abel", "(ns money)");
    let error = stderr(abel("till", &["check"], ""));
    assert!(error.contains("this project and `../money` both have `money`"), "{error}");
    for (settings, message) in [
        ("{:deps [\"src\"]}", "\"src\" isn't a project"),
        ("{:deps [\"../nope\"]}", "`../nope` doesn't exist"),
        ("{:deps \"../money\"}", "expected a vector of strings"),
    ] {
        all.write("till/abel.edn", settings);
        let error = stderr(abel("till", &["check"], ""));
        assert!(error.contains(message), "{settings}: {error}");
    }
}

/// `:components` can have async functions, and import from each other.
#[test]
fn a_program_waits_for_components() {
    let wit = "package demo:chain;
interface names { find: async func(id: u32) -> string; }
interface greetings { greet: async func(id: u32) -> string; }
world names-world { export names; }
world greetings-world { import names; export greetings; }
world app { import names; import greetings; export both: async func(id: u32) -> string; }";
    let build = |world: &str, name: &str, text: &str| {
        let project = Project::empty();
        project.write("abel.edn", &format!("{{:wit [\"c.wit\"] :world \"{world}\"}}"));
        project.write("c.wit", wit);
        project.write(&format!("src/{name}.abel"), text);
        stdout(project.abel(&["build", "--output", "out.wasm"]));
        project
    };
    let names =
        build("names-world", "names", "(ns names) (defn ^:export find [id] (str \"n\" id))");
    let greetings = build(
        "greetings-world",
        "greetings",
        "(ns greetings (:require [\"demo:chain/names\" :as names]))
         (defn ^:export greet [id] (str \"hello \" (names/find id)))",
    );
    let app = Project::empty();
    app.write("c.wit", wit);
    app.write(
        "src/app.abel",
        "(ns app (:require [\"demo:chain/names\" :as names]
                         [\"demo:chain/greetings\" :as greetings]))
         (defn ^:export both [id] (str (greetings/greet id) \", \" (names/find (inc id))))",
    );
    for (from, to) in [(&names, "names.wasm"), (&greetings, "greetings.wasm")] {
        std::fs::copy(from.path().join("out.wasm"), app.path().join(to)).unwrap();
    }
    // Their order doesn't matter.
    let components = "[\"greetings.wasm\" \"names.wasm\"]";
    let settings = format!("{{:wit [\"c.wit\"] :world \"app\" :components {components}}}");
    app.write("abel.edn", &settings);
    assert_eq!(stdout(app.abel(&["run", "--invoke", "both(1)"])), "\"hello n1, n2\"\n");

    // So do sessions.
    let input = "(ns user (:require [app] [\"demo:chain/names\" :as names]))
(app/both 1)
(def name (names/find 7))
(str name (names/find 8))
*1";
    let expected = "; in user\n\"hello n1, n2\"\n; name : string\n\"n7n8\"\n\
                    \"n7n8\"\n";
    assert_eq!(stdout(app.abel_with(&["repl"], input)), expected);
    assert_eq!(app.recorded("", input), expected);
    app.write(
        "test/app_test.abel",
        "(ns app_test (:require [abel.test :refer [deftest is]] [app]
                               [\"demo:chain/names\" :as names]))
         (deftest waits (is (= \"hello n1, n2\" (app/both 1))))
         (deftest replaced
           (with-redefs [names/find (fn [id] (str \"m\" id))]
             (is (= \"hello n1, n2\" (app/both 1)))))",
    );
    let output = app.abel(&["test"]);
    assert_eq!(output.status.code(), Some(1));
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains("ok     app_test/waits"), "{text}");
    assert!(text.contains("hello n1, m2"), "{text}");
    assert!(text.contains("1 passed, 1 failed"), "{text}");
}

#[test]
fn programs_with_arguments_and_streams() {
    let project = Project::empty();
    project.write(
        "greet.abel",
        "(ns greet (:require [abel.cli :as cli]))
         (defn ^:main greet [args]
           (println \"Hello\" (nth args 0) (or-else (cli/env \"PLACE\") \"-\"))
           (match (read-line)
             (some line) (do (println line) (ok unit))
             (none) (err \"no input\")))
         (defn ^:export add [^s64 a ^s64 b] (+ a b))",
    );
    let output =
        project.abel_with(&["run", "greet.abel", "--env", "PLACE=here", "--", "Ada"], "hi\n");
    assert_eq!(stdout(output), "Hello Ada here\nhi\n");
    stdout(project.abel(&["build", "greet.abel"]));
    let output = project.abel(&["run", "greet.wasm", "--", "Ada", "--env"]);
    assert_eq!(String::from_utf8_lossy(&output.stdout), "Hello Ada -\n");
    assert_eq!(stderr(output), "no input\n");
    assert_eq!(stdout(project.abel(&["run", "greet.abel", "--invoke", "add(1, 2)"])), "3\n");

    project.write(
        "stop.abel",
        "(ns stop (:require [abel.cli :as cli]))
         (defn ^:main stop [] (println \"a\") (cli/exit 42))",
    );
    let output = project.abel(&["run", "stop.abel"]);
    assert_eq!((output.status.code(), &*output.stdout), (Some(42), &b"a\n"[..]));
}

/// A project's main function can be in any of its namespaces.
#[test]
fn a_project_with_a_main_function() {
    let project = Project::empty();
    project.write("abel.edn", "{}");
    project.write("src/app/main.abel", "(ns app.main)\n(defn ^:main run [] (println \"runs\"))");
    project.write(
        "test/app/main-test.abel",
        "(ns app.main-test (:require [abel.test :refer [is]]))
         (defn ^:test speaks [] (println \"in a test\") (is (= 1 1)))",
    );
    assert_eq!(stdout(project.abel(&["run"])), "runs\n");
    let tests = stdout(project.abel(&["test"]));
    assert!(tests.starts_with("in a test\nok     app.main-test/speaks"), "{tests}");
    project.write("src/app/other.abel", "(ns app.other)\n(defn ^:main also [] unit)");
    let error = stderr(project.abel(&["build"]));
    assert!(error.contains("`wasi:cli/run@0.3.0#run` is exported twice"), "{error}");
}

/// Stops the server also if the test fails.
struct Server(std::process::Child);

impl Drop for Server {
    fn drop(&mut self) {
        self.0.kill().unwrap();
        self.0.wait().unwrap();
    }
}

/// Wasmtime's own server runs a service.
#[test]
fn a_service() {
    use std::io::{BufRead, BufReader, Read};
    let project = Project::empty();
    project.write(
        "app.abel",
        "(ns app (:require [abel.http :as http]))
         (defn send-all ^(~> unit) [^(Writer u8) writer ^s64 n]
           (when (and (> n 0) (write! writer (bytes (str n \" \")))) (recur writer (dec n))))
         (defn ^:http-handler app [^http/Request request]
           (match (:uri request)
             \"/numbers\" (match (stream)
                          (tuple writer reader)
                            (do (spawn (send-all writer 5)) (http/response reader)))
             uri (http/not-found (str \"no \" uri))))",
    );
    stdout(project.abel(&["build", "app.abel"]));
    let mut server = Command::new("wasmtime");
    server.args(["serve", "-S", "cli", "--addr", "127.0.0.1:0"]);
    server.arg(project.0.path().join("app.wasm")).stderr(Stdio::piped());
    let mut server = Server(server.spawn().unwrap());
    let mut lines = BufReader::new(server.0.stderr.take().unwrap()).lines().map_while(Result::ok);
    let line = lines.find(|line| line.contains("http://")).expect("it says where it listens");
    let address = line.split("http://").nth(1).unwrap().trim_end_matches('/').to_owned();
    let get = |path: &str| {
        let mut connection = std::net::TcpStream::connect(&address).unwrap();
        // Version 1.0 has no chunks.
        write!(connection, "GET {path} HTTP/1.0\r\nHost: a\r\n\r\n").unwrap();
        let mut answer = String::new();
        connection.read_to_string(&mut answer).unwrap();
        answer
    };
    let numbers = get("/numbers");
    assert!(numbers.contains(" 200 OK") && numbers.ends_with("\r\n\r\n5 4 3 2 1 "), "{numbers}");
    let other = get("/a");
    assert!(other.contains(" 404 ") && other.ends_with("no /a"), "{other}");
}

/// Nothing can make requests unless a flag allows it.
#[test]
fn a_program_that_makes_requests() {
    let project = Project::empty();
    project.write(
        "ask.abel",
        "(ns ask (:require [abel.http :as http] [abel.test :refer [is]]))
         (defn ask [] (str (http/get \"http://127.0.0.1:1/\")))
         (defn ^:main main [] (println (ask)))
         (defn ^:test refused [] (is (= (ask) \"(err (connection-refused))\")))",
    );
    let denied = project.abel(&["run", "ask.abel"]);
    let hint = "note: an HTTP request was denied; `--http` allows them\n";
    assert_eq!(String::from_utf8_lossy(&denied.stderr), hint);
    assert_eq!(stdout(denied), "(err (HTTP-request-denied))\n");
    let refused = "(err (connection-refused))\n";
    assert_eq!(stdout(project.abel(&["run", "ask.abel", "--http"])), refused);
    stdout(project.abel(&["build", "ask.abel"]));
    assert_eq!(stdout(project.abel(&["run", "ask.wasm", "--http"])), refused);
    let denied = project.abel(&["test", "ask.abel"]);
    assert_eq!(denied.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&denied.stdout).contains(hint));
    stdout(project.abel(&["test", "ask.abel", "--http"]));
    let form =
        "(ns user (:require [abel.http :as http]))\n(str (http/get \"http://127.0.0.1:1/\"))";
    let shown = stdout(project.abel_with(&["repl", "--http"], form));
    assert!(shown.contains("(err (connection-refused))"), "{shown}");
}

/// The network is denied at whichever step comes first.
#[test]
fn a_program_that_uses_the_network() {
    let project = Project::empty();
    project.write(
        "net.abel",
        "(ns net (:require [abel.net :as net] [\"wasi:sockets/types\" :as wasi]))
         (defn ^:export named ^(~> string) [] (str (net/connect \"127.0.0.1\" 1)))
         (defn ^:export direct ^(~> string) []
           (match (wasi/tcp-socket.create (wasi/ip-address-family.ipv4))
             (ok socket)
               (str (wasi/tcp-socket.connect socket
                 (wasi/ip-socket-address.ipv4
                   (wasi/->ipv4-socket-address 1 (tuple 127 0 0 1)))))
             (err reason) (str reason)))",
    );
    let hint = "note: the use of the network was denied; `--net` allows it\n";
    for name in ["named()", "direct()"] {
        let denied = project.abel(&["run", "net.abel", "--invoke", name]);
        assert_eq!(String::from_utf8_lossy(&denied.stderr), hint, "{name}");
        assert_eq!(stdout(denied), "\"(err (access-denied))\"\n", "{name}");
        let allowed = project.abel(&["run", "net.abel", "--invoke", name, "--net"]);
        assert_eq!(String::from_utf8_lossy(&allowed.stderr), "", "{name}");
        assert_eq!(stdout(allowed), "\"(err (connection-refused))\"\n", "{name}");
    }
    let form = "(ns user (:require [abel.net :as net]))\n(net/lookup \"localhost\")\n1";
    let shown = stdout(project.abel_with(&["repl"], form));
    assert!(shown.contains("(err (access-denied))") || shown.contains("/access-denied"), "{shown}");
    // It is said once, after the form that it is about.
    assert!(shown.contains(&format!("{hint}1\n")), "{shown}");
}

#[test]
fn a_program_that_uses_files() {
    let project = Project::empty();
    project.write("data/in", "text");
    project.write(
        "copy.abel",
        "(ns copy (:require [abel.fs :as fs] [abel.test :refer [is]]))
         (defn ^:main main []
           (? (fs/copy \"data/in\" \"data/out\"))
           (println (? (fs/slurp \"data/out\")))
           (ok unit))
         (defn ^:test found [] (is (= (fs/slurp \"data/in\") (ok \"text\"))))",
    );
    let denied = stderr(project.abel(&["run", "copy.abel"]));
    assert!(denied.contains("for example with `--dir`"), "{denied}");
    let denied = stderr(project.abel(&["run", "copy.abel", "--read-dir", "data"]));
    assert_eq!(denied, "(->Error \"data/out\" (not-permitted))\n");
    assert_eq!(stdout(project.abel(&["run", "copy.abel", "--dir", "data"])), "text\n");
    // The directory can have another name on this computer.
    project.write("elsewhere/in", "other");
    stdout(project.abel(&["build", "copy.abel"]));
    let given = ["run", "copy.wasm", "--dir", "elsewhere::data"];
    assert_eq!(stdout(project.abel(&given)), "other\n");
    assert!(project.path().join("elsewhere/out").exists());
    stdout(project.abel(&["test", "copy.abel", "--read-dir", "data"]));
    let form = "(ns user (:require [abel.fs :as fs]))\n(fs/slurp \"data/in\")";
    let shown = stdout(project.abel_with(&["repl", "--dir", "."], form));
    assert!(shown.contains("(ok \"text\")"), "{shown}");
    let missing = stderr(project.abel(&["run", "copy.abel", "--dir", "none"]));
    assert!(missing.contains("none: No such file"), "{missing}");
}

/// Whether a component that is built from a file imports a seed for hashes.
fn has_seed(project: &Project, file: &str) -> bool {
    stdout(project.abel(&["build", file, "-o", "built.wasm"]));
    let bytes = std::fs::read(project.path().join("built.wasm")).unwrap();
    let name = b"wasi:random/insecure-seed@0.3.0";
    bytes.windows(name.len()).any(|part| part == name)
}

#[test]
fn only_components_with_hashes_import_a_seed() {
    let project = Project::empty();
    project.write("plain.abel", "(defn ^:export main ^s64 [] 1)");
    assert!(!has_seed(&project, "plain.abel"));
    // The map is made before the program starts, but with the same key.
    project.write(
        "maps.abel",
        "(def all {\"a\" 1 \"b\" 2})
         (def hashed (hash \"a\"))
         (defn ^:export main ^u32 [] (if (and (= (get all (str \"a\")) (some 1))
                                            (= hashed (hash (str \"a\")))) hashed (u32 0)))",
    );
    assert!(has_seed(&project, "maps.abel"));
    let results: std::collections::BTreeSet<_> =
        (0..4).map(|_| stdout(project.abel(&["run", "maps.abel"]))).collect();
    assert!(!results.contains("0\n"));
    assert!(results.len() > 1, "{results:?}");
}

#[test]
fn a_world_without_a_seed() {
    let project = Project::empty();
    project.write("abel.edn", "{:wit [\"w.wit\"] :world \"w\"}");
    project.write("src/w.abel", "(ns w)\n(defn ^:export f [s] (count #{s \"b\"}))");
    let build = |world: &str| {
        project.write("w.wit", &format!("package demo:w;\nworld w {{ {world} }}"));
        let output = project.abel(&["build"]);
        let note = String::from_utf8_lossy(&output.stderr).into_owned();
        stdout(output);
        note
    };
    let note = build("export f: func(s: string) -> s64;");
    assert!(note.contains("`import wasi:random/insecure-seed@0.3.0;`"), "{note}");
    let import = "import wasi:random/insecure-seed@0.3.0;";
    assert_eq!(build(&format!("{import} export f: func(s: string) -> s64;")), "");
}

#[test]
fn memory_at_the_prompt() {
    let project = Project::empty();
    let input = "(defrecord Node [^s64 id ^(Atom (Option Node)) next])
:repl/mark
(def kept [(str \"a\" 1)])
(let [next (atom (none))] (reset! next (some (->Node 1 next))) unit)
:repl/memory";
    let text = stdout(project.abel_with(&["repl"], input));
    assert!(text.contains("warning: an atom in `next` can refer to itself"), "{text}");
    let report = text.split("`:repl/memory` will show what changes from now on.\n").nth(1);
    let report = report.unwrap_or_else(|| panic!("{text}"));
    let has = |ty: &str, change: &str| {
        let line = report.lines().find(|line| line.ends_with(&format!("  {ty}")));
        line.is_some_and(|line| line.split_whitespace().nth(2) == Some(change))
    };
    assert!(has("(Atom (Option Node))", "+1") && has("string", "+1"), "{report}");
    assert!(report.contains("1 circle of references lost, through `(Atom (Option Node))`"));

    project.write(
        "a.abel",
        "(defrecord ^:cyclic A [^(Atom (Option A)) a]) (defn ^:export main [] (println \"a\"))",
    );
    let output = project.abel(&["run", "a.abel"]);
    assert_eq!(String::from_utf8(output.stderr).unwrap(), "");
    project.write(
        "a.abel",
        "(defrecord A [^(Atom (Option A)) a]) (defn ^:export main [] (println \"a\"))",
    );
    let output = project.abel(&["run", "a.abel"]);
    assert_eq!(String::from_utf8(output.stdout).unwrap(), "a\n");
    assert!(String::from_utf8(output.stderr).unwrap().contains("turns this warning off"));
}

#[test]
fn formatting() {
    let project = Project::math();
    project.write("src/math/parity.abel", "(ns math.parity)\n\n(defn even? [n]\n  (zero? n))\n");
    let before = std::fs::read_to_string(project.path().join("src/math/core.abel")).unwrap();
    // `--check` changes nothing.
    let output = project.abel(&["fmt", "--check"]);
    assert_eq!(output.status.code(), Some(1));
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.ends_with("core.abel isn't formatted\n") && text.lines().count() == 1, "{text}");
    let core = project.path().join("src/math/core.abel");
    assert_eq!(std::fs::read_to_string(&core).unwrap(), before);

    assert!(stdout(project.abel(&["fmt"])).contains("core.abel"));
    assert_eq!(
        std::fs::read_to_string(&core).unwrap(),
        "(ns math.core (:require [math.parity :as p]))\n(defn ^:export add [a b] (+ a b))\n\
         (defn ^:export is-even [n] (p/even? n))\n"
    );
    assert_eq!(stdout(project.abel(&["fmt", "--check"])), "");
    assert_eq!(stdout(project.abel(&["fmt", "src"])), "");

    // What the project needs to be built doesn't have to be there.
    project.write("abel.edn", "{:components [\"missing.wasm\"]}");
    assert_eq!(stdout(project.abel(&["fmt"])), "");

    // Standard input, as editors use it.
    assert_eq!(stdout(project.abel_with(&["fmt", "-"], "(a   b)")), "(a b)\n");
    assert_eq!(project.abel_with(&["fmt", "--check", "-"], "(a   b)").status.code(), Some(1));
    // A file with an error stays as it is, and the others are formatted.
    project.write("a.abel", "(a   b");
    project.write("b.abel", "(a   b)");
    let error = stderr(project.abel(&["fmt", "a.abel", "b.abel"]));
    assert!(error.contains("a.abel:1:1"), "{error}");
    let read = |name| std::fs::read_to_string(project.path().join(name)).unwrap();
    assert_eq!([read("a.abel"), read("b.abel")], ["(a   b", "(a b)\n"]);
}

#[test]
fn likely_mistakes() {
    let project = Project::math();
    let parity = "(ns math.parity (:require [abel.string :as string]))\n\
                  (defn even? [n]\n  (let [half (quot n 2)]\n    (not (= (mod n 2) 1))))\n";
    project.write("src/math/parity.abel", parity);
    let output = project.abel(&["lint"]);
    assert_eq!(output.status.code(), Some(1));
    let text = String::from_utf8(output.stdout).unwrap();
    for part in [
        "warning: nothing uses `abel.string`\n --> src/math/parity.abel:1:28",
        "warning: nothing uses `half`",
        "= the rule is `simpler-comparison`",
    ] {
        assert!(text.contains(part), "{text}");
    }

    // What needs a look stays.
    let output = project.abel(&["lint", "--fix"]);
    assert_eq!(output.status.code(), Some(1));
    let text = String::from_utf8(output.stdout).unwrap();
    assert_eq!(text.matches("warning").count(), 1, "{text}");
    let path = project.path().join("src/math/parity.abel");
    assert_eq!(
        std::fs::read_to_string(&path).unwrap(),
        "(ns math.parity)\n(defn even? [n]\n  (let [half (quot n 2)]\n    (not= (mod n 2) 1)))\n"
    );
    project
        .write("src/math/parity.abel", "(ns math.parity)\n(defn even? [n] (not= (mod n 2) 1))\n");
    assert_eq!(stdout(project.abel(&["lint"])), "");

    project.write("a.abel", "(defn f [] (do 1))");
    assert_eq!(stdout(project.abel(&["lint", "--fix", "a.abel"])), "fixed a.abel\n");
    project.write("a.abel", "(defn f [] x)");
    assert!(stderr(project.abel(&["lint", "a.abel"])).contains("unknown name `x`"));
}

/// The prompt says what component its definitions would make, and can write it.
#[test]
fn prompts_build_components() {
    let project = Project::empty();
    let text =
        "(defn ^:export triple ^s64 [^s64 x] (* x 3))\n:repl/build \"out.wasm\"\n:repl/build\n";
    let shown = stdout(project.abel_with(&["repl"], text));
    assert!(shown.contains("wrote out.wasm, a component of "), "{shown}");
    assert!(shown.contains("This makes a component of "), "{shown}");
    assert!(shown.contains("No file has user/triple."), "{shown}");
    project.write("user.abel", "(defn ^:export triple ^s64 [^s64 x] (* x 3))");
    stdout(project.abel(&["build", "user.abel", "-o", "file.wasm"]));
    let read = |name| std::fs::read(project.path().join(name)).unwrap();
    assert!(read("out.wasm") == read("file.wasm"));

    // What only works at the prompt makes this fail.
    let text = "(def n 1) (+ n 1)\n(def last *1)\n:repl/build\n";
    let output = project.abel_with(&["repl"], text);
    let shown = String::from_utf8(output.stdout).unwrap();
    assert!(!output.status.success() && shown.contains("only the prompt has `*1`"), "{shown}");
    assert!(shown.contains("This makes no component yet."), "{shown}");
}

/// A project can have a file for the namespace that prompts start in.
#[test]
fn a_file_for_user() {
    let project = Project::empty();
    project.write("abel.edn", "{}");
    project.write("src/user.abel", "(ns user)\n(defn ^:export one ^s64 [] 1)");
    assert_eq!(stdout(project.abel(&["run", "--invoke", "one()"])), "1\n");
    assert_eq!(stdout(project.abel_with(&["repl"], "(one)")), "1\n");
}

#[test]
fn prompts_go_back_and_forth() {
    let project = Project::empty();
    let text = "(def n (atom 1))\n(reset! n 2)\n:repl/undo\n@n\n:repl/switch 1\n@n\n:repl/fork\n(reset! n 9)
:repl/branches\n:repl/switch 1\n@n\n:repl/close 3\n";
    let shown = stdout(project.abel_with(&["repl"], text));
    let expected = "\
; n : (Atom s64)
2
Undone: (reset! n 2)
Files, requests, output and what components did stay as they are.
This is branch 2 now. `:repl/switch 1` goes back.
1
This is branch 1 now.
2
This is branch 3 now.
9
    1  3 forms, last @n
    2  2 forms, last @n
*   3  4 forms, last (reset! n 9)
This is branch 1 now.
2
It is closed.
";
    assert_eq!(shown, expected);
    let output = project.abel_with(&["repl"], ":repl/undo\n:repl/switch\n:repl/close 1\n");
    assert!(!output.status.success());
    let shown = String::from_utf8(output.stdout).unwrap();
    for problem in ["nothing to undo", "needs the number of a branch", "branch 1 is in use"] {
        assert!(shown.contains(problem), "{shown}");
    }
}
