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
        let mut child = Command::new(env!("CARGO_BIN_EXE_abel"))
            .args(args)
            .current_dir(self.path())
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
    assert_eq!(stdout(project.abel_with(&["repl"], "(+ 1 2)")), "3 : s64\n");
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
    assert!(text.starts_with("in user\n3 : u32\nx : s64\nerror: expected an integer"), "{text}");
    assert!(text.ends_with("\n5 : s64\n"), "{text}");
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
    let expected = "in user\n(some (s/->item \"tea\" 450)) : (Option item)\n\"high\" : string\n";
    assert_eq!(stdout(till.abel_with(&["repl"], input)), expected);
}
