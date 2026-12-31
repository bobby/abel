//! `abel.fs`, in a session and in a component, with real directories.

use abel_compiler::{Compiler, NoLoader};
use abel_session::wasi::Directory;
use abel_session::{MacroHost, Program, Session};
use abel_syntax::read_all;
use abel_wit::Packages;
use std::path::Path;
use tempfile::TempDir;
use wasmtime::component::Val;

const REQUIRE: &str = "(ns user (:require [abel.fs :as fs] [\"wasi:filesystem/types\" :as wasi]))
(defn problem ^string [^fs/Error error] (str (:path error) \": \" (:reason error)))
(defrecord Row [^s64 n])
(extend fs/Content Row (as-reader [row] (fs/as-reader (str (:n row)))))";

/// Pairs of an expression, which gives a string, and what that is.
const CASES: &[(&str, &str)] = &[
    // Whole files
    ("(pr-str (fs/spit \"d/a\" \"héllo\"))", "(ok unit)"),
    ("(pr-str (fs/slurp \"d/a\"))", "(ok \"héllo\")"),
    ("(pr-str (tuple (fs/append \"d/a\" (bytes \"!\")) (fs/append \"d/new\" \"n\")))", "(tuple (ok unit) (ok unit))"),
    ("(pr-str (fs/slurp-bytes \"d/a\"))", "(ok (array 104 195 169 108 108 111 33))"),
    ("(pr-str (tuple (fs/spit \"d/a\" (array (u8 255) 65)) (fs/slurp \"d/a\")))", "(tuple (ok unit) (ok \"\u{fffd}A\"))"),
    ("(pr-str (tuple (fs/spit \"d/a\" \"\") (fs/slurp \"d/a\")))", "(tuple (ok unit) (ok \"\"))"),
    ("(pr-str (tuple (fs/spit \"d/new\" \"text\") (fs/copy \"d/new\" \"./d/./b\") (fs/slurp \"d/b\")))",
     "(tuple (ok unit) (ok unit) (ok \"text\"))"),
    (
        "(match (fs/spit \"d/new\" (->Row 42)) (ok _) (pr-str (fs/slurp \"d/new\")) (err e) (problem e))",
        "(ok \"42\")",
    ),
    (
        "(match (fs/slurp \"d/no\") (ok text) text (err e) (problem e))",
        "d/no: (no-entry)",
    ),
    // Streams
    ("(match (stream)
        (tuple writer reader)
          (let [done (spawn (fs/spit \"d/s\" reader))]
            (write! writer (bytes \"one \"))
            (write! writer (bytes \"two\"))
            (close! writer)
            (pr-str (tuple (join done) (fs/slurp \"d/s\")))))", "(tuple (ok unit) (ok \"one two\"))"),
    ("(match (fs/reader \"d/s\")
        (ok (tuple reader end))
          (let [first (read! reader 3)] (pr-str (tuple first (read! reader) (read! reader) (await end))))
        (err e) (pr-str e))",
     "(tuple (some (array 111 110 101)) (some (array 32 116 119 111)) (none) (ok unit))"),
    // Nobody reads the rest.
    ("(match (fs/reader \"d/s\") (ok (tuple reader _)) (pr-str (read! reader 1)) (err e) (pr-str e))",
     "(some (array 111))"),
    ("(let [large (loop [i 0 all (array)] (if (= i 300000) all (recur (inc i) (conj all (u8 (mod i 251))))))]
       (str (fs/spit \"d/large\" large) (fs/copy \"d/large\" \"d/copy\")
         (= (fs/slurp-bytes \"d/copy\") (ok large))))", "(ok unit)(ok unit)true"),
    ("(let [a (spawn (fs/slurp \"d/s\")) b (spawn (fs/slurp \"d/b\"))] (pr-str (tuple (join a) (join b))))",
     "(tuple (ok \"one two\") (ok \"text\"))"),
    // Directories
    ("(pr-str (tuple (fs/create-dir \"d/x\") (fs/create-dir \"d/x\") (fs/create-dir \"d/y/z\")))",
     "(tuple (ok unit) (err (->Error \"d/x\" (exist))) (err (->Error \"d/y/z\" (no-entry))))"),
    ("(pr-str (tuple (fs/create-dirs \"d/y/z/é\") (fs/create-dirs \"d/y/z\") (fs/create-dirs \"d/b/c\") (fs/create-dirs \"d/b\")))",
     "(tuple (ok unit) (ok unit) (err (->Error \"d/b/c\" (not-directory))) (err (->Error \"d/b\" (exist))))"),
    ("(pr-str (tuple (fs/spit \"d/y/2\" \"\") (fs/spit \"d/y/10\" \"\") (fs/list-dir \"d/y\")))",
     "(tuple (ok unit) (ok unit) (ok [(->directory-entry (regular-file) \"10\") \
      (->directory-entry (regular-file) \"2\") (->directory-entry (directory) \"z\")]))"),
    ("(pr-str (tuple (fs/list-dir \"d/x\") (fs/list-dir \"d/b\")))",
     "(tuple (ok []) (err (->Error \"d/b\" (not-directory))))"),
    ("(pr-str (tuple (fs/move \"d/y/10\" \"d/x/ten\") (fs/exists? \"d/y/10\") (fs/exists? \"d/x/ten\")))", "(tuple (ok unit) false true)"),
    ("(pr-str (tuple (fs/move \"d/x/ten\" \"other/ten\") (fs/slurp \"other/ten\")))", "(tuple (ok unit) (ok \"\"))"),
    ("(pr-str (tuple (fs/file? \"d/b\") (fs/file? \"d/x\") (fs/directory? \"d/x\") (fs/directory? \"d/b\")
        (fs/directory? \"d\") (fs/directory? \"d/\") (fs/exists? \"d/none\")))",
     "(tuple true false true false true true false)"),
    ("(match (fs/stat \"d/b\") (ok found) (str (:size found) (:type found) (some? (:data-modification-timestamp found)))
        (err e) (pr-str e))", "4(regular-file)true"),
    // A symbolic link is deleted, and what it leads to stays.
    ("(pr-str (tuple (fs/slurp \"d/y/z/link\") (fs/delete-tree \"d/y\") (fs/exists? \"d/y\") (fs/slurp \"d/kept/file\")))",
     "(tuple (ok \"kept\") (ok unit) false (ok \"kept\"))"),
    ("(pr-str (tuple (fs/delete \"d/x\") (fs/delete \"d/s\") (fs/delete \"d/s\") (fs/delete \"d/kept\")))",
     "(tuple (ok unit) (ok unit) (err (->Error \"d/s\" (no-entry))) (err (->Error \"d/kept\" (not-empty))))"),
    // Access
    ("(pr-str (tuple (fs/slurp \"d/../secret\") (fs/slurp \"d/escape\")))",
     "(tuple (err (->Error \"d/../secret\" (not-permitted))) (err (->Error \"d/escape\" (not-permitted))))"),
    ("(str (fs/slurp \"/etc/passwd\"))",
     "(err (->Error \"/etc/passwd\" (error-code.other (some \"it isn't in a directory that the program was given, for example with `--dir`\"))))"),
    ("(str (fs/exists? \"secret\") (fs/exists? \"dd\") (fs/exists? \"/d\"))", "falsefalsefalse"),
    ("(pr-str (fs/slurp \"d\"))", "(err (->Error \"d\" (is-directory)))"),
    // The innermost directory decides.
    ("(pr-str (tuple (fs/slurp \"/fixed/file\") (fs/slurp \"/fixed/open/file\")))", "(tuple (ok \"fixed\") (ok \"open\"))"),
    ("(pr-str (tuple (fs/spit \"/fixed/file\" \"\") (fs/spit \"/fixed/open/file\" \"new\") (fs/delete \"/fixed/file\")))",
     "(tuple (err (->Error \"/fixed/file\" (not-permitted))) (ok unit) \
      (err (->Error \"/fixed/file\" (not-permitted))))"),
    ("(pr-str (tuple (fs/slurp \"/fixed/file\") (fs/slurp \"/fixed/open/file\")))", "(tuple (ok \"fixed\") (ok \"new\"))"),
];

/// Directories with a few files, and access to some of them.
fn directories() -> (TempDir, Vec<Directory>) {
    let all = tempfile::tempdir().unwrap();
    let root = all.path();
    let write = |path: &str, text: &str| {
        let path = root.join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    };
    write("secret", "secret");
    write("data/kept/file", "kept");
    write("fixed/file", "fixed");
    write("open/file", "open");
    std::fs::create_dir(root.join("other")).unwrap();
    link("../secret", &root.join("data/escape"));
    let directory = |path: &str, name: &str, writable| Directory {
        path: root.join(path),
        name: name.into(),
        writable,
    };
    let given = vec![
        directory("data", "./d", true),
        directory("other", "other/", true),
        directory("fixed", "/fixed", false),
        directory("open", "/fixed/open", true),
    ];
    (all, given)
}

fn link(to: &str, path: &Path) {
    #[cfg(unix)]
    std::os::unix::fs::symlink(to, path).unwrap();
}

/// Puts the link there once the directory exists.
fn before(case: &str, root: &TempDir) {
    if case.contains("z/link") {
        link("../../kept/file", &root.path().join("data/y/z/link"));
    }
}

#[test]
fn a_session_uses_files() {
    let (root, given) = directories();
    let options =
        abel_compiler::emit::Options { checked: true, fault: None, names: false, naive: false };
    let mut session = Session::with_options(Box::new(NoLoader), Packages::wasi(), options).unwrap();
    session.host().grants.dirs = given;
    let mut eval = |text: &str| {
        let file = session.compiler.sources.add("test", text);
        let mut last = String::new();
        for form in read_all(file, text).unwrap() {
            last = match session.eval(&form) {
                Ok(found) => found.typed(),
                Err(error) => error.render(&session.compiler.sources, false),
            };
            session.check_memory().unwrap_or_else(|e| panic!("{text}: {e}"));
        }
        last
    };
    eval(REQUIRE);
    for (text, expected) in CASES {
        before(text, &root);
        assert_eq!(
            eval(&format!("(= {text} {expected:?})")),
            "true : bool",
            "{text}: {}",
            eval(text)
        );
    }
}

#[test]
fn a_component_uses_files() {
    let (root, given) = directories();
    let cases = CASES
        .iter()
        .enumerate()
        .map(|(i, (text, _))| format!("(defn ^:export case{i} ^(~> string) [] {text})\n"));
    let text = format!("{REQUIRE}\n{}", cases.collect::<String>());
    let packages = Packages::wasi();
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(packages.clone()));
    compiler.macros = Box::new(MacroHost::new().unwrap());
    let built = compiler.load_file("app.abel", &text).and_then(|_| packages.build(&compiler));
    let built = built.unwrap_or_else(|errors| {
        panic!("{}", errors.iter().map(|e| e.render(&compiler.sources, false)).collect::<String>())
    });
    let mut program = Program::new(&built.bytes).unwrap();
    program.host.grants.dirs = given;
    for (index, (text, expected)) in CASES.iter().enumerate() {
        before(text, &root);
        match program.invoke(&format!("case{index}"), &[], None) {
            Ok(Some(Val::String(found))) => assert_eq!(found, *expected, "{text}"),
            Ok(other) => panic!("{text}: {other:?}"),
            Err(error) => panic!("{text}: {}", error.render(&compiler.sources, false)),
        }
    }
}
