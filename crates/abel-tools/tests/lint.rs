//! The rules of the linter.

use abel_session::Unsaved;
use abel_tools::Analysis;
use abel_tools::lint::{RULES, fixed, lint};
use std::collections::BTreeSet;
use std::path::Path;

/// A rule, code with what the automatic fixes make of it, and code without a finding.
type Case = (&'static str, &'static [(&'static str, &'static str)], &'static [&'static str]);

/// For each rule, code that it finds something in, with the code after all automatic fixes, and
/// code that it must leave alone.
const CASES: &[Case] = &[
    (
        "unused-local",
        &[
            ("(defn f [^s64 a ^s64 b] a)", ""),
            ("(defn f [] (let [x 1] 2))", ""),
            ("(defn f [] (let [g (fn [^s64 x] x)] 2))", ""),
            ("(defn f [^(Option s64) a] (match a (some b) 1 (none) 2))", ""),
            ("(defn f [] (map (fn [x] 1) [1 2]))", ""),
            ("(defn f [] (fn g [^s64 x] x))", ""),
            ("(defn f ^s64 [(tuple ^s64 a ^s64 b)] a)", ""),
            ("(defn f [] (let [(tuple a b) (tuple 1 2)] b))", ""),
            ("(defn f ^s64 [^s64 a ^(Option s64) b] (match b (some a) a (none) 1))", ""),
        ],
        &[
            "(defn f [^s64 a ^s64 _b _] a)",
            "(defn f [a] (+ a 1))",
            "(defn f [] (let [x 1 y (+ x 1)] y))",
            "(defn f [] (let [x 1] (fn [] x)))",
            "(defn f [] (let [x 1] (-> 2 (+ x))))",
            "(defn f [] (loop [i 0] (if (= i 3) 1 (recur (+ i 1)))))",
            "(defn f [] (fn g [x] (if (= x 0) 0 (g (- x 1)))))",
            "(defn f [] (for [x [1 2]] (+ x 1)))",
            "(defn f [] (reduce #(+ %2 1) 0 [1 2]))",
            // Something else decides what these take.
            "(defprotocol P (p ^s64 [self ^s64 n]))\n(defrecord R [] P (p [self n] 1))",
            "(defprotocol P (p ^s64 [self ^s64 n]))\n(defrecord R [])\n(extend P R (p [self n] 1))",
            "(defn ^:export f [^s64 a] 1)",
        ],
    ),
    (
        "unused-private",
        &[
            ("(defn ^:private f [] 1)", ""),
            ("(defn ^:private f [^s64 n] (f n))", ""),
            ("(defrecord ^:private R [^s64 a])", ""),
            ("(def ^:private x 1)", ""),
        ],
        &[
            "(defn f [] 1)",
            "(defn ^:private f [] 1)\n(defn g [] (f))",
            "(defn ^:private f [] 1)\n(defn g [] f)",
            "(defrecord ^:private R [^s64 a])\n(defn g [] (:a (->R 1)))",
            "(defvariant ^:private V (a) (b))\n(defn g [] (match (a) (a) 1 (b) 2))",
            "(defn ^:private f [] 1)\n(defmacro m [] (ok `(f)))",
            "(defn ^:private ^:main f [] unit)",
        ],
    ),
    (
        "unused-require",
        &[
            ("(ns a (:require [abel.string :as s]))\n(defn f [] 1)", "(ns a)\n(defn f [] 1)"),
            (
                "(ns a\n  (:require [abel.string :as s]\n            [abel.time :as m]))\n(defn f [] (m/ms 3))",
                "(ns a\n  (:require [abel.time :as m]))\n(defn f [] (m/ms 3))",
            ),
            (
                "(ns a\n  (:require [abel.time :as m]\n            [abel.string :as s]))\n(defn f [] (m/ms 3))",
                "(ns a\n  (:require [abel.time :as m]))\n(defn f [] (m/ms 3))",
            ),
            (
                "(ns a (:require [abel.string :refer [trim]]))\n(defn f [] 1)",
                "(ns a)\n(defn f [] 1)",
            ),
            (
                "(ns a (:require [\"wasi:clocks/monotonic-clock@0.3.0\" :as clock]))\n(defn f [] 1)",
                "(ns a)\n(defn f [] 1)",
            ),
        ],
        &[
            "(ns a (:require [abel.string :as s]))\n(defn f [] (s/trim \"a\"))",
            "(ns a (:require [abel.string :as s]))\n(defn f [] s/trim)",
            "(ns a (:require [abel.string]))\n(defn f [] (abel.string/trim \"a\"))",
            "(ns a (:require [abel.string :as s]))\n(defn f [] (-> \"a\" s/trim))",
            "(ns a (:require [abel.string :as s :refer [trim]]))\n(defn f [] (trim \"a\"))",
            "(ns a (:require [abel.http :as http]))\n(defn f [^http/Request r] r)",
            "(ns a (:require [abel.string :as s]))\n(defmacro m [x] (ok `(s/trim ~x)))",
        ],
    ),
    (
        "unused-refer",
        &[
            (
                "(ns a (:require [abel.string :refer [trim split]]))\n(defn f [] (trim \"a\"))",
                "(ns a (:require [abel.string :refer [trim]]))\n(defn f [] (trim \"a\"))",
            ),
            (
                "(ns a (:require [abel.string :as s :refer [split]]))\n(defn f [] (s/trim \"a\"))",
                "(ns a (:require [abel.string :as s]))\n(defn f [] (s/trim \"a\"))",
            ),
        ],
        &["(ns a (:require [abel.string :refer [trim]]))\n(defn f [] (trim \"a\"))"],
    ),
    (
        "unused-value",
        &[
            ("(defn f [] \"What it does\" 1)", ""),
            ("(defn f [^s64 a] a 1)", ""),
            ("(defn f [^s64 a] (= a 1) 1)", ""),
            (
                "(ns a (:require [abel.test :refer [deftest is]]))\n(deftest f (= 1 2) (is (= 1 1)))",
                "",
            ),
        ],
        &[
            "(defn f \"What it does\" [] 1)",
            "(defn f [] (println \"a\") 1)",
            "(defn f [^bool a] (when a (println \"a\")))",
        ],
    ),
    (
        "constant-condition",
        &[
            ("(defn f [] (if true 1 2))", ""),
            ("(defn f [] (when false (println \"a\")))", ""),
            ("(defn f [^bool a] (cond a 1 true 2 :else 3))", ""),
        ],
        &["(defn f [^bool a] (cond a 1 :else 3))", "(defn f [] (while true (println \"a\")))"],
    ),
    (
        "same-branches",
        &[("(defn f [^bool a] (if a (+ 1 2) (+ 1 2)))", "")],
        &["(defn f [^bool a] (if a (+ 1 2) (+ 2 1)))"],
    ),
    (
        "repeated-condition",
        &[("(defn f [^s64 a] (cond (= a 1) 1 (= a 2) 2 (= a 1) 3 :else 4))", "")],
        &[
            "(defn f [^s64 a] (cond (= a 1) 1 (= a 2) 2 :else 4))",
            // This can be different each time.
            "(defn g [] true)\n(defn f [] (cond (g) 1 (g) 2 :else 4))",
        ],
    ),
    (
        "simpler-if",
        &[
            (
                "(defn f [^bool a] (if a (println \"a\") unit))",
                "(defn f [^bool a] (when a (println \"a\")))",
            ),
            (
                "(defn f [^bool a] (if a unit (println \"a\")))",
                "(defn f [^bool a] (when-not a (println \"a\")))",
            ),
            ("(defn f [^s64 a] (if (= a 1) true false))", "(defn f [^s64 a] (= a 1))"),
            ("(defn f [^bool a] (if a false true))", "(defn f [^bool a] (not a))"),
        ],
        &["(defn f [^bool a] (if a 1 2))", "(defn f [^bool a ^bool b] (if a true b))"],
    ),
    (
        "simpler-comparison",
        &[
            ("(defn f [^s64 a] (not (= a 1)))", "(defn f [^s64 a] (not= a 1))"),
            ("(defn f [^s64 a] (not (not= a 1)))", "(defn f [^s64 a] (= a 1))"),
            ("(defn f [^bool a] (not (not a)))", "(defn f [^bool a] a)"),
        ],
        // Neither is true for what isn't a number.
        &["(defn f [^f64 a] (not (< a 1.0)))", "(defn f [^bool a] (-> a (not)))"],
    ),
    (
        "needless-do",
        &[
            ("(defn f [] (do 1))", "(defn f [] 1)"),
            (
                "(defn f [^bool a]\n  (when a\n    (do\n      (println \"a\")\n      (println \"b\"))))",
                "(defn f [^bool a]\n  (when a\n    (println \"a\")\n    (println \"b\")))",
            ),
            (
                "(defn f []\n  (do\n    ; why\n    (println \"a\")\n    1))",
                "(defn f []\n  ; why\n  (println \"a\")\n  1)",
            ),
        ],
        &["(defn f [^bool a] (if a (do (println \"a\") 1) 2))"],
    ),
    (
        "needless-let",
        &[(
            "(defn f [^bool a] (if a (let [] (println \"a\") 1) 2))",
            "(defn f [^bool a] (if a (do (println \"a\") 1) 2))",
        )],
        &["(defn f [] (let [a 1] a))"],
    ),
    (
        "needless-allow",
        &[
            ("; lint: allow unused-local\n(defn f [] 1)", ""),
            ("; lint: allow unused\n(defn f [] 1)", ""),
        ],
        &[
            "; lint: allow unused-local\n(defn f [] (let [x 1] 2))",
            "(defn f []\n  ; lint: allow unused-local\n  (let [x 1] 2))",
            "(defn f []\n  (let [x 1] ; lint: allow unused-local\n    2))",
            ";; lint: allow unused-local, unused-private\n(defn ^:private f [x] (+ 1 2))",
        ],
    ),
];

fn check(text: &str) -> Analysis {
    let found = Analysis::file(Path::new("a.abel"), text, &Unsaved::default()).unwrap();
    let shown: String = found.diagnostics.iter().map(|d| d.render(&found.sources, false)).collect();
    assert!(shown.is_empty(), "{text}\n{shown}");
    found
}

#[test]
fn rules() {
    let known: Vec<_> = RULES.iter().map(|(name, _)| *name).collect();
    assert_eq!(CASES.iter().map(|case| case.0).collect::<Vec<_>>(), known);
    let mut wrong = Vec::new();
    for (rule, found, clean) in CASES {
        for (text, expected) in *found {
            let all = lint(&check(text));
            let rules: BTreeSet<_> = all.iter().map(|finding| finding.rule).collect();
            if rules != BTreeSet::from([*rule]) {
                wrong.push(format!("{rule}: {text}\n  {all:?}"));
            }
            let new = fixed(text, &all);
            let expected = Some(*expected).filter(|text| !text.is_empty());
            if new.as_deref().map(str::trim_end) != expected {
                wrong.push(format!("{rule}: {text}\n  {new:?}"));
            }
            if let Some(new) = new {
                let rest = lint(&check(&new));
                if !rest.is_empty() {
                    wrong.push(format!("{rule}: {new}\n  {rest:?}"));
                }
            }
        }
        for text in *clean {
            let all = lint(&check(text));
            if !all.is_empty() {
                wrong.push(format!("{rule}: {text}\n  {all:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

fn findings(found: &Analysis) -> String {
    let all = found.diagnostics.iter().cloned();
    let all = all.chain(lint(found).into_iter().map(|finding| finding.diagnostic()));
    all.map(|diagnostic| diagnostic.render(&found.sources, false)).collect()
}

#[test]
fn nothing_is_wrong_with_the_examples() {
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let all = examples.read_dir().unwrap().map(|entry| entry.unwrap().path());
    for path in all.chain([examples.join("embedding/handler")]) {
        let found = if path.join("abel.edn").is_file() {
            Analysis::project(&path, &Unsaved::default()).unwrap()
        } else if path.extension().is_some_and(|extension| extension == "abel") {
            Analysis::file(&path, &std::fs::read_to_string(&path).unwrap(), &Unsaved::default())
                .unwrap()
        } else {
            continue;
        };
        assert!(!found.own.is_empty());
        assert!(found.own.iter().all(|path| found.files.contains_key(path)), "{path:?}");
        let text = findings(&found);
        assert!(text.is_empty(), "{text}");
    }
}

#[test]
fn nothing_is_wrong_with_the_library() {
    let found = Analysis::library().unwrap();
    let all = lint(&found);
    // The compiler uses many of these.
    let all = all.iter().filter(|finding| finding.rule != "unused-private");
    let text: String =
        all.map(|finding| finding.diagnostic().render(&found.sources, false)).collect();
    assert!(text.is_empty(), "{text}");
}

#[test]
fn rules_are_documented() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/lint.md");
    let text = std::fs::read_to_string(path).unwrap();
    let titles: Vec<_> = text.lines().filter_map(|line| line.strip_prefix("### ")).collect();
    assert_eq!(titles, RULES.iter().map(|(name, _)| format!("`{name}`")).collect::<Vec<_>>());
}
