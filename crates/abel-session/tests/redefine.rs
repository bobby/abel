//! Redefines protocols, implementations, types and functions at random, and checks that a
//! session then behaves like a new one that loads the current definitions.

use abel_compiler::NoLoader;
use abel_session::{Error, Session};
use abel_syntax::read_all;
use abel_wit::Packages;

/// Versions of each definition. The first of each fit together. All of them terminate:
/// `help` doesn't use the protocol, and `peek` is only for what is in a box.
const DEFINITIONS: &[&[&str]] = &[
    &[
        "(defprotocol Show (show ^string [self]))",
        "(defprotocol Show (show ^s64 [self]))",
        "(defprotocol Show (show ^string [self]) (size ^s64 [self]))",
    ],
    &[
        "(defrecord Item [^string name])",
        "(defrecord Item [^string name ^s64 count])",
        "(defrecord Item [^s64 name])",
        "(defrecord Item [^string name] Label (label [self] (help (:name self))))",
        "(defrecord Item [^string name ^s64 count] Label (label [_] \"item\"))",
    ],
    &[
        "(defrecord Box [^a in])",
        "(defrecord Box [^s64 id ^a in])",
        "(defrecord Box [^a in] Label (label [self] (label (:in self))))",
    ],
    &[
        "(defprotocol Label (label ^string [self]))",
        "(defprotocol Label (label ^s64 [self]))",
        "(defprotocol Label (label ^string [self]) (other ^string [self]))",
    ],
    &[
        "(defvariant Light (red) Label (label [self] (match self (red) \"red\")))",
        "(defvariant Light (red) (green) Label (label [self] (str self)))",
    ],
    &[
        "(extend Show s64 (show [self] \"n\"))",
        "(extend Show s64 (show [self] (str \"n\" (help self))))",
        "(extend Show s64 (show [self] self))",
        "(extend Show s64 (show [self] \"n\") (size [self] 1))",
    ],
    &[
        "(extend Show Item (show [self] (help (:name self))))",
        "(extend Show Item (show [self] (:name self)))",
        "(extend Show Item (show [self] \"item\") (size [self] 2))",
    ],
    &[
        "(extend Show (Box a) (show [self] (show (:in self))))",
        "(extend Show (Box a) (show [self] (peek (:in self))))",
        "(extend Show (Box a) (show [self] \"box\"))",
        "(extend Show (Box a) (show [self] 5))",
        "(extend Show (Box a) (show [self] (if (= self self) \"=\" \"\")) (size [self] 3))",
    ],
    &[
        "(extend Show string (show [self] self))",
        "(extend Show string (show [self] (str self self)))",
        "(extend Show string (show [self] (count self)))",
        "(extend Show string (show [self] self) (size [self] 4))",
    ],
    &["(defn peek [x] (show x))", "(defn peek [x] \"p\")", "(defn peek [x] (help x))"],
    &["(defn mark [x] \"m\")", "(defn mark [x] (show x))", "(defn mark [x] (str \"m\" (help x)))"],
    &["(defn help [x] \"h\")", "(defn help [x] x)", "(defn help [x] (if (= x x) \"=\" \"\"))"],
    &[
        "(defn some-box [x] (->Box x))",
        "(defn some-box [x] (->Box (->Box x)))",
        "(defn some-box [x] (->Box 1 x))",
    ],
    &["(defn a [] (show 1))", "(defn a [] (mark (->Item \"i\")))", "(defn a [] (help true))"],
    &["(defn b [] (show (some-box 1)))", "(defn b [] (show (some-box (->Item \"i\"))))"],
    &["(defn c [] (mark (some-box \"s\")))", "(defn c [] (show (->Item \"i\")))"],
    &["(defrecord Held [^Show any])", "(defrecord Held [^(Vec Show) all ^Show any])"],
    &[
        "(defn held [] (->Held (dyn Show (->Item \"i\"))))",
        "(defn held [] (->Held (dyn Show (some-box 1))))",
        "(defn held [] (->Held [(dyn Show 1)] (dyn Show (dyn Show \"s\"))))",
        "(defn held [] (->Held (->Item \"i\")))",
        "(defn held [] (->Held [1 (->Item \"i\") \"s\"] (some-box 1)))",
    ],
    &[
        "(defn d [] (show (:any (held))))",
        "(defn d [] (str (mark (dyn Show (->Box (dyn Show 1)))) (show (:any (held)))))",
        "(defn d [] (map (fn [s] (show s)) (:all (held))))",
    ],
    &[
        "(defn e [] (label (red)))",
        "(defn e [] (label (->Item \"i\")))",
        "(defn e [] (label (some-box (red))))",
        "(defn e [] (label (dyn Label (->Item \"i\"))))",
        "(defn e [] (labelled (->Item \"i\")))",
        "(defn e [] (labelled (red)))",
    ],
    &["(defn labelled [^Label x] (label x))", "(defn labelled [x] (label x))"],
];

struct Random(u64);

impl Random {
    fn below(&mut self, limit: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) >> 32) % limit as u64) as usize
    }
}

fn session() -> Session {
    Session::new(Box::new(NoLoader), Packages::default()).unwrap()
}

/// The result of a form, or `None` if it fails.
fn eval(session: &mut Session, text: &str) -> Option<String> {
    let file = session.compiler.sources.add("test", text);
    let form = read_all(file, text).unwrap().remove(0);
    let result = session.eval(&form).ok();
    session.check_memory().unwrap();
    result.map(|evaluated| evaluated.typed())
}

#[test]
fn sessions_agree_with_new_ones() {
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    let (mut compared, mut unfit) = (0, 0);
    for _ in 0..40 {
        let mut current: Vec<&str> = DEFINITIONS.iter().map(|versions| versions[0]).collect();
        let mut old = session();
        old.load_file("first", &current.join("\n")).unwrap();
        eval(&mut old, "(defmacro then-fail [form] (ok `(do ~form (quot 1 0))))").unwrap();
        let mut history = Vec::new();
        for _ in 0..25 {
            let index = random.below(DEFINITIONS.len());
            // Return to what fits often enough.
            let version = random.below(2 * DEFINITIONS[index].len());
            let text = DEFINITIONS[index].get(version).unwrap_or(&DEFINITIONS[index][0]);
            // First it fails, which must change nothing.
            if random.below(3) == 0 {
                assert_eq!(eval(&mut old, &format!("(then-fail {text})")), None);
                history.push("a failure");
            }
            history.push(*text);
            if eval(&mut old, text).is_some() {
                current[index] = text;
            }
            let mut new = session();
            let is_fit = new.load_file("current", &current.join("\n")).is_ok();
            for call in ["(a)", "(b)", "(c)", "(d)", "(e)"] {
                let result = eval(&mut old, call);
                if is_fit {
                    let expected = eval(&mut new, call);
                    assert_eq!(result, expected, "{call} after\n{}", history.join("\n"));
                    compared += 1;
                }
            }
            unfit += !is_fit as usize;
        }
    }
    println!("{compared} results compared, {unfit} times the definitions didn't fit");
    assert!(compared > 300 && unfit > 100);
}

/// Values that are replaced, or whose types change, are there again if the form fails: in an
/// initializer, or only after all of them.
#[test]
fn values_survive_failures() {
    let ends = ["(def failing (quot 1 0))", "(quot 1 0)"];
    let changes = [
        "(def x (str \"new\" 1))",
        "(def x [1 2 3])",
        "(def ^(Atom string) x (atom (str \"in \" 1)))",
        "(defn get-x [] (str \"other \" x))",
        "(defrecord Box [^string text ^s64 count])",
    ];
    for end in ends {
        for change in changes {
            let s = &mut session();
            for text in [
                "(defmacro then [a b] (ok `(do ~a ~b)))",
                "(defrecord Box [^string text])",
                "(def x (str \"old\" 1))",
                "(def box (->Box (str \"in a box\" 1)))",
                "(defn get-x [] (str x x))",
            ] {
                eval(s, text).unwrap_or_else(|| panic!("{text}"));
            }
            for _ in 0..2 {
                let text = format!("(then {change} {end})");
                let file = s.compiler.sources.add("test", &*text);
                let form = read_all(file, &text).unwrap().remove(0);
                let result = s.eval(&form);
                assert!(matches!(result, Err(Error::Trap(_))), "{text}: {result:?}");
                s.check_memory().unwrap_or_else(|e| panic!("{text}: {e}"));
                let expected = [
                    ("(str x)", "\"old1\" : string"),
                    ("(get-x)", "\"old1old1\" : string"),
                    ("(:text box)", "\"in a box1\" : string"),
                    ("(->Box x)", "(->Box \"old1\") : Box"),
                ];
                for (form, result) in expected {
                    assert_eq!(eval(s, form).as_deref(), Some(result), "{form} after {text}");
                }
            }
            eval(s, change).unwrap_or_else(|| panic!("{change}"));
        }
    }
}

/// A macro can define the same value more than once. Only the last one counts.
#[test]
fn a_form_can_define_a_value_twice() {
    for before in ["(def y 1)", "(def x (str \"old\" 1))", "(def x [1 2])"] {
        for (first, second) in
            [("(str \"a\" 1)", "(str \"b\" 1)"), ("[1]", "(str \"b\" 1)"), ("(str \"a\" 1)", "[1]")]
        {
            let s = &mut session();
            eval(s, "(defmacro both [a b] (ok `(do (def ~'x ~a) (def ~'x ~b))))").unwrap();
            eval(s, before).unwrap();
            let text = format!("(both {first} {second})");
            eval(s, &text).unwrap_or_else(|| panic!("{text} after {before}"));
            let expected = if second == "[1]" { "[1] : (Vec s64)" } else { "\"b1\" : string" };
            assert_eq!(eval(s, "x").as_deref(), Some(expected), "{text} after {before}");
            eval(s, "(def x 3)").unwrap();
        }
    }
}

/// Loading an edited file again has the same effect as loading it in a new session.
#[test]
fn files_can_be_loaded_again() {
    let mut random = Random(0x1234_5678_9abc_def1);
    let mut compared = 0;
    for _ in 0..40 {
        let mut current: Vec<&str> = DEFINITIONS.iter().map(|versions| versions[0]).collect();
        let mut old = session();
        old.load_file("first", &current.join("\n")).unwrap();
        let mut history = Vec::new();
        for _ in 0..12 {
            for _ in 0..1 + random.below(3) {
                let index = random.below(DEFINITIONS.len());
                let version = random.below(2 * DEFINITIONS[index].len());
                current[index] = DEFINITIONS[index].get(version).unwrap_or(&DEFINITIONS[index][0]);
            }
            // The order in a file doesn't matter.
            let start = random.below(current.len());
            let file = [&current[start..], &current[..start]].concat().join("\n");
            history.push(file.clone());
            let result = old.reload_file("again", &file);
            old.check_memory().unwrap();
            let mut new = session();
            if new.load_file("current", &file).is_err() {
                continue;
            }
            let broken = result.unwrap_or_else(|error| {
                let error = error.render(&old.compiler.sources, false);
                panic!("{error}after\n{}", history.join("\n\n"))
            });
            assert!(broken.is_empty(), "{broken:?} after\n{}", history.join("\n\n"));
            for call in ["(a)", "(b)", "(c)", "(d)", "(e)"] {
                let expected = eval(&mut new, call);
                assert_eq!(
                    eval(&mut old, call),
                    expected,
                    "{call} after\n{}",
                    history.join("\n\n")
                );
                compared += 1;
            }
        }
    }
    println!("{compared} results compared");
    assert!(compared > 300);
}

#[test]
fn what_didnt_change_keeps_its_state() {
    let s = &mut session();
    let first = "(ns shop)
(defrecord Item [^string name])
(def kept (atom [(->Item \"a\")]))
(def other (atom 1))
(defmacro twice [form] (ok `(do ~form ~form)))
(defn add [name] (swap! kept conj (->Item name)))";
    s.load_file("shop", first).unwrap();
    eval(s, "(add \"b\")").unwrap();
    eval(s, "(reset! other 5)").unwrap();
    let second = "(ns shop)

(def other (atom 2))
(defrecord Item [^string name])
(def kept (atom [(->Item \"a\")]))
(defn size [] (count @kept))
(defmacro twice [form] (ok `(do ~form ~form)))
(defn add [name] (swap! kept (fn [all] (conj all (->Item name) (->Item name)))))";
    assert!(s.reload_file("shop", second).unwrap().is_empty());
    eval(s, "(add \"c\")").unwrap();
    assert_eq!(eval(s, "(size)").unwrap(), "4 : s64");
    assert_eq!(eval(s, "@other").unwrap(), "2 : s64");
    let sources = &s.compiler.sources;
    let place = |name: &str| {
        let found = s.compiler.state().describe("shop", &abel_syntax::Symbol::plain(name));
        sources.location(found.unwrap().span.unwrap())
    };
    assert_eq!(place("kept"), "shop:5:6");
    assert_eq!(place("add"), "shop:8:7");

    // A file that breaks its own functions changes nothing, unless they didn't change.
    let error = s.reload_file("shop", &second.replace("(count @kept)", "(count kept)"));
    assert!(error.is_err());
    assert_eq!(eval(s, "(size)").unwrap(), "4 : s64");
    let twice = format!("{second}\n(def kept 1)");
    assert!(s.reload_file("shop", &twice).is_err());

    // Nor does one that fails while it is evaluated.
    let failing = second.replace("(atom 2)", "(atom 3)") + "\n(def late (nth [1] 7))";
    assert!(s.reload_file("shop", &failing).is_err());
    assert_eq!(eval(s, "@other").unwrap(), "2 : s64");
    assert_eq!(eval(s, "(size)").unwrap(), "4 : s64");
    assert!(eval(s, "late").is_none());
}

/// A type loses the implementations in its definition that a new one leaves out, but not those
/// that were added with `extend`.
#[test]
fn implementations_go_with_the_definition() {
    let s = &mut session();
    for form in [
        "(defprotocol Show (show ^string [self]))",
        "(defprotocol Size (size ^s64 [self]))",
        "(defrecord Item [^string name] Show (show [self] (:name self)) Size (size [_] 1))",
        "(def tea (->Item \"tea\"))",
        "(def shown (dyn Show tea))",
    ] {
        eval(s, form).unwrap();
    }
    assert_eq!(
        eval(s, "(tuple (show tea) (size tea))").unwrap(),
        "(tuple \"tea\" 1) : (Tuple string s64)"
    );
    // The same fields, so `tea` is still an `Item`.
    eval(s, "(defrecord Item [^string name] Show (show [self] \"new\"))").unwrap();
    assert_eq!(
        eval(s, "(tuple (show tea) (show shown))").unwrap(),
        "(tuple \"new\" \"new\") : (Tuple string string)"
    );
    assert_eq!(eval(s, "(size tea)"), None);
    eval(s, "(extend Show Item (show [self] \"outside\"))").unwrap();
    eval(s, "(defrecord Item [^string name])").unwrap();
    assert_eq!(eval(s, "(show tea)").unwrap(), "\"outside\" : string");
    // A mistake in one method changes nothing.
    let wrong = "(defrecord Item [^s64 name] Size (size [_] 2) Show (show [self] 1))";
    assert_eq!(eval(s, wrong), None);
    assert_eq!(
        eval(s, "(tuple (:name tea) (show tea))").unwrap(),
        "(tuple \"tea\" \"outside\") : (Tuple string string)"
    );
    assert_eq!(eval(s, "(size tea)"), None);
}

/// A type that stays the same keeps its values, also if a protocol in the file changes.
#[test]
fn a_type_stays_the_same_next_to_a_new_protocol() {
    let s = &mut session();
    let file = |label: &str, result: &str| {
        format!(
            "(ns shop)
             (defrecord Item [^string name] Label (label [self] {label}))
             (def tea (->Item \"tea\"))
             (defprotocol Label (label ^{result} [self]))"
        )
    };
    s.load_file("shop", &file("(:name self)", "string")).unwrap();
    s.reload_file("shop", &file("5", "s64")).unwrap();
    assert_eq!(
        eval(s, "(tuple (label tea) (label (dyn Label tea)))").unwrap(),
        "(tuple 5 5) : (Tuple s64 s64)"
    );
}

/// Dynamic values with several methods use what is defined later, and keep their type if the
/// protocol changes.
#[test]
fn dynamic_values_find_each_method_again() {
    let s = &mut session();
    for form in [
        "(defprotocol Shape (width ^s64 [self]) (height ^s64 [self]) (name ^string [self]))",
        "(defrecord Box [^string label ^s64 size])",
        "(extend Shape Box (width [b] (:size b)) (height [b] 2) (name [b] (:label b)))",
        "(extend Shape s64 (width [n] n) (height [n] n) (name [n] \"number\"))",
        "(def all [(dyn Shape (->Box (str \"b\" \"ox\") 1)) (dyn Shape 7)])",
        "(defn show-all [] (map (fn [^Shape s] (str (width s) (height s) (name s))) all))",
    ] {
        eval(s, form).unwrap();
    }
    let show = |s: &mut Session| eval(s, "(show-all)");
    assert_eq!(show(s).unwrap(), "[\"12box\" \"77number\"] : (Vec string)");
    eval(s, "(extend Shape Box (width [b] 3) (height [b] (:size b)) (name [b] \"new\"))").unwrap();
    assert_eq!(show(s).unwrap(), "[\"31new\" \"77number\"] : (Vec string)");
    // New values next to old ones.
    eval(s, "(def more (conj all (dyn Shape (->Box \"c\" 5))))").unwrap();
    assert_eq!(
        eval(s, "(map (fn [^Shape s] (str (width s) (height s) (name s))) more)").unwrap(),
        "[\"31new\" \"77number\" \"35new\"] : (Vec string)"
    );
    // The same protocol again, and then one with another method in front.
    eval(s, "(defprotocol Shape (width ^s64 [self]) (height ^s64 [self]) (name ^string [self]))");
    eval(s, "(defprotocol Shape (area ^s64 [self]) (width ^s64 [self]) (name ^string [self]))")
        .unwrap();
    eval(s, "(extend Shape Box (area [b] 9) (width [b] 4) (name [b] (:label b)))").unwrap();
    eval(s, "(defn show-one [^Shape s] (str (area s) (width s) (name s)))").unwrap();
    assert_eq!(eval(s, "(show-one (->Box \"d\" 1))").unwrap(), "\"94d\" : string");
    // The old values are still there, but not as the new type.
    assert_eq!(eval(s, "(show-one (nth all 0))"), None);
    assert_eq!(eval(s, "(count more)").unwrap(), "3 : s64");
}
