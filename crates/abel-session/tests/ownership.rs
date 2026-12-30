//! Runs random programs that use counted values in every way, and checks after each
//! that memory holds exactly what it should.

use abel_compiler::NoLoader;
use abel_compiler::emit::{Fault, Options};
use abel_session::{Error, Session};
use abel_syntax::read_all;
use abel_wit::Packages;

const TYPES: &str = "
(defrecord Item [^string name ^s64 cents ^(Option Item) next])
(defvariant List (empty) (cons [^Item first ^List rest]) (more [^string text ^List left ^List right]))
(defn same-text [^string s] s)
(defn short ^(Option string) [^string s] (if (< (byte-count s) 8) (some s) (none)))
(defn no-text ^(Option string) [] (none))
(defn trim [^string s] (if (> (byte-count s) 40) \"cut\" s))
(def shared (->Item (str \"sh\" \"ared\") 7 (some (->Item (str \"n\" \"\") 1 (none)))))
(def shared-list (cons shared (more \"m\" (empty) (cons shared (empty)))))
(defn new-cell [] (atom shared-list))
";

#[derive(Clone, Copy, PartialEq, Debug)]
enum Ty {
    Int,
    Bool,
    Text,
    Item,
    List,
    Maybe,
    Texts,
    Items,
    Vector,
    Cell,
    Function,
}

const ALL: [Ty; 11] = [
    Ty::Int,
    Ty::Bool,
    Ty::Text,
    Ty::Item,
    Ty::List,
    Ty::Maybe,
    Ty::Texts,
    Ty::Items,
    Ty::Vector,
    Ty::Cell,
    Ty::Function,
];

struct Generator {
    seed: u64,
    scope: Vec<(String, Ty)>,
    names: usize,
    /// Whether `?` can be used: the innermost function returns `(Option string)`.
    can_return: bool,
}

impl Generator {
    fn below(&mut self, limit: usize) -> usize {
        self.seed ^= self.seed << 13;
        self.seed ^= self.seed >> 7;
        self.seed ^= self.seed << 17;
        ((self.seed >> 32) % limit as u64) as usize
    }

    fn name(&mut self) -> String {
        self.names += 1;
        format!("v{}", self.names)
    }

    /// Generates with more names in scope.
    fn with(&mut self, names: &[(&str, Ty)], ty: Ty, depth: usize) -> String {
        let length = self.scope.len();
        self.scope.extend(names.iter().map(|(name, ty)| (name.to_string(), *ty)));
        let text = self.expr(ty, depth);
        self.scope.truncate(length);
        text
    }

    fn expr(&mut self, ty: Ty, depth: usize) -> String {
        let known: Vec<_> =
            self.scope.iter().filter(|(_, t)| *t == ty).map(|(n, _)| n.clone()).collect();
        if !known.is_empty() && (depth == 0 || self.below(3) == 0) {
            return known[self.below(known.len())].clone();
        }
        if depth == 0 {
            return match ty {
                Ty::Int => self.below(5).to_string(),
                Ty::Bool => ["true", "false"][self.below(2)].into(),
                Ty::Text => ["\"\"", "\"a\"", "\"text\""][self.below(3)].into(),
                Ty::Item => "shared".into(),
                Ty::List => ["(empty)", "shared-list"][self.below(2)].into(),
                Ty::Maybe => ["(no-text)", "(some \"s\")"][self.below(2)].into(),
                Ty::Texts => "(array \"x\" \"y\")".into(),
                Ty::Items => "(array shared shared)".into(),
                Ty::Vector => "[shared shared]".into(),
                Ty::Cell => "(new-cell)".into(),
                Ty::Function => "same-text".into(),
            };
        }
        let d = depth - 1;
        // Forms that can have any type.
        match self.below(14) {
            0 | 1 => {
                let kind = ALL[self.below(ALL.len())];
                let (name, value) = (self.name(), self.expr(kind, d));
                let body = self.with(&[(&name, kind)], ty, d);
                return format!("(let [{name} {value}] {body})");
            }
            2 | 3 => {
                let condition = self.expr(Ty::Bool, d);
                return format!("(if {condition} {} {})", self.expr(ty, d), self.expr(ty, d));
            }
            4 => {
                let kind = ALL[self.below(ALL.len())];
                return format!("(do {} {})", self.expr(kind, d), self.expr(ty, d));
            }
            5 => {
                let [a, b, c] = [0; 3].map(|_| self.name());
                let list = self.expr(Ty::List, d);
                let item = self.with(&[(&a, Ty::Item), (&b, Ty::List)], ty, d);
                let more = self.with(&[(&c, Ty::List)], ty, d);
                let nested = self.with(&[(&a, Ty::Text)], ty, d);
                let other = self.expr(ty, d);
                return format!(
                    "(match {list} (cons {{:cents 3 :name {a}}} _) {nested} (cons {a} {b}) {item} \
                     (more _ (empty) {c}) {more} _ {other})"
                );
            }
            6 => {
                let (name, value) = (self.name(), self.expr(Ty::Maybe, d));
                let then = self.with(&[(&name, Ty::Text)], ty, d);
                return format!("(if-let [{name} {value}] {then} {})", self.expr(ty, d));
            }
            7 if ty != Ty::Function => {
                let (i, name) = (self.name(), self.name());
                let start = self.expr(ty, d);
                let next = self.with(&[(&i, Ty::Int), (&name, ty)], ty, d);
                let limit = match ty {
                    // Text that contains itself grows quickly.
                    Ty::Text => return format!("(trim {next_})", next_ = self.expr(ty, d)),
                    _ => 2,
                };
                return format!(
                    "(loop [{i} 0 {name} {start}] (if (>= {i} {limit}) {name} (recur (inc {i}) {next})))"
                );
            }
            8 if self.can_return && ty == Ty::Text => {
                return format!("(? {})", self.expr(Ty::Maybe, d));
            }
            9 => {
                // Calls a local function, which may capture anything.
                let (function, name) = (self.name(), self.name());
                let can_return = std::mem::replace(&mut self.can_return, false);
                let body = self.with(&[(&name, Ty::Item)], ty, d);
                self.can_return = can_return;
                return format!(
                    "(let [{function} (fn [^Item {name}] {body})] ({function} {}))",
                    self.expr(Ty::Item, d)
                );
            }
            _ => {}
        }
        let which = self.below(6);
        match (ty, which) {
            (Ty::Int, 0..3) => format!("(byte-count {})", self.expr(Ty::Text, d)),
            (Ty::Int, 3) => format!("(count {})", self.expr(Ty::Vector, d)),
            (Ty::Int, _) => format!("(:cents {})", self.expr(Ty::Item, d)),
            (Ty::Bool, 0) => {
                let (cell, new) = (self.expr(Ty::Cell, d), self.expr(Ty::List, d));
                format!("(compare-and-set! {cell} {} {new})", self.expr(Ty::List, d))
            }
            (Ty::Bool, _) => {
                let kind = ALL[self.below(ALL.len() - 1)];
                let op = ["=", "not="][self.below(2)];
                format!("({op} {} {})", self.expr(kind, d), self.expr(kind, d))
            }
            (Ty::Text, 0 | 1) => format!("(:name {})", self.expr(Ty::Item, d)),
            (Ty::Text, 2) => {
                format!("({} {})", self.expr(Ty::Function, d), self.expr(Ty::Text, d))
            }
            (Ty::Text, 3) => format!("(nth {} 0)", self.expr(Ty::Texts, d)),
            (Ty::Text, _) => {
                format!("(trim (str {} {}))", self.expr(Ty::Text, d), self.expr(Ty::Text, d))
            }
            (Ty::Item, 0) => format!("(nth {} 1)", self.expr(Ty::Items, d)),
            (Ty::Item, 1) => format!("(nth {} 1)", self.expr(Ty::Vector, d)),
            (Ty::Item, 2 | 3) => {
                let (item, name) = (self.expr(Ty::Item, d), self.expr(Ty::Text, d));
                format!("(assoc {item} :name {name} :cents {})", self.expr(Ty::Int, d))
            }
            (Ty::Item, _) => {
                let (name, next) = (self.expr(Ty::Text, d), self.expr(Ty::Item, d));
                format!("(->Item {name} {} (some {next}))", self.expr(Ty::Int, d))
            }
            (Ty::List, 0) => format!("(deref {})", self.expr(Ty::Cell, d)),
            (Ty::List, 1) => {
                let (cell, name) = (self.expr(Ty::Cell, d), self.name());
                // The atom can't be used in its function, not even through others.
                let scope = self.scope.clone();
                self.scope.retain(|(_, ty)| !matches!(ty, Ty::Cell | Ty::Function));
                let can_return = std::mem::replace(&mut self.can_return, false);
                let body = self.with(&[(&name, Ty::List)], Ty::List, d);
                (self.scope, self.can_return) = (scope, can_return);
                format!("(swap! {cell} (fn [^List {name}] {body}))")
            }
            (Ty::List, 2) => {
                format!("(reset! {} {})", self.expr(Ty::Cell, d), self.expr(Ty::List, d))
            }
            (Ty::List, 3) => {
                format!("(cons {} {})", self.expr(Ty::Item, d), self.expr(Ty::List, d))
            }
            (Ty::List, _) => {
                let (text, first) = (self.expr(Ty::Text, d), self.expr(Ty::List, d));
                format!("(more {text} {first} {})", self.expr(Ty::List, d))
            }
            (Ty::Maybe, 0..2) => format!("(short {})", self.expr(Ty::Text, d)),
            (Ty::Maybe, 2) => {
                format!("(get {} {})", self.expr(Ty::Texts, d), self.expr(Ty::Int, d))
            }
            (Ty::Maybe, _) => format!("(some {})", self.expr(Ty::Text, d)),
            (Ty::Texts, 0 | 1) => {
                format!("(conj {} {})", self.expr(Ty::Texts, d), self.expr(Ty::Text, d))
            }
            (Ty::Texts, 2) => {
                format!("(assoc {} 0 {})", self.expr(Ty::Texts, d), self.expr(Ty::Text, d))
            }
            (Ty::Texts, 3) => {
                format!("(concat {} {})", self.expr(Ty::Texts, d), self.expr(Ty::Texts, d))
            }
            (Ty::Texts, 4) => format!("(slice {} 0 2)", self.expr(Ty::Texts, d)),
            (Ty::Texts, _) => {
                format!("(array {} {})", self.expr(Ty::Text, d), self.expr(Ty::Text, d))
            }
            (Ty::Items, 0 | 1) => {
                format!("(conj {} {})", self.expr(Ty::Items, d), self.expr(Ty::Item, d))
            }
            (Ty::Items, 2) => {
                format!("(assoc {} 1 {})", self.expr(Ty::Items, d), self.expr(Ty::Item, d))
            }
            (Ty::Items, _) => {
                format!("(array {} {})", self.expr(Ty::Item, d), self.expr(Ty::Item, d))
            }
            (Ty::Vector, 0) => {
                format!("(conj {} {})", self.expr(Ty::Vector, d), self.expr(Ty::Item, d))
            }
            (Ty::Vector, 1) => {
                format!("(assoc {} 1 {})", self.expr(Ty::Vector, d), self.expr(Ty::Item, d))
            }
            (Ty::Vector, 2) => {
                format!("(concat {} {})", self.expr(Ty::Vector, d), self.expr(Ty::Vector, d))
            }
            (Ty::Vector, 3) => {
                format!("(pop (conj {} {}))", self.expr(Ty::Vector, d), self.expr(Ty::Item, d))
            }
            (Ty::Vector, 4) => format!("(vec {})", self.expr(Ty::Items, d)),
            (Ty::Vector, _) => {
                format!("[{} {}]", self.expr(Ty::Item, d), self.expr(Ty::Item, d))
            }
            (Ty::Cell, _) => format!("(atom {})", self.expr(Ty::List, d)),
            (Ty::Function, _) => {
                let name = self.name();
                let can_return = std::mem::replace(&mut self.can_return, false);
                let body = self.with(&[(&name, Ty::Text)], Ty::Text, d);
                self.can_return = can_return;
                format!("(fn [^string {name}] {body})")
            }
        }
    }
}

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
    let options = Options { checked: true, fault };
    let mut session =
        Session::with_options(Box::new(NoLoader), Packages::default(), options).unwrap();
    eval(&mut session, TYPES).unwrap();
    for seed in seeds {
        let mut generator = Generator {
            seed: 0x9e37_79b9_7f4a_7c15 ^ (seed + 1),
            scope: vec![
                ("text".into(), Ty::Text),
                ("item".into(), Ty::Item),
                ("list".into(), Ty::List),
            ],
            names: 0,
            can_return: true,
        };
        // The first numbers of similar seeds are similar.
        (0..10).for_each(|_| _ = generator.below(2));
        let depth = 3 + generator.below(3);
        let body = generator.expr(Ty::Text, depth);
        let program = format!(
            "(defn f ^(Option string) [^string text ^Item item ^List list] (some {body}))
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
