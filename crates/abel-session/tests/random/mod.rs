//! Generates random programs that use counted values in every way.

/// What the programs refer to.
pub const TYPES: &str = "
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
pub enum Ty {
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

pub struct Generator {
    seed: u64,
    scope: Vec<(String, Ty)>,
    names: usize,
    /// Whether `?` can be used: the innermost function returns `(Option string)`.
    can_return: bool,
    /// Whether to call `fetch`, which may suspend.
    waits: bool,
    /// Whether to start tasks.
    tasks: bool,
    /// Whether to call the functions of `whole_program`.
    calls: bool,
}

/// What the functions of a whole program return.
const RETURNS: [(Ty, &str); 6] = [
    (Ty::Text, "string"),
    (Ty::Item, "Item"),
    (Ty::List, "List"),
    (Ty::Int, "s64"),
    (Ty::Vector, "(Vec Item)"),
    (Ty::List, "List"),
];

impl Generator {
    /// Generates the body of a function with parameters `text`, `item` and `list` that
    /// returns `(Option string)`.
    /// If it starts tasks, any order gives the same result.
    pub fn program(seed: u64, waits: bool, tasks: bool) -> String {
        let mut generator = Generator {
            seed: 0x9e37_79b9_7f4a_7c15 ^ (seed + 1),
            scope: vec![
                ("text".into(), Ty::Text),
                ("item".into(), Ty::Item),
                ("list".into(), Ty::List),
            ],
            names: 0,
            can_return: true,
            waits,
            tasks,
            calls: false,
        };
        // The first numbers of similar seeds are similar.
        (0..10).for_each(|_| _ = generator.below(2));
        let depth = 3 + generator.below(3);
        format!("(some {})", generator.expr(Ty::Text, depth))
    }

    /// Generates functions `help-0`, `help-1` and so on, which call each other and themselves
    /// until their first argument is zero.
    #[allow(dead_code, reason = "not all tests need it")]
    pub fn whole_program(seed: u64) -> String {
        let mut program = String::new();
        for (index, (ty, name)) in RETURNS.iter().enumerate() {
            let mut generator = Generator {
                seed: 0x9e37_79b9_7f4a_7c15 ^ (seed * 8 + index as u64 + 1),
                scope: vec![
                    ("text".into(), Ty::Text),
                    ("item".into(), Ty::Item),
                    ("list".into(), Ty::List),
                ],
                names: 0,
                can_return: false,
                waits: false,
                tasks: false,
                calls: false,
            };
            (0..10).for_each(|_| _ = generator.below(2));
            let last = generator.expr(*ty, 1);
            generator.calls = true;
            let depth = 2 + generator.below(3);
            let body = generator.expr(*ty, depth);
            program += &format!(
                "(defn help-{index} ^{name} [^s64 n ^string text ^Item item ^List list]
                   (if (<= n 0) {last} {body}))\n"
            );
        }
        program
    }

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

    /// An expression that starts tasks.
    fn tasks(&mut self, ty: Ty, d: usize) -> String {
        match self.below(6) {
            0 => format!("(with-scope {})", self.expr(ty, d)),
            1 => {
                let kind = ALL[self.below(ALL.len() - 2)];
                let task = self.task(kind, d);
                // It can go on after this.
                format!("(do {task} {})", self.expr(ty, d))
            }
            2 | 3 => {
                let kinds = [0; 2].map(|_| ALL[self.below(ALL.len() - 2)]);
                let [a, b] = [0; 2].map(|_| self.name());
                // If `?` leaves one of them, it always has the same result.
                let [x, y] = kinds.map(|kind| self.alone(kind, d));
                let rest = self.with(&[(&a, kinds[0]), (&b, kinds[1])], ty, d);
                format!("(par [{a} {x} {b} {y}] {rest})")
            }
            _ => {
                let kind = ALL[self.below(ALL.len() - 2)];
                let [task, joined, value] = [0; 3].map(|_| self.name());
                let (body, other) = (self.task(kind, d), self.expr(Ty::Text, d));
                let rest = self.with(&[(&joined, kind), (&value, Ty::Text)], ty, d);
                format!("(let [{task} {body} {value} {other} {joined} (join {task})] {rest})")
            }
        }
    }

    fn task(&mut self, ty: Ty, d: usize) -> String {
        let can_return = std::mem::replace(&mut self.can_return, false);
        let body = self.alone(ty, d);
        self.can_return = can_return;
        format!("(spawn {body})")
    }

    /// An expression whose result doesn't depend on when others change an atom.
    fn alone(&mut self, ty: Ty, d: usize) -> String {
        let scope = self.scope.clone();
        self.scope.retain(|(_, ty)| !matches!(ty, Ty::Cell | Ty::Function));
        let body = self.expr(ty, d);
        self.scope = scope;
        body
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
        if self.calls && self.below(4) == 0 {
            let all: Vec<_> = (0..RETURNS.len()).filter(|i| RETURNS[*i].0 == ty).collect();
            if !all.is_empty() {
                let index = all[self.below(all.len())];
                let [text, item, list] =
                    [Ty::Text, Ty::Item, Ty::List].map(|ty| self.expr(ty, d.min(1)));
                return format!("(help-{index} (dec n) {text} {item} {list})");
            }
        }
        if self.waits && ty == Ty::Text && self.below(3) == 0 {
            return format!("(fetch {})", self.expr(ty, d));
        }
        if self.waits && ty == Ty::Function && self.below(3) == 0 {
            return "fetch".into();
        }
        if self.tasks && self.waits && self.below(4) == 0 {
            return self.tasks(ty, d);
        }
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
                let waits = std::mem::replace(&mut self.waits, false);
                let body = self.with(&[(&name, Ty::List)], Ty::List, d);
                (self.scope, self.can_return, self.waits) = (scope, can_return, waits);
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
