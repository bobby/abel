//! Redefines protocols, implementations, types and functions at random, and checks that a
//! session then behaves like a new one that loads the current definitions.

use abel_compiler::NoLoader;
use abel_session::Session;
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
    ],
    &["(defrecord Box [^a in])", "(defrecord Box [^s64 id ^a in])"],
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
    &[
        "(defrecord Held [^(Dyn Show) any])",
        "(defrecord Held [^(Vec (Dyn Show)) all ^(Dyn Show) any])",
    ],
    &[
        "(defn held [] (->Held (dyn Show (->Item \"i\"))))",
        "(defn held [] (->Held (dyn Show (some-box 1))))",
        "(defn held [] (->Held [(dyn Show 1)] (dyn Show (dyn Show \"s\"))))",
    ],
    &[
        "(defn d [] (show (:any (held))))",
        "(defn d [] (str (mark (dyn Show (->Box (dyn Show 1)))) (show (:any (held)))))",
        "(defn d [] (map (fn [s] (show s)) (:all (held))))",
    ],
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
    result.map(|evaluated| evaluated.to_string())
}

#[test]
fn sessions_agree_with_new_ones() {
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    let (mut compared, mut unfit) = (0, 0);
    for _ in 0..40 {
        let mut current: Vec<&str> = DEFINITIONS.iter().map(|versions| versions[0]).collect();
        let mut old = session();
        old.load_file("first", &current.join("\n")).unwrap();
        let mut history = Vec::new();
        for _ in 0..25 {
            let index = random.below(DEFINITIONS.len());
            // Return to what fits often enough.
            let version = random.below(2 * DEFINITIONS[index].len());
            let text = DEFINITIONS[index].get(version).unwrap_or(&DEFINITIONS[index][0]);
            history.push(*text);
            if eval(&mut old, text).is_some() {
                current[index] = text;
            }
            let mut new = session();
            let is_fit = new.load_file("current", &current.join("\n")).is_ok();
            for call in ["(a)", "(b)", "(c)", "(d)"] {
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
