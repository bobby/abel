//! Compares collections with simple models, through random operations on many versions
//! of a value. Memory must hold exactly what it should after every step.

use abel_compiler::NoLoader;
use abel_compiler::emit::Options;
use abel_session::Session;
use abel_syntax::read_all;
use abel_wit::Packages;

struct Random(u64);

impl Random {
    fn new(seed: u64) -> Self {
        let mut random = Random(0x9e37_79b9_7f4a_7c15 ^ (seed + 1));
        (0..10).for_each(|_| _ = random.below(2));
        random
    }

    fn below(&mut self, limit: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 32) % limit.max(1) as u64) as usize
    }
}

fn session() -> Session {
    let options = Options { checked: true, fault: None };
    Session::with_options(Box::new(NoLoader), Packages::default(), options).unwrap()
}

fn eval(session: &mut Session, text: &str) -> String {
    let file = session.compiler.sources.add("test", text);
    let mut last = String::new();
    for form in read_all(file, text).unwrap() {
        last = match session.eval(&form) {
            Ok(evaluated) => evaluated.to_string(),
            Err(error) => panic!("{}\n{text}", error.render(&session.compiler.sources, false)),
        };
    }
    last
}

/// `item` makes an item of a number, and `number` is its inverse.
const VECTORS: &str = "
(defn grow [v from n]
  (loop [v v i 0] (if (= i n) v (recur (conj v (item (+ from i))) (inc i)))))
(defn shrink [v n] (loop [v v i 0] (if (= i n) v (recur (pop v) (inc i)))))
(defn change [v at step n]
  (loop [v v i 0]
    (if (= i n) v (recur (assoc v (+ at (* i step)) (item i)) (inc i)))))
(defn mix ^s64 [^s64 sum ^s64 x] (wrapping-add (wrapping-mul sum 31) x))
(defn check [v]
  (let [items (into-array v)
        size (count v)]
    (loop [i 0 a 7 b 7]
      (if (= i size)
        (tuple size (count items) a (= a b) (= v (vec items)))
        (recur (inc i) (mix a (number (nth v i))) (mix b (number (nth items i))))))))
";

fn vectors(seed: u64, items: &str, steps: usize) {
    let random = &mut Random::new(seed);
    let s = &mut session();
    eval(s, items);
    eval(s, VECTORS);
    let mut versions: Vec<Vec<i64>> = vec![Vec::new()];
    eval(s, "(def v0 (pop [(item 0)]))");
    for step in 1..=steps {
        // Mostly continue with recent versions, so that some become large.
        let recent = versions.len().min(3);
        let from = match random.below(4) {
            0 => random.below(versions.len()),
            _ => versions.len() - 1 - random.below(recent),
        };
        let mut model = versions[from].clone();
        let size = model.len();
        // Sizes near which the shape of the tree changes.
        let n = match random.below(5) {
            0 => random.below(4),
            1 => 32 - size % 32 + random.below(3),
            2 if size < 1060 => 1055 - size.min(1055) + random.below(4),
            _ => random.below(300),
        };
        let code = match random.below(8) {
            0..3 => {
                model.extend((0..n).map(|i| (step + i) as i64));
                format!("(grow v{from} {step} {n})")
            }
            3 => {
                let n = n.min(size);
                model.truncate(size - n);
                format!("(shrink v{from} {n})")
            }
            4 | 5 if size > 0 => {
                let at = random.below(size);
                let step = 1 + random.below(40);
                let n = (n % 50).min((size - at).div_ceil(step));
                (0..n).for_each(|i| model[at + i * step] = i as i64);
                format!("(change v{from} {at} {step} {n})")
            }
            6 => {
                let (start, end) = (random.below(size + 1), random.below(size + 1));
                let (start, end) = (start.min(end), start.max(end));
                model = model[start..end].to_vec();
                format!("(slice v{from} {start} {end})")
            }
            _ => {
                let other = random.below(versions.len());
                match size + versions[other].len() < 5000 {
                    true => model.extend(&versions[other]),
                    false => model = versions[other].clone(),
                }
                match size + versions[other].len() < 5000 {
                    true => format!("(concat v{from} v{other})"),
                    false => format!("(vec (into-array v{other}))"),
                }
            }
        };
        eval(s, &format!("(def v{step} {code})"));
        versions.push(model);
        // Neither the new version nor an old one may be wrong.
        for index in [step, from, random.below(versions.len())] {
            let model = &versions[index];
            let mix = |sum: i64, x: &i64| sum.wrapping_mul(31).wrapping_add(*x);
            let (size, sum) = (model.len(), model.iter().fold(7, mix));
            let expected = format!("(tuple {size} {size} {sum} true true)");
            let found = eval(s, &format!("(check v{index})"));
            assert!(found.starts_with(&expected), "v{index} after {code}: {found} {expected}");
        }
        s.check_memory().unwrap_or_else(|e| panic!("{code}: {e}"));
    }
}

const NUMBERS: &str = "(defn item ^s64 [^s64 n] n) (defn number ^s64 [^s64 n] n)";
const RECORDS: &str = "
(defrecord Item [^s64 n ^string text])
(defn item ^Item [^s64 n] (->Item n (str \"te\" \"xt\")))
(defn number ^s64 [^Item item] (if (= (:text item) \"text\") (:n item) -1))";

#[test]
fn random_vectors_of_numbers() {
    vectors(1, NUMBERS, 150);
}

#[test]
fn random_vectors_of_numbers_2() {
    vectors(2, NUMBERS, 150);
}

#[test]
fn random_vectors_of_records() {
    vectors(3, RECORDS, 150);
}
