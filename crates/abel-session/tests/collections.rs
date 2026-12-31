//! Compares collections with simple models, through random operations on many versions
//! of a value. Memory must hold exactly what it should after every step.

use abel_compiler::NoLoader;
use abel_compiler::emit::Options;
use abel_session::Session;
use abel_syntax::read_all;
use abel_wit::Packages;
use std::collections::BTreeMap;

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
    let options = Options { checked: true, fault: None, names: false, naive: false };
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

const MAPS: &str = "
(defn put-all [m keys mark]
  (loop [m m i 0]
    (if (= i (count keys)) m (recur (assoc m (nth keys i) (value (+ mark i))) (inc i)))))
(defn drop-all [m keys]
  (loop [m m i 0] (if (= i (count keys)) m (recur (dissoc m (nth keys i)) (inc i)))))
(defn put-each [m keys values]
  (loop [m m i 0]
    (if (= i (count keys)) m (recur (assoc m (nth keys i) (value (nth values i))) (inc i)))))
(defn check-map [m keys values others]
  (let [again (put-each {} keys values)]
    (tuple (count m)
           (loop [i 0]
             (cond (= i (count keys)) true
                   (= (get m (nth keys i)) (some (value (nth values i)))) (recur (inc i))
                   :else false))
           (loop [i 0]
             (cond (= i (count others)) true
                   (contains? m (nth others i)) false
                   :else (recur (inc i))))
           (= m again)
           (= (hash m) (hash again))
           (= (count (vec m)) (count m))
           (= (set (vec m)) (set (into-array again))))))
";

/// Numbers with the same hash in a session, whose key for hashes is always the same. They were
/// found by trying six billion.
const SAME_HASH: [i64; 8] =
    [1326160056, 1511776206, 650087638, 789221305, 806578659, 818470427, 820281922, 878584924];
const SAME_HASH_2: [i64; 7] =
    [1201338537, 1209009684, 1295556408, 1407050793, 141472257, 1553613626, 504700715];

/// Few hashes. Those of the last keys only differ from the first in the last bits that a map
/// looks at.
fn colliding_keys() -> Vec<i64> {
    let near = [
        1738075784,
        13336939626,
        14021796451,
        15770172446,
        1251740534,
        355760988,
        661748238,
        1006980525,
        1097539152,
    ];
    SAME_HASH.into_iter().chain(SAME_HASH_2).chain(near).chain(0..30).collect()
}

/// Random operations on maps from the given keys, which are written as Abel code.
fn maps(seed: u64, keys: &[String], values: &str, steps: usize) {
    let random = &mut Random::new(seed);
    let s = &mut session();
    eval(s, values);
    eval(s, MAPS);
    let mut versions: Vec<BTreeMap<usize, usize>> = vec![BTreeMap::new()];
    eval(s, &format!("(def m0 (dissoc {{{} (value 0)}} {}))", keys[0], keys[0]));
    let array = |keys: Vec<&String>| {
        let keys: Vec<_> = keys.into_iter().map(|key| &**key).collect();
        format!("(array {})", keys.join(" "))
    };
    for step in 1..=steps {
        let recent = versions.len().min(3);
        let from = match random.below(4) {
            0 => random.below(versions.len()),
            _ => versions.len() - 1 - random.below(recent),
        };
        let mut model = versions[from].clone();
        let changed: Vec<_> = (0..1 + random.below(20)).map(|_| random.below(keys.len())).collect();
        let list = array(changed.iter().map(|key| &keys[*key]).collect());
        let code = match random.below(2) {
            0 => {
                model.extend(changed.iter().enumerate().map(|(i, key)| (*key, step + i)));
                format!("(put-all m{from} {list} {step})")
            }
            _ => {
                changed.iter().for_each(|key| _ = model.remove(key));
                format!("(drop-all m{from} {list})")
            }
        };
        eval(s, &format!("(def m{step} {code})"));
        versions.push(model);
        for index in [step, from, random.below(versions.len())] {
            let model = &versions[index];
            // Build the same map in another order.
            let mut order: Vec<_> = model.iter().collect();
            (1..order.len()).for_each(|i| order.swap(i, random.below(i + 1)));
            // An empty array has no type.
            if order.is_empty() {
                assert_eq!(eval(s, &format!("(count m{index})")), "0 : s64");
                assert_eq!(eval(s, &format!("(= m{index} m0)")), "true : bool");
                continue;
            }
            let present = array(order.iter().map(|(key, _)| &keys[**key]).collect());
            let values: Vec<_> = order.iter().map(|(_, value)| value.to_string()).collect();
            let absent = (0..keys.len()).filter(|key| !model.contains_key(key));
            let absent = array(absent.map(|key| &keys[key]).collect());
            let found = eval(
                s,
                &format!("(check-map m{index} {present} (array {}) {absent})", values.join(" ")),
            );
            let expected = format!("(tuple {} true true true true true true)", model.len());
            assert!(found.starts_with(&expected), "m{index} after {code}: {found}");
        }
        s.check_memory().unwrap_or_else(|e| panic!("{code}: {e}"));
    }
}

const TEXT_VALUES: &str =
    "(defn value ^string [^s64 n] (if (zero? (rem n 2)) \"even\" (str \"o\" \"dd\")))";
const NUMBER_VALUES: &str = "(defn value ^s64 [^s64 n] n)";

#[test]
fn random_maps_with_colliding_hashes() {
    let keys: Vec<_> = colliding_keys().iter().map(i64::to_string).collect();
    let s = &mut session();
    // Otherwise this tests nothing.
    for (keys, hash) in [(&SAME_HASH[..], 0x04f4_c147), (&SAME_HASH_2, 0x0007_48b6)] {
        for key in keys {
            assert_eq!(eval(s, &format!("(hash {key})")), format!("{hash} : u32"));
        }
    }
    assert_eq!(eval(s, "(hash 1738075784)"), format!("{} : u32", 0x84f4_c147u32));
    maps(1, &keys, NUMBER_VALUES, 45);
}

#[test]
fn random_maps_with_colliding_hashes_2() {
    let keys: Vec<_> = colliding_keys().iter().map(i64::to_string).collect();
    maps(2, &keys, TEXT_VALUES, 45);
}

#[test]
fn random_maps_of_text() {
    let keys: Vec<_> = (0..80).map(|i| format!("(str \"key\" \"{i}\")")).collect();
    maps(3, &keys, TEXT_VALUES, 45);
}

/// With a weaker function, changing certain bits of two neighbors leaves the hash as it is,
/// whatever its key. Multiplying and folding, which Abel once did, is such a function.
#[test]
fn chosen_keys_do_not_collide() {
    let s = &mut session();
    eval(
        s,
        "(defn chosen ^(Vec u64) [^s64 n]
           (loop [i 0 all []]
             (if (= i 10)
               all
               (let [flip (odd? (bit-shift-right n i))]
                 (recur (inc i)
                   (conj all
                     (if flip (u64 0x8000000000000000) (u64 0))
                     (if flip (u64 0x8000000080000000) (u64 0))))))))",
    );
    assert_eq!(
        eval(s, "(count (set (map (fn [n] (hash (chosen n))) (range 1024))))"),
        "1024 : s64"
    );
}
