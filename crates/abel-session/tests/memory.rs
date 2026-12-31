//! Checks that values are freed: exactly once, without using stack, and after traps.
//! Deliberate mistakes show that the checks find what they should.

use abel_compiler::NoLoader;
use abel_compiler::emit::{Fault, Options};
use abel_session::heap::{Circles, Memory};
use abel_session::{Error, Session};
use abel_syntax::read_all;
use abel_wit::Packages;

const TYPES: &str = "
(defrecord Item [^string name ^s64 cents])
(defvariant List (empty) (cons [^s64 first ^List rest]))
(defrecord Tree [^s64 value ^(Array Tree) children])
(defrecord Link [^string name ^(Option Link) next])
(defn build ^List [^s64 n ^List list] (if (zero? n) list (build (dec n) (cons n list))))
(defn sum [^List list ^s64 total]
  (match list (empty) total (cons n rest) (sum rest (+ total n))))
(defn chain ^Tree [^s64 n ^Tree tree]
  (if (zero? n) tree (chain (dec n) (->Tree n (array tree)))))
(defn links ^Link [^s64 n ^Link link]
  (if (zero? n) link (links (dec n) (->Link (str \"a\") (some link)))))
(defn compose ^(Fn [s64] s64) [^s64 n ^(Fn [s64] s64) f]
  (if (zero? n) f (compose (dec n) (fn [x] (if (neg? x) (f x) x)))))
";

fn session(checked: bool, fault: Option<Fault>) -> Session {
    let options = Options { checked, fault, names: false, naive: false };
    Session::with_options(Box::new(NoLoader), Packages::default(), options).unwrap()
}

fn eval(session: &mut Session, text: &str) -> Result<String, String> {
    let file = session.compiler.sources.add("test", text);
    let mut last = String::new();
    for form in read_all(file, text).unwrap() {
        last = match session.eval(&form) {
            Ok(evaluated) => evaluated.typed(),
            Err(Error::Trap(diagnostic)) => return Err(diagnostic.message),
            Err(error) => panic!("{}", error.render(&session.compiler.sources, false)),
        };
    }
    Ok(last)
}

/// Structures a million deep are built, walked, compared and freed in constant stack.
#[test]
fn long_structures_use_no_stack() {
    let s = &mut session(false, None);
    eval(s, TYPES).unwrap();
    for (code, result) in [
        ("(sum (build 1000000 (empty)) 0)", "500000500000 : s64"),
        ("(= (build 1000000 (empty)) (build 1000000 (empty)))", "true : bool"),
        ("(let [list (build 1000000 (empty))] (match list (cons n _) n (empty) 0))", "1 : s64"),
        ("(:value (chain 1000000 (->Tree 0 (array))))", "1 : s64"),
        ("(:name (links 1000000 (->Link \"end\" (none))))", "\"a\" : string"),
        ("((compose 1000000 inc) 5)", "5 : s64"),
        // These also fill nearly all memory that is set aside, so nothing was lost.
        ("(sum (build 1000000 (empty)) 0)", "500000500000 : s64"),
    ] {
        assert_eq!(eval(s, code).unwrap(), result, "{code}");
    }
    s.check_memory().unwrap();
}

#[test]
fn repeated_work_reuses_memory() {
    let s = &mut session(true, None);
    eval(s, TYPES).unwrap();
    let work = "(loop [i 0 item (->Item \"a\" 0)]
      (if (= i 20000)
        (:cents item)
        (let [all (conj (array item (->Item (str \"b\" (:name item)) i)) item)]
          (recur (inc i) (assoc (nth all 0) :cents (count all))))))";
    eval(s, work).unwrap();
    let used = s.memory_used();
    for _ in 0..5 {
        assert_eq!(eval(s, work).unwrap(), "3 : s64");
    }
    assert_eq!(s.memory_used(), used);
    s.check_memory().unwrap();
}

/// Changing a buffer and freezing it needs no more memory than its items.
#[test]
fn buffers_are_changed_in_place() {
    const BYTES: u32 = 8 << 20;
    let s = &mut session(true, None);
    eval(s, "(def ^(Atom (Array s64)) kept (atom (array)))").unwrap();
    let used = s.memory_used();
    let work = "(let [b (buffer 1048576 7)]
      (loop [i 0] (when (< i 1000) (aset b (* i 1000) (+ i (aget b i))) (recur (inc i))))
      (truncate! b 1000000)
      (loop [i 0] (when (< i 48576) (conj! b i) (recur (inc i))))
      (reset! kept (freeze b))
      (count @kept))";
    assert_eq!(eval(s, work).unwrap(), "1048576 : s64");
    let used = s.memory_used() - used;
    // Blocks have certain sizes, and the next one is half as large again. Two would be more.
    assert!((BYTES..BYTES * 2).contains(&used), "{used} bytes");
    // A mistake doesn't lose what is in it.
    eval(s, "(def b (buffer (array (str 1) (str 2))))").unwrap();
    for wrong in
        ["(aset b 2 \"x\")", "(aget b -1)", "(truncate! b 3)", "(do (conj! b (str 3)) (quot 1 0))"]
    {
        assert!(eval(s, wrong).is_err(), "{wrong}");
        s.check_memory().unwrap();
    }
    let all = "(array \"1\" \"2\" \"3\") : (Array string)";
    assert_eq!(eval(s, "(aclone b)").unwrap(), all);
}

/// Code that stops in the middle leaves no garbage and no broken counts.
#[test]
fn traps_and_interrupts_leave_nothing_behind() {
    let s = &mut session(true, None);
    eval(s, TYPES).unwrap();
    eval(s, "(def item (->Item (str \"a\" \"b\") 1)) (def list (build 10 (empty)))").unwrap();
    for (code, error) in [
        ("(let [a (array item item)] (:name (nth a (count a))))", "the index is out of range"),
        ("(tuple (str (:name item) \"c\") (quot 1 0))", "division by zero"),
        ("(def other (->Item (str (:name item) \"x\") (quot 1 0)))", "division by zero"),
        ("(def item (do (cons 1 list) (quot 1 (:cents (->Item \"\" 0)))))", "division by zero"),
    ] {
        assert_eq!(eval(s, code).unwrap_err(), error);
        s.check_memory().unwrap_or_else(|e| panic!("{code}: {e}"));
    }
    // Interrupt at different moments, including while a long list is dropped.
    for delay in [1, 3, 10, 30, 60] {
        let interrupter = s.interrupter();
        let (done, is_done) = std::sync::mpsc::channel::<()>();
        // The first one can come before the code runs, so this goes on until it stops.
        let thread = std::thread::spawn(move || {
            while is_done.recv_timeout(std::time::Duration::from_millis(delay)).is_err() {
                interrupter.interrupt();
            }
        });
        let work = "(loop [i 0] (do (build 20000 list) (if (< i 0) i (recur (wrapping-add i 1)))))";
        assert_eq!(eval(s, work).unwrap_err(), "interrupted");
        done.send(()).unwrap();
        thread.join().unwrap();
        s.check_memory().unwrap();
        assert_eq!(eval(s, "(sum (build 100 list) 0)").unwrap(), "5105 : s64");
        assert_eq!(eval(s, "item").unwrap(), "(->Item \"ab\" 1) : Item");
        s.check_memory().unwrap();
    }
}

/// The allocator can be interrupted as well, while it joins and splits blocks.
#[test]
fn an_interrupted_allocator_can_be_repaired() {
    let s = &mut session(true, None);
    eval(
        s,
        "(defn block [i] (freeze (buffer (rem (* i 7919) 3000) i)))
         (def kept (vec (map block (range 0 40))))",
    )
    .unwrap();
    let mut most = 0;
    for round in 0..60 {
        let interrupter = s.interrupter();
        let (done, is_done) = std::sync::mpsc::channel::<()>();
        let thread = std::thread::spawn(move || {
            let delay = std::time::Duration::from_micros(500 + 97 * round);
            while is_done.recv_timeout(delay).is_err() {
                interrupter.interrupt();
            }
        });
        let work = "(loop [i 0 all kept]
          (if (< i 0)
            (count all)
            (recur (wrapping-add i 1) (assoc all (rem i 40) (block (bit-and i 0xffff))))))";
        assert_eq!(eval(s, work).unwrap_err(), "interrupted");
        done.send(()).unwrap();
        thread.join().unwrap();
        s.check_memory().unwrap();
        assert_eq!(eval(s, "(reduce + 0 (map count kept))").unwrap(), "59820 : s64");
        most = most.max(s.memory_used());
    }
    // Twice 40 blocks of up to 24 KB, and what is in use for a moment.
    assert!(most < 4 << 20, "{most}");
}

#[test]
fn running_out_of_memory_is_reported() {
    let s = &mut session(false, None);
    eval(s, "(defn grow ^string [^string text] (grow (str text text)))").unwrap();
    assert_eq!(eval(s, "(grow \"abcdefgh\")").unwrap_err(), "out of memory");
    assert_eq!(eval(s, "(str \"a\" \"b\")").unwrap(), "\"ab\" : string");
    s.check_memory().unwrap();
}

/// A branch that doesn't need its argument, which the compiler must then drop.
const UNUSED: &str = "(defn pick [^bool b ^Item item] (if b (:cents item) 0))";

#[test]
fn a_leak_is_found_and_named() {
    let s = &mut session(true, Some(Fault::Leak));
    eval(s, TYPES).unwrap();
    eval(s, UNUSED).unwrap();
    s.check_memory().unwrap();
    eval(s, "(pick false (->Item (str \"a\" \"b\") 1))").unwrap();
    assert_eq!(s.check_memory().unwrap_err(), "1 x leaked `string`");
    eval(s, "(let [list (build 3 (empty))] (if (= 1 1) 0 (sum list 0)))").unwrap();
    assert_eq!(s.check_memory().unwrap_err(), "3 x leaked `List`\n1 x leaked `string`");
}

#[test]
fn a_double_free_is_found() {
    let s = &mut session(true, Some(Fault::DropTwice));
    eval(s, TYPES).unwrap();
    eval(s, UNUSED).unwrap();
    let error = eval(s, "(pick false (->Item (str \"a\" \"b\") 1))").unwrap_err();
    assert_eq!(error, "memory was used after it was freed");
}

/// With another reference left, dropping twice frees nothing yet, but the count is
/// wrong, and using that reference later fails.
#[test]
fn a_use_after_free_is_found() {
    let s = &mut session(true, Some(Fault::DropTwice));
    eval(s, TYPES).unwrap();
    eval(s, UNUSED).unwrap();
    eval(s, "(def item (->Item (str \"a\" \"b\") 1))").unwrap();
    assert_eq!(eval(s, "(pick false item)").unwrap(), "0 : s64");
    let problem = s.check_memory().unwrap_err();
    assert_eq!(problem, "1 x freed `string` still in use");
    let error = eval(s, "(str (:name item) \"!\")").unwrap_err();
    assert_eq!(error, "memory was used after it was freed");
}

/// Freed memory is overwritten, so that using it can't seem to work.
#[test]
fn freed_memory_is_marked() {
    let s = &mut session(true, None);
    eval(s, TYPES).unwrap();
    eval(s, "(byte-count (str \"abcdefgh\" \"ijklmnop\"))").unwrap();
    assert!(!s.memory_contains(b"abcdefghijklmnop"));
    let s = &mut session(false, None);
    eval(s, "(byte-count (str \"abcdefgh\" \"ijklmnop\"))").unwrap();
    // Only the first bytes link free blocks.
    assert!(s.memory_contains(b"ijklmnop"));
}

/// Two values that refer to each other, in ways that differ in who keeps whom.
const CIRCLES: &str = "
(defrecord ^:cyclic Strong [^string name ^(Atom (Option Strong)) other])
(defrecord Child [^string name ^(Weak (Vec Child)) siblings])
(defrecord Parent [^string name ^(Atom (Vec Child)) children])
(defn strong ^string []
  (let [a (->Strong (str \"a\" 1) (atom (none))) b (->Strong (str \"b\" 1) (atom (some a)))]
    (reset! (:other a) (some b))
    (:name a)))
(defn parent ^Parent []
  (let [children (atom [])]
    (swap! children (fn [all] (conj all (->Child (str \"c\" 1) (weak children)))))
    (->Parent (str \"p\" 1) children)))
";

#[test]
fn a_circle_leaks_unless_part_of_it_is_weak() {
    for checked in [false, true] {
        let s = &mut session(checked, None);
        eval(s, CIRCLES).unwrap();
        s.check_memory().unwrap();
        let count = "(let [p (parent)] (match (upgrade (:siblings (nth @(:children p) 0)))
            (some all) (str (count @all) (:name p)) (none) \"gone\"))";
        assert_eq!(eval(s, count).unwrap(), "\"1p1\" : string");
        s.check_memory().unwrap();
        eval(s, "(def child (nth @(:children (parent)) 0))").unwrap();
        s.check_memory().unwrap();
        assert_eq!(
            eval(s, "(upgrade (:siblings child))").unwrap(),
            "(none) : (Option (Atom (Vec Child)))"
        );
        assert_eq!(eval(s, "(strong)").unwrap(), "\"a1\" : string");
        let found = s.check_memory().unwrap_err();
        assert_eq!(found, "2 x leaked `(Atom (Option Strong))`\n2 x leaked `string`");
    }
}

/// What a trap leaves behind is freed without running code, and weak references know that.
#[test]
fn weak_references_survive_traps() {
    let s = &mut session(true, None);
    eval(s, "(def ^(Atom (Option (Weak string))) kept (atom (none)))").unwrap();
    let code =
        "(let [a (atom (str \"a\" 1))] (reset! kept (some (weak a))) (assert (= @a \"b\")) @a)";
    eval(s, code).unwrap_err();
    s.check_memory().unwrap();
    let find = "(match @kept (some w) (upgrade w) (none) (none))";
    assert_eq!(eval(s, find).unwrap(), "(none) : (Option (Atom string))");
}

#[test]
fn memory_is_listed_by_type() {
    let s = &mut session(false, None);
    eval(s, TYPES).unwrap();
    eval(s, CIRCLES).unwrap();
    let before = s.memory().unwrap();
    assert!(before.circles.is_empty() && before.lost.count == 0);
    let count = |memory: &Memory, ty: &str| memory.values.get(ty).map_or(0, |usage| usage.count);
    eval(s, "(def kept (build 5 (empty)))").unwrap();
    let now = s.memory().unwrap();
    assert_eq!(count(&now, "List") - count(&before, "List"), 5);
    assert!(now.circles.is_empty());

    // A circle that nothing refers to, and one that is still in use.
    let atoms = "(Atom (Option Strong))";
    eval(s, "(strong)").unwrap();
    let now = s.memory().unwrap();
    let lost = Circles { types: vec![atoms.into()], count: 1, in_use: false };
    assert_eq!(now.circles, std::slice::from_ref(&lost));
    // With the names.
    assert_eq!(now.lost.count, 4);
    eval(s, "(def ^(Atom (Option Strong)) self (atom (none)))").unwrap();
    eval(s, "(do (reset! self (some (->Strong \"s\" self))) unit)").unwrap();
    let used = Circles { in_use: true, ..lost.clone() };
    assert_eq!(s.memory().unwrap().circles, [lost.clone(), used]);
    eval(s, "(do (reset! self (none)) (parent) unit)").unwrap();
    assert_eq!(s.memory().unwrap().circles, [lost]);

    // Closures can be part of one without a type that shows it.
    eval(s, "(def ^(Atom (Fn [] s64)) f (atom (fn [] 1)))").unwrap();
    eval(s, "(do (reset! f (let [g f] (fn [] (let [h @g] (h))))) unit)").unwrap();
    assert_eq!(s.memory().unwrap().circles.len(), 2);
}
