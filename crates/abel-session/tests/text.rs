//! Compares `pr-str` and `read-string` with the session's printer, the compiler's reader and
//! Rust's floating-point numbers.

use abel_compiler::NoLoader;
use abel_compiler::emit::Options;
use abel_session::Session;
use abel_syntax::{Form, Kind, Sources, read_all};
use abel_wit::Packages;
use std::path::Path;

struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        // SplitMix64.
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ (x >> 31)
    }

    fn below(&mut self, limit: usize) -> usize {
        (self.next() % limit as u64) as usize
    }

    fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.below(items.len())]
    }
}

fn session() -> Session {
    let options = Options { checked: true, fault: None, names: false, naive: false };
    Session::with_options(Box::new(NoLoader), Packages::default(), options).unwrap()
}

/// Evaluates forms and returns the last value without its type.
fn eval(session: &mut Session, text: &str) -> String {
    let file = session.compiler.sources.add("test", text);
    let mut last = String::new();
    for form in read_all(file, text).unwrap_or_else(|e| panic!("{}", e.diagnostic.message)) {
        last = match session.eval(&form) {
            Ok(evaluated) => evaluated.typed(),
            Err(error) => panic!("{}\n{text}", error.render(&session.compiler.sources, false)),
        };
    }
    last.rsplit_once(" : ").map_or(last.clone(), |(value, _)| value.to_owned())
}

/// A text as a string literal.
fn quoted(text: &str) -> String {
    let file = Sources::default().add("", "");
    let span = abel_syntax::Span { file, start: 0, end: 0 };
    Form::new(Kind::String(text.into()), span).to_string()
}

/// The numbers that are hard to write or read, and random ones of all sizes.
fn floats(random: &mut Random, count: usize) -> Vec<f64> {
    let mut all = vec![
        0.0,
        -0.0,
        5e-324,
        f64::MIN_POSITIVE,
        f64::from_bits(f64::MIN_POSITIVE.to_bits() - 1),
        f64::MAX,
        f64::EPSILON,
        1e15,
        1e16,
        1e22,
        1e23,
        9.5e-5,
        1e-4,
        123456789012345680.0,
        9007199254740993.0,
        // Digits that need the last bit, and powers of two, whose neighbours differ.
        5e-323,
        2f64.powi(-1022),
        2f64.powi(1023),
        4.4501477170144023e-308,
        8.41e21,
        9.0608011534336e15,
        4.708356024711512e18,
    ];
    all.extend((-300..300).step_by(7).map(|e| 2f64.powi(e)));
    while all.len() < count {
        all.push(match random.below(4) {
            0 => f64::from_bits(random.next()),
            1 => random.below(1_000_000) as f64 / 1000.0,
            2 => (random.next() >> random.below(60)) as f64,
            _ => f64::from_bits((random.next() & !(0x7ff << 52)) | ((1023 + 20) << 52)) / 7.0,
        });
    }
    all.retain(|x| x.is_finite());
    all
}

#[test]
fn floats_are_written_and_read_exactly() {
    let s = &mut session();
    eval(
        s,
        "(defn read-f64s ^(Result (Vec f64) ReadError) [s] (read-string s))
         (defn read-f32s ^(Result (Vec f32) ReadError) [s] (read-string s))",
    );
    let random = &mut Random(1);
    let all = floats(random, 6000);
    let join = |texts: Vec<String>| format!("[{}]", texts.join(" "));
    for all in all.chunks(500) {
        let text = join(all.iter().map(|x| format!("{x:?}")).collect());
        assert_eq!(eval(s, &format!("(= (pr-str {text}) {})", quoted(&text))), "true", "{text}");
        let read = format!("(= (read-f64s {}) (ok {text}))", quoted(&text));
        assert_eq!(eval(s, &read), "true", "{text}");
        let narrow: Vec<_> = all.iter().map(|x| *x as f32).filter(|x| x.is_finite()).collect();
        let text = join(narrow.iter().map(|x| format!("{x:?}")).collect());
        let same = format!("(let [^(Vec f32) v {text}] (= (pr-str v) {}))", quoted(&text));
        assert_eq!(eval(s, &same), "true", "{text}");
        let read = format!("(= (read-f32s {}) (ok {text}))", quoted(&text));
        assert_eq!(eval(s, &read), "true", "{text}");
    }
    s.check_memory().unwrap();
}

/// Decimal numbers with any number of digits, many just at the middle between two others.
#[test]
fn decimals_are_rounded_to_the_nearest_number() {
    let s = &mut session();
    eval(
        s,
        "(defn read-f64s ^(Result (Vec f64) ReadError) [s] (read-string s))
         (defn read-f32s ^(Result (Vec f32) ReadError) [s] (read-string s))",
    );
    let random = &mut Random(2);
    let mut all: Vec<String> = [
        "0.0",
        "00.10",
        "1e-400",
        "2.4703282292062327e-324",
        "2.4703282292062328e-324",
        "1.7976931348623158e308",
        "1.e5",
        "1E+5",
        "3.4028235677973366e38",
        "7.006492321624085e-46",
        "7.006492321624086e-46",
        "0e999999999999999999999999",
    ]
    .map(String::from)
    .into();
    while all.len() < 1500 {
        let x = f64::from_bits(random.next() & !(1 << 63));
        if !x.is_finite() || x > 1e300 {
            continue;
        }
        // Rust writes all digits of the exact value.
        let narrow = (x as f32).max(f32::MIN_POSITIVE);
        let half = match random.below(3) {
            0 => {
                let n = 2 * (random.next() >> 11 | 1 << 52) as u128 + 1;
                format!("{}", n << random.below(60))
            }
            1 if narrow < 1e30 => {
                let next = f32::from_bits(narrow.to_bits() + 1);
                format!("{:e}", (f64::from(narrow) + f64::from(next)) / 2.0)
            }
            _ => {
                let digits: String = (0..1 + random.below(40))
                    .map(|_| char::from(b'0' + random.below(10) as u8))
                    .collect();
                format!("0.{digits}e{}", random.below(600) as i32 - 310)
            }
        };
        let (digits, exponent) = half.split_once('e').unwrap_or((&half, "0"));
        // A bit more or less than that.
        let digits = match (random.below(3), digits.contains('.')) {
            (0, _) => digits.to_owned(),
            (1, true) => format!("{digits}000000000000000000001"),
            (1, false) => format!("{digits}.{}1", "0".repeat(random.below(900))),
            _ => format!("{}.5", digits.split_once('.').map_or(digits, |(whole, _)| whole)),
        };
        let text = format!("{digits}e{exponent}");
        if text.parse::<f64>().unwrap().is_finite() {
            all.push(text);
        }
    }
    for all in all.chunks(250) {
        let text = format!("[{}]", all.join(" "));
        // The compiler reads literals with Rust's own functions.
        let exact: Vec<_> =
            all.iter().map(|x| format!("{:?}", x.parse::<f64>().unwrap())).collect();
        let read = format!("(= (read-f64s {}) (ok [{}]))", quoted(&text), exact.join(" "));
        assert_eq!(eval(s, &read), "true", "{text}");
        let narrow = all.iter().filter(|x| x.parse::<f32>().unwrap().is_finite());
        let (text, exact): (Vec<_>, Vec<_>) =
            narrow.map(|x| (x.clone(), format!("{:?}", x.parse::<f32>().unwrap()))).unzip();
        let text = format!("[{}]", text.join(" "));
        let read = format!("(= (read-f32s {}) (ok [{}]))", quoted(&text), exact.join(" "));
        assert_eq!(eval(s, &read), "true", "{text}");
    }
}

/// Both readers must accept the same text, and read the same from it.
#[test]
fn readers_agree() {
    let s = &mut session();
    eval(
        s,
        "(defn read-again ^string [text]
           (let [^(Result Syntax ReadError) form (read-string text)]
             (match form (ok form) (pr-str form) (err _) \"error\")))",
    );
    // Each text with what the compiler's reader makes of it.
    let mut cases = Vec::new();
    let mut check = |text: &str| {
        // One form around all of them. A comment at the end must not hide the bracket.
        let text = format!("[{text}\n]");
        let file = Sources::default().add("test", &*text);
        let expected = match read_all(file, &text) {
            Ok(forms) if forms.len() == 1 && integers_fit(&forms[0]) => format!("'{}", forms[0]),
            _ => "error".to_owned(),
        };
        cases.push((text, expected));
    };
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/corpus");
    let mut sources = Vec::new();
    for file in std::fs::read_dir(directory).unwrap() {
        let text = std::fs::read_to_string(file.unwrap().path()).unwrap();
        check(&text);
        sources.push(text);
    }
    assert!(sources.len() > 10);
    for text in [
        "",
        "a/b / + - -> ~> name# x' :k :a/b",
        "a/",
        "/a",
        "a/b/c",
        ":",
        "::a",
        "1a",
        "a:b",
        "-",
        "+1",
        "- 1",
        "-a",
        "0x",
        "0xg",
        "0xFF -0x10 2r101 36rZ 37r1 1r0 3r9 r1 01r1 2R1",
        "1.",
        ".5",
        "1.5.2",
        "1e5 1E5 1e+5 1e-5 1e 1e+",
        "9223372036854775807 9223372036854775808",
        "-9223372036854775808",
        "18446744073709551615",
        "18446744073709551616",
        "`(a -9223372036854775809)",
        "1e308 1e309",
        "##Inf ##-Inf ##NaN",
        "##foo",
        "#foo",
        "#",
        "\\a \\( \\) \\newline \\u0041 \\u00e9 \\u10FFFF \\\\ \\\" \\;",
        "\\",
        "\\ab",
        "\\uD800",
        "\\u110000",
        "\\u12",
        "\\λ",
        "\\u",
        "\"\\u0041\\n\\\"\\\\\"",
        "\"\\q\"",
        "\"\\u12\"",
        "\"\\uD800\"",
        "\"abc",
        "^s64 x",
        "^{:a 1} ^b [1]",
        "^1 x",
        "^a 1",
        "^a",
        "'a `(~b ~@c) @d",
        "'",
        "#_a b",
        "#_ #_ a b c",
        "#_",
        "; hi",
        "a;b\nc",
        "(",
        ")",
        "(]",
        "{:a}",
        "{:a 1, :b 2}",
        "#{1 2}",
        "#{",
        "#(f % %3 #_%4 [%2])",
        "#(f #(g))",
        "#(f % #_#(g))",
        "#(f)(#(g %))",
        "#()",
        "#(",
        "#(%0)",
        "#(%&)",
        "#(%20 %)",
        "#(%21)",
        "#(%/a a%)",
        "%",
        "a,b",
        "\u{a0}a\u{3000}b",
        "true false true/a",
        "nil",
    ] {
        check(text);
    }
    // Pieces of source with a few characters changed.
    let random = &mut Random(3);
    let marks: Vec<char> = "()[]{}\"\\;'`~@^#%:/_ \n,0129exrun-+.λ".chars().collect();
    for _ in 0..4000 {
        let source: Vec<char> = random.pick(&sources).chars().collect();
        let start = random.below(source.len());
        let end = (start + random.below(40)).min(source.len());
        let mut text = source[start..end].to_vec();
        for _ in 0..random.below(4) {
            let at = random.below(text.len() + 1);
            text.insert(at, *random.pick(&marks));
        }
        let text: String = text.into_iter().collect();
        // Only the compiler's reader finds duplicates before they become values.
        if !text.contains('{') {
            check(&text);
        }
    }
    // Tokens that are nearly numbers or names.
    let marks: Vec<char> = "00112789afxXrReE+-./:".chars().collect();
    for _ in 0..4000 {
        let token: String = (0..1 + random.below(9)).map(|_| *random.pick(&marks)).collect();
        check(&token);
    }
    for cases in cases.chunks(100) {
        let list = |of: fn(&(String, String)) -> &str| {
            format!("[{}]", cases.iter().map(|case| quoted(of(case))).collect::<Vec<_>>().join(" "))
        };
        let (texts, expected) = (list(|(text, _)| text), list(|(_, expected)| expected));
        if eval(s, &format!("(= (map read-again {texts}) {expected})")) == "true" {
            continue;
        }
        for (text, expected) in cases {
            let found = eval(s, &format!("(= (read-again {}) {})", quoted(text), quoted(expected)));
            assert_eq!(found, "true", "{text}\nexpected {expected}");
        }
    }
}

/// Whether each integer has a type that holds it. The compiler's reader takes larger ones, so
/// that the error can name the type that is needed, but reading text at run time doesn't.
fn integers_fit(form: &Form) -> bool {
    let fits = match &form.kind {
        Kind::Int(value) => (i128::from(i64::MIN)..=i128::from(u64::MAX)).contains(value),
        Kind::List(all) | Kind::Vector(all) | Kind::Map(all) | Kind::Set(all) => {
            all.iter().all(integers_fit)
        }
        _ => true,
    };
    fits && form.meta.iter().all(integers_fit)
}

const TYPES: &str = "
(defrecord Item [^string name ^(Option f32) weight])
(defrecord Pair [^a left ^b right])
(defvariant Shape (dot) (circle [^Item item ^char label]) (group [^(Vec Shape) shapes]))
(defvariant Tree (leaf) (node [^Tree left ^a value ^Tree right]))";

/// Types without arguments that random values have.
const SIMPLE: &[&str] = &[
    "bool", "char", "s8", "s16", "s32", "s64", "u8", "u16", "u32", "u64", "f32", "f64", "string",
    "unit", "Keyword", "Item", "Shape", "Syntax",
];
/// The same for those with arguments.
const APPLIED: &[&str] =
    &["Vec", "Array", "Set", "Map", "Option", "Result", "Tuple", "Pair", "Tree"];

/// Every type that programs get from the library must be among the random ones, or be an
/// ordinary record or variant like those. See section 3.9 of DESIGN.md.
#[test]
fn all_types_of_the_library_are_covered() {
    let session = session();
    let state = session.compiler.state();
    let prims = abel_compiler::Prim::ALL.map(|prim| prim.name());
    for name in prims {
        assert!(SIMPLE.contains(&name), "`{name}` isn't among the random types");
    }
    for def in
        state.public_library("abel.core").filter(|def| def.class == abel_compiler::Class::Type)
    {
        const ORDINARY: &[&str] = &["Step", "ReadError"];
        // What these print isn't source. `tests/corpus` has examples.
        const UNREADABLE: &[&str] =
            &["Task", "Reader", "Writer", "Future", "Promise", "Buffer", "Shared"];
        let is_covered =
            [SIMPLE, APPLIED, ORDINARY, UNREADABLE].iter().any(|names| names.contains(&&*def.name));
        assert!(is_covered, "`{}` isn't among the random types", def.name);
    }
}

/// A random type.
fn random_type(random: &mut Random, depth: usize) -> String {
    if depth == 0 || random.below(4) == 0 {
        return (*random.pick(SIMPLE)).to_owned();
    }
    let mut part = || random_type(random, depth - 1);
    let (a, b) = (part(), part());
    match *random.pick(APPLIED) {
        name @ ("Map" | "Result" | "Tuple" | "Pair") => format!("({name} {a} {b})"),
        name => format!("({name} {a})"),
    }
}

/// The source of a random value of a type, in the way that values are printed, except that
/// maps and sets are in any order.
fn random_value(random: &mut Random, ty: &str, depth: usize) -> String {
    let file = Sources::default().add("", ty);
    let form = &read_all(file, ty).unwrap()[0];
    if let Kind::List(parts) = &form.kind {
        let parts: Vec<_> = parts.iter().map(Form::to_string).collect();
        let is_deep = depth > 5;
        let count = if is_deep { 0 } else { random.below(5) };
        let mut part = |i: usize| random_value(random, &parts[i], depth + 1);
        let mut unique = |i: usize| {
            let mut all: Vec<_> = (0..count).map(|_| part(i)).collect();
            all.sort();
            all.dedup();
            // These differ as text only.
            let zeros = all.iter().filter(|x| x.contains("0.0")).count();
            all.truncate(if zeros > 0 { 1 } else { count });
            all
        };
        return match &*parts[0] {
            "Vec" => format!("[{}]", (0..count).map(|_| part(1)).collect::<Vec<_>>().join(" ")),
            "Array" => format!(
                "(array{})",
                (0..count).map(|_| " ".to_owned() + &part(1)).collect::<String>()
            ),
            "Set" => format!("#{{{}}}", unique(1).join(" ")),
            "Map" => {
                let keys = unique(1);
                let entries: Vec<_> =
                    keys.into_iter().map(|key| format!("{key} {}", part(2))).collect();
                format!("{{{}}}", entries.join(", "))
            }
            "Option" if is_deep || count == 0 => "(none)".into(),
            "Option" => format!("(some {})", part(1)),
            "Result" if count % 2 == 0 => format!("(ok {})", part(1)),
            "Result" => format!("(err {})", part(2)),
            "Tuple" => format!("(tuple {} {})", part(1), part(2)),
            "Pair" => format!("(->Pair {} {})", part(1), part(2)),
            "Tree" if count < 2 => "(leaf)".into(),
            "Tree" => {
                let left = random_value(random, ty, depth + 2);
                let value = random_value(random, &parts[1], depth + 1);
                format!("(node {left} {value} (leaf))")
            }
            other => unreachable!("{other}"),
        };
    }
    let mut int = |min: i128, max: i128| match random.below(5) {
        0 => min.to_string(),
        1 => max.to_string(),
        _ => (min + (random.next() as i128 % 200).min(max - min)).to_string(),
    };
    match ty {
        "bool" => ["true", "false"][random.below(2)].into(),
        "char" => (*random.pick(&[
            "\\a",
            "\\newline",
            "\\u0001",
            "\\λ",
            "\\(",
            "\\\\",
            "\\u00A0",
            "\\😀",
        ]))
        .into(),
        "s8" => int(i8::MIN.into(), i8::MAX.into()),
        "s16" => int(i16::MIN.into(), i16::MAX.into()),
        "s32" => int(i32::MIN.into(), i32::MAX.into()),
        "s64" => int(i64::MIN.into(), i64::MAX.into()),
        "u8" => int(0, u8::MAX.into()),
        "u16" => int(0, u16::MAX.into()),
        "u32" => int(0, u32::MAX.into()),
        "u64" => int(0, u64::MAX.into()),
        "f32" => (*random.pick(&["1.5", "-0.1", "##Inf", "1e-45", "3.4028235e38", "0.0"])).into(),
        "f64" => {
            (*random.pick(&["1.5", "-0.1", "##-Inf", "5e-324", "1.7976931348623157e308", "0.0"]))
                .into()
        }
        "string" => {
            (*random.pick(&["\"\"", "\"a b\"", "\"\\\"\\\\\\n\\t\\r\"", "\"é\\u0085\\u007F😀\""]))
                .into()
        }
        "unit" => "unit".into(),
        "Keyword" => {
            (*random.pick(&[":a", ":b-c", ":x/y", "(keyword \"a b\")", "(keyword \"\")"])).into()
        }
        "Syntax" => {
            (*random.pick(&["'a", "'(f ^s64 x [1 :k])", "'(quote \"s\")", "'#{\\a}", "'()", "'-5"]))
                .into()
        }
        "Item" => format!(
            "(->Item {} {})",
            random_value(random, "string", depth),
            random_value(random, "(Option f32)", depth)
        ),
        "Shape" if depth > 5 => "(dot)".into(),
        "Shape" => match random.below(3) {
            0 => "(dot)".into(),
            1 => format!(
                "(circle {} {})",
                random_value(random, "Item", depth),
                random_value(random, "char", depth)
            ),
            _ => format!("(group {})", random_value(random, "(Vec Shape)", depth + 1)),
        },
        other => unreachable!("{other}"),
    }
}

/// `pr-str` writes what the session prints, and `read-string` makes the same value of it.
#[test]
fn values_survive_printing_and_reading() {
    // Compiling takes most of the time, and doesn't share anything between types.
    std::thread::scope(|scope| {
        for seed in 0..4 {
            scope.spawn(move || {
                let s = &mut session();
                eval(s, TYPES);
                let random = &mut Random(100 + seed);
                for _ in 0..60 {
                    let ty = random_type(random, 3);
                    let value = random_value(random, &ty, 0);
                    let shown = eval(s, &format!("(let [^{ty} v {value}] v)"));
                    if shown.contains("#<") {
                        continue;
                    }
                    let code = format!(
                        "(let [^{ty} v {value}
                               text (pr-str v)
                               ^(Result {ty} ReadError) again (read-string text)]
                           (tuple (= text {}) (= again (ok v))))",
                        quoted(&shown)
                    );
                    assert_eq!(eval(s, &code), "(tuple true true)", "{ty}: {value}");
                    s.check_memory().unwrap_or_else(|e| panic!("{ty} {value}: {e}"));
                }
            });
        }
    });
}

/// Text that is nested too deeply is an error, not a trap.
#[test]
fn deep_text_is_an_error() {
    let s = &mut session();
    eval(
        s,
        "(defvariant List (end) (item [^List rest]))
         (defn nested ^string [^s64 n]
           (str (reduce str \"\" (repeat n \"(item \")) \"(end)\" (reduce str \"\" (repeat n \")\"))))
         (defn depth ^s64 [^(Result List ReadError) list]
           (match list
             (ok list) (loop [n 0 list list] (match list (end) n (item rest) (recur (inc n) rest)))
             (err _) -1))",
    );
    assert_eq!(eval(s, "(depth (read-string (nested 199)))"), "199");
    assert_eq!(eval(s, "(depth (read-string (nested 200)))"), "-1");
    assert_eq!(eval(s, "(depth (read-string (nested 100000)))"), "-1");
    // Values with many parts need more of the stack at each level.
    eval(
        s,
        "(defvariant Wide
           (stop)
           (wide [^(Map string (Vec (Option Wide))) parts ^(Tuple f64 string u64) more]))
         (defn read-wide [text]
           (let [^(Result Wide ReadError) wide (read-string text)]
             (match wide (ok wide) (= (pr-str wide) text) (err _) false)))",
    );
    let (open, close) = ("(wide {\"a\" [(some ", ")]} (tuple 0.1 \"b\" 3))");
    let text = open.repeat(49) + "(stop)" + &close.repeat(49);
    assert_eq!(eval(s, &format!("(read-wide {})", quoted(&text))), "true");
    s.check_memory().unwrap();
}

/// At a prompt, `*1` is the last value, with its type.
#[test]
fn the_last_value_has_a_name() {
    let s = &mut session();
    s.compiler.keep_last = true;
    let typed = |s: &mut Session, text: &str| {
        let file = s.compiler.sources.add("test", text);
        let form = read_all(file, text).unwrap().remove(0);
        let result = match s.eval(&form) {
            Ok(evaluated) => evaluated.typed(),
            Err(error) => error.render(&s.compiler.sources, false),
        };
        s.check_memory().unwrap_or_else(|e| panic!("{text}: {e}"));
        result
    };
    assert!(typed(s, "*1").starts_with("error: unknown name `*1`"));
    assert_eq!(typed(s, "[(u8 1) 2]"), "[1 2] : (Vec u8)");
    assert_eq!(typed(s, "(conj *1 3)"), "[1 2 3] : (Vec u8)");
    // Definitions and errors don't change it.
    assert_eq!(typed(s, "(def size (count *1))"), "size : s64");
    assert!(typed(s, "(nth *1 5)").contains("out of range"));
    assert!(typed(s, "(foo)").starts_with("error: "));
    assert_eq!(typed(s, "*1"), "[1 2 3] : (Vec u8)");
    // Functions keep the value that they were made with.
    assert_eq!(typed(s, "(defn old [] (count *1))"), "old : (Fn [] s64)");
    assert_eq!(typed(s, "(def add (fn [^s64 x] (+ x (count *1))))"), "add : (Fn [s64] s64)");
    assert_eq!(typed(s, "(str \"new\" \"er\")"), "\"newer\" : string");
    assert_eq!(
        typed(s, "(tuple (old) (add 1) *1)"),
        "(tuple 3 4 \"newer\") : (Tuple s64 s64 string)"
    );
    assert_eq!(typed(s, "(fn [^s64 x] (tuple x *1))").split(' ').next(), Some("#<function>"));
    assert_eq!(
        typed(s, "(*1 5)"),
        "(tuple 5 (tuple 3 4 \"newer\")) : (Tuple s64 (Tuple s64 s64 string))"
    );
    assert_eq!(typed(s, "unit"), "unit : unit");
    assert_eq!(typed(s, "*1"), "unit : unit");
    // What is no longer named is freed.
    typed(s, "(range 100000)");
    let used = s.memory_used();
    for _ in 0..20 {
        typed(s, "(map inc *1)");
    }
    assert!(s.memory_used() < used * 4, "{} {used}", s.memory_used());
}
