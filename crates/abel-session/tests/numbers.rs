//! Checks every integer operation and conversion at the boundaries of every type,
//! against the same calculation in 128 bits.

use abel_compiler::{Compiler, NoLoader, NoWit};
use abel_session::{Error, Program};
use abel_wit::{Component, Packages};
use std::fmt::Write;
use wasmtime::component::Val;

const INTS: [&str; 8] = ["s8", "s16", "s32", "s64", "u8", "u16", "u32", "u64"];

fn range(ty: &str) -> (i128, i128) {
    let bits: u32 = ty[1..].parse().unwrap();
    match ty.starts_with('s') {
        true => (-(1 << (bits - 1)), (1 << (bits - 1)) - 1),
        false => (0, (1 << bits) - 1),
    }
}

/// Values where operations are likely to go wrong.
fn samples(ty: &str) -> Vec<i128> {
    let (min, max) = range(ty);
    let root = 1i128 << (ty[1..].parse::<u32>().unwrap() / 2);
    let mut all = vec![
        min,
        min + 1,
        min / 2,
        -root,
        -7,
        -2,
        -1,
        0,
        1,
        2,
        3,
        7,
        root - 1,
        root,
        root + 1,
        max / 2,
        max / 2 + 1,
        max - 1,
        max,
    ];
    all.retain(|v| (min..=max).contains(v));
    all.sort();
    all.dedup();
    all
}

fn val(ty: &str, v: i128) -> Val {
    match ty {
        "s8" => Val::S8(v as i8),
        "s16" => Val::S16(v as i16),
        "s32" => Val::S32(v as i32),
        "s64" => Val::S64(v as i64),
        "u8" => Val::U8(v as u8),
        "u16" => Val::U16(v as u16),
        "u32" => Val::U32(v as u32),
        _ => Val::U64(v as u64),
    }
}

/// Keeps the low bits, as the wrapping operations do.
fn wrap(ty: &str, v: i128) -> i128 {
    let (min, max) = range(ty);
    (v - min).rem_euclid(max - min + 1) + min
}

struct Built {
    compiler: Compiler,
    component: Component,
    program: Program,
}

impl Built {
    fn new(text: &str) -> Self {
        let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(NoWit));
        fn render(c: &Compiler, e: Vec<abel_syntax::Diagnostic>) -> ! {
            panic!("{}", Error::Compile(e).render(&c.sources, false))
        }
        if let Err(e) = compiler.load_file("numbers", text) {
            render(&compiler, e)
        }
        let component =
            Packages::default().build(&compiler).unwrap_or_else(|e| render(&compiler, e));
        let program = Program::new(&component.bytes).unwrap();
        Self { compiler, component, program }
    }

    /// The result, or the message of a trap.
    fn call(&self, name: &str, args: &[Val]) -> Result<Val, String> {
        let source =
            Some((self.compiler.state(), &self.compiler.sources, &self.component.sites[..]));
        match self.program.invoke(name, args, source) {
            Ok(val) => Ok(val.unwrap()),
            Err(Error::Trap(diagnostic)) => Err(diagnostic.message),
            Err(Error::Compile(_) | Error::Exit(_)) => unreachable!(),
        }
    }
}

#[test]
fn integer_operations() {
    type Expected = fn(i128, i128) -> Option<i128>;
    type Exact = fn(i128, i128) -> i128;
    type Compare = fn(&i128, &i128) -> bool;
    let overflow = "integer overflow";
    let checked: [(&str, &str, Expected); 11] = [
        ("add", "+", |a, b| Some(a + b)),
        ("sub", "-", |a, b| Some(a - b)),
        ("mul", "*", |a, b| Some(a.saturating_mul(b))),
        ("quot", "quot", |a, b| (b != 0).then(|| a / b)),
        ("rem", "rem", |a, b| (b != 0).then(|| a % b)),
        ("mod", "mod", |a, b| (b != 0).then(|| ((a % b) + b) % b)),
        ("min", "min", |a, b| Some(a.min(b))),
        ("max", "max", |a, b| Some(a.max(b))),
        ("and", "bit-and", |a, b| Some(a & b)),
        ("or", "bit-or", |a, b| Some(a | b)),
        ("xor", "bit-xor", |a, b| Some(a ^ b)),
    ];
    let wrapping: [(&str, Exact); 3] =
        [("add", |a, b| a + b), ("sub", |a, b| a - b), ("mul", |a, b| a.wrapping_mul(b))];
    let comparing: [(&str, &str, Compare); 6] = [
        ("eq", "=", i128::eq),
        ("ne", "not=", i128::ne),
        ("lt", "<", i128::lt),
        ("le", "<=", i128::le),
        ("gt", ">", i128::gt),
        ("ge", ">=", i128::ge),
    ];
    let mut text = String::new();
    for ty in INTS {
        let mut define = |name: String, op: &str| {
            writeln!(text, "(defn ^:export {name}-{ty} [^{ty} a ^{ty} b] ({op} a b))").unwrap()
        };
        for (name, op, _) in checked {
            define(name.into(), op);
        }
        for (name, _) in wrapping {
            define(format!("wrapping-{name}"), &format!("wrapping-{name}"));
            define(format!("{name}-overflows"), &format!("{name}-overflows?"));
        }
        for (name, op, _) in comparing {
            define(name.into(), op);
        }
        for (name, op) in [("shl", "bit-shift-left"), ("shr", "bit-shift-right")] {
            writeln!(text, "(defn ^:export {name}-{ty} [^{ty} a ^s64 b] ({op} a b))").unwrap();
        }
        writeln!(text, "(defn ^:export not-{ty} [^{ty} a] (bit-not a))").unwrap();
        if ty.starts_with('s') {
            writeln!(text, "(defn ^:export neg-{ty} [^{ty} a] (- a))").unwrap();
            writeln!(text, "(defn ^:export abs-{ty} [^{ty} a] (abs a))").unwrap();
        }
    }
    let built = Built::new(&text);
    let mut count = 0;
    for ty in INTS {
        let (min, max) = range(ty);
        let fit = |v: i128| match (min..=max).contains(&v) {
            true => Ok(val(ty, v)),
            false => Err(overflow.to_owned()),
        };
        let mut check = |name: &str, args: &[Val], expected: Result<Val, String>| {
            count += 1;
            let found = built.call(&format!("{name}-{ty}"), args);
            assert_eq!(found, expected, "{name}-{ty} {args:?}");
        };
        for a in samples(ty) {
            for b in samples(ty) {
                let args = [val(ty, a), val(ty, b)];
                for (name, _, expected) in checked {
                    let expected = match expected(a, b) {
                        Some(v) => fit(v),
                        None => Err("division by zero".to_owned()),
                    };
                    check(name, &args, expected);
                }
                for (name, expected) in wrapping {
                    let exact = expected(a, b);
                    let wrapped = val(ty, wrap(ty, exact));
                    check(&format!("wrapping-{name}"), &args, Ok(wrapped));
                    let overflows = Ok(Val::Bool(fit(exact).is_err()));
                    check(&format!("{name}-overflows"), &args, overflows);
                }
                for (name, _, expected) in comparing {
                    check(name, &args, Ok(Val::Bool(expected(&a, &b))));
                }
            }
            let bits: i128 = ty[1..].parse().unwrap();
            for amount in [i64::MIN as i128, -1, 0, 1, bits / 2, bits - 1, bits, 1 << 32] {
                let args = [val(ty, a), Val::S64(amount as i64)];
                let shift = |v: fn(i128, i128) -> i128| match (0..bits).contains(&amount) {
                    true => Ok(val(ty, wrap(ty, v(a, amount)))),
                    false => Err("the shift amount is out of range".to_owned()),
                };
                check("shl", &args, shift(|a, n| a << n));
                check("shr", &args, shift(|a, n| a >> n));
            }
            let args = [val(ty, a)];
            check("not", &args, Ok(val(ty, wrap(ty, !a))));
            if min < 0 {
                check("neg", &args, fit(-a));
                check("abs", &args, fit(a.abs()));
            }
        }
    }
    assert!(count > 20_000, "{count}");
}

#[test]
fn conversions() {
    let mut text = String::new();
    for from in INTS {
        for to in INTS {
            writeln!(text, "(defn ^:export {from}-to-{to} [^{from} a] ({to} a))").unwrap();
            writeln!(text, "(defn ^:export {from}-wrap-{to} [^{from} a] (wrapping-{to} a))")
                .unwrap();
        }
        writeln!(text, "(defn ^:export {from}-to-char [^{from} a] (char a))").unwrap();
        writeln!(text, "(defn ^:export char-to-{from} [^char a] ({from} a))").unwrap();
        for float in ["f32", "f64"] {
            writeln!(text, "(defn ^:export {from}-to-{float} [^{from} a] ({float} a))").unwrap();
            writeln!(text, "(defn ^:export {float}-to-{from} [^{float} a] ({from} a))").unwrap();
        }
    }
    let built = Built::new(&text);
    let mismatch = |to: &str| Err(format!("the value doesn't fit in `{to}`"));
    let fit = |to: &str, v: i128| match (range(to).0..=range(to).1).contains(&v) {
        true => Ok(val(to, v)),
        false => mismatch(to),
    };
    // Every type's boundaries are tried in every other type that has them.
    let all: std::collections::BTreeSet<i128> = INTS.iter().flat_map(|ty| samples(ty)).collect();
    for from in INTS {
        for a in all.iter().copied().filter(|a| fit(from, *a).is_ok()) {
            let args = [val(from, a)];
            for to in INTS {
                assert_eq!(
                    built.call(&format!("{from}-to-{to}"), &args),
                    fit(to, a),
                    "{from} {to} {a}"
                );
                let wrapped = Ok(val(to, wrap(to, a)));
                assert_eq!(
                    built.call(&format!("{from}-wrap-{to}"), &args),
                    wrapped,
                    "{from} {to} {a}"
                );
            }
            let c = u32::try_from(a).ok().and_then(char::from_u32).map(Val::Char);
            let c = c.ok_or("the value doesn't fit in `char`".to_owned());
            assert_eq!(built.call(&format!("{from}-to-char"), &args), c, "{from} char {a}");
            assert_eq!(built.call(&format!("{from}-to-f32"), &args), Ok(Val::Float32(a as f32)));
            assert_eq!(built.call(&format!("{from}-to-f64"), &args), Ok(Val::Float64(a as f64)));
        }
        for c in ['\0', 'a', '\u{ff}', '\u{d7ff}', '\u{e000}', '\u{ffff}', char::MAX] {
            let found = built.call(&format!("char-to-{from}"), &[Val::Char(c)]);
            assert_eq!(found, fit(from, c as i128), "{c:?} to {from}");
        }
    }
    for to in INTS {
        let (min, max) = range(to);
        let mut floats = vec![
            0.0,
            -0.0,
            0.9,
            -0.9,
            1.5,
            -1.5,
            f64::NAN,
            f64::INFINITY,
            f64::NEG_INFINITY,
            1e300,
        ];
        for edge in [min as f64, max as f64, (max + 1) as f64] {
            floats.extend([
                edge,
                edge - 0.5,
                edge + 0.5,
                edge - 1.0,
                edge + 1.0,
                edge.next_up(),
                edge.next_down(),
            ]);
        }
        for a in floats {
            // `as` saturates, so compare only what is in range.
            let expect = |a: f64| match a.is_finite() && a.abs() < 1e30 {
                true => fit(to, a.trunc() as i128),
                false => mismatch(to),
            };
            assert_eq!(
                built.call(&format!("f64-to-{to}"), &[Val::Float64(a)]),
                expect(a),
                "{a} to {to}"
            );
            let a = a as f32;
            assert_eq!(
                built.call(&format!("f32-to-{to}"), &[Val::Float32(a)]),
                expect(a.into()),
                "{a} to {to}"
            );
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum Number {
    Int(i128),
    F32(f32),
    F64(f64),
}

const NUMBERS: [&str; 10] = ["s8", "s16", "s32", "s64", "u8", "u16", "u32", "u64", "f32", "f64"];

/// The table in DESIGN.md, written out, with nothing for numbers that can't be mixed.
fn common(a: &str, b: &str) -> &'static str {
    let row = match a {
        "s8" => ["s8", "s16", "s32", "s64", "s16", "s32", "s64", "", "f32", "f64"],
        "s16" => ["s16", "s16", "s32", "s64", "s16", "s32", "s64", "", "f32", "f64"],
        "s32" => ["s32", "s32", "s32", "s64", "s32", "s32", "s64", "", "f64", "f64"],
        "s64" => ["s64", "s64", "s64", "s64", "s64", "s64", "s64", "", "", ""],
        "u8" => ["s16", "s16", "s32", "s64", "u8", "u16", "u32", "u64", "f32", "f64"],
        "u16" => ["s32", "s32", "s32", "s64", "u16", "u16", "u32", "u64", "f32", "f64"],
        "u32" => ["s64", "s64", "s64", "s64", "u32", "u32", "u32", "u64", "f64", "f64"],
        "u64" => ["", "", "", "", "u64", "u64", "u64", "u64", "", ""],
        "f32" => ["f32", "f32", "f64", "", "f32", "f32", "f64", "", "f32", "f64"],
        _ => ["f64", "f64", "f64", "", "f64", "f64", "f64", "", "f64", "f64"],
    };
    row[NUMBERS.iter().position(|ty| *ty == b).unwrap()]
}

struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn below(&mut self, limit: usize) -> usize {
        ((self.next() >> 32) % limit as u64) as usize
    }

    /// A boundary or any value of a type.
    fn number(&mut self, ty: &str) -> Number {
        const FLOATS: [f64; 12] = [
            0.0,
            -0.0,
            1.0,
            -1.5,
            255.0,
            32768.0,
            16777217.0,
            9223372036854775808.0,
            1e300,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
        ];
        let bits = self.next();
        let choice = self.below(3);
        match (ty, choice) {
            ("f32", 0) => Number::F32(f32::from_bits(bits as u32)),
            ("f64", 0) => Number::F64(f64::from_bits(bits)),
            ("f32", 1) => Number::F32((bits as i64 >> 40) as f32 / 8.0),
            ("f64", 1) => Number::F64((bits as i64 >> 20) as f64 / 8.0),
            ("f32", _) => Number::F32(FLOATS[self.below(FLOATS.len())] as f32),
            ("f64", _) => Number::F64(FLOATS[self.below(FLOATS.len())]),
            (_, 0) => Number::Int(wrap(ty, bits as i128)),
            _ => {
                let all = samples(ty);
                Number::Int(all[self.below(all.len())])
            }
        }
    }
}

fn number_val(ty: &str, number: Number) -> Val {
    match number {
        Number::Int(v) => val(ty, v),
        Number::F32(v) => Val::Float32(v),
        Number::F64(v) => Val::Float64(v),
    }
}

fn convert(number: Number, to: &str) -> Result<Number, String> {
    Ok(match (number, to) {
        (Number::Int(v), "f32") => Number::F32(v as f32),
        (Number::Int(v), "f64") => Number::F64(v as f64),
        (Number::F32(v), "f64") => Number::F64(v.into()),
        (Number::Int(v), _) if !(range(to).0..=range(to).1).contains(&v) => {
            return Err(format!("the value doesn't fit in `{to}`"));
        }
        _ => number,
    })
}

/// Whether two numbers can be the operands of an operation.
fn can_mix(op: &str, a: &str, b: &str) -> bool {
    let is_wide = |ty: &str| ty == "s64" || ty == "u64";
    match op {
        "/" => !is_wide(a) && !is_wide(b),
        _ => !common(a, b).is_empty(),
    }
}

/// The smaller number, or the larger one if `larger`, as Wasm defines it.
fn pick(a: f64, b: f64, larger: bool) -> f64 {
    if a.is_nan() || b.is_nan() {
        return f64::NAN;
    }
    let first = if a == b { a.is_sign_negative() } else { a < b };
    if first != larger { a } else { b }
}

/// What an operation gives, calculated from the table and with Rust's numbers.
fn model(op: &str, (at, a): (&str, Number), (bt, b): (&str, Number)) -> Result<Val, String> {
    if let "=" | "==" | "not=" | "<" | "<=" | ">" | ">=" = op {
        let order = match (a, b) {
            (Number::Int(a), Number::Int(b)) => Some(a.cmp(&b)),
            _ => {
                let to = common(at, bt);
                let float = |n| match convert(n, to).unwrap() {
                    Number::F32(v) => v.into(),
                    Number::F64(v) => v,
                    Number::Int(_) => unreachable!(),
                };
                float(a).partial_cmp(&float(b))
            }
        };
        return Ok(Val::Bool(match op {
            "=" | "==" => order.is_some_and(|o| o.is_eq()),
            "not=" => !order.is_some_and(|o| o.is_eq()),
            "<" => order.is_some_and(|o| o.is_lt()),
            "<=" => order.is_some_and(|o| o.is_le()),
            ">" => order.is_some_and(|o| o.is_gt()),
            _ => order.is_some_and(|o| o.is_ge()),
        }));
    }
    let to = match op {
        "/" if (at, bt) == ("f32", "f32") => "f32",
        "/" => "f64",
        _ => common(at, bt),
    };
    match (convert(a, to)?, convert(b, to)?) {
        (Number::Int(a), Number::Int(b)) => {
            let zero = || "division by zero".to_owned();
            let exact = match op.trim_start_matches("wrapping-").trim_end_matches("-overflows?") {
                "+" | "add" => a + b,
                "-" | "sub" => a - b,
                // The low bits are right even if this overflows.
                "*" | "mul" if op.starts_with('w') => a.wrapping_mul(b),
                "*" | "mul" => a.saturating_mul(b),
                "quot" => a.checked_div(b).ok_or_else(zero)?,
                "rem" => a.checked_rem(b).ok_or_else(zero)?,
                "mod" if b == 0 => return Err(zero()),
                "mod" => ((a % b) + b) % b,
                "min" => a.min(b),
                "max" => a.max(b),
                "bit-and" => a & b,
                "bit-or" => a | b,
                "bit-xor" => a ^ b,
                _ => unreachable!("{op}"),
            };
            let fits = (range(to).0..=range(to).1).contains(&exact);
            match (op.starts_with("wrapping-"), op.ends_with("-overflows?")) {
                (true, _) => Ok(val(to, wrap(to, exact))),
                (_, true) => Ok(Val::Bool(!fits)),
                _ if fits => Ok(val(to, exact)),
                _ => Err("integer overflow".into()),
            }
        }
        (Number::F32(a), Number::F32(b)) => Ok(Val::Float32(match op {
            "+" => a + b,
            "-" => a - b,
            "*" => a * b,
            "/" => a / b,
            _ => pick(a.into(), b.into(), op == "max") as f32,
        })),
        (Number::F64(a), Number::F64(b)) => Ok(Val::Float64(match op {
            "+" => a + b,
            "-" => a - b,
            "*" => a * b,
            "/" => a / b,
            _ => pick(a, b, op == "max"),
        })),
        _ => unreachable!(),
    }
}

/// Whether two results are the same, where any NaN is the same as another.
fn same(a: &Result<Val, String>, b: &Result<Val, String>) -> bool {
    match (a, b) {
        (Ok(Val::Float32(a)), Ok(Val::Float32(b))) => {
            a.to_bits() == b.to_bits() || (a.is_nan() && b.is_nan())
        }
        (Ok(Val::Float64(a)), Ok(Val::Float64(b))) => {
            a.to_bits() == b.to_bits() || (a.is_nan() && b.is_nan())
        }
        _ => a == b,
    }
}

const ANY: [&str; 12] = ["+", "-", "*", "/", "min", "max", "==", "<", "<=", ">", ">=", "="];
const INTEGERS: [&str; 13] = [
    "not=",
    "quot",
    "rem",
    "mod",
    "bit-and",
    "bit-or",
    "bit-xor",
    "wrapping-add",
    "wrapping-sub",
    "wrapping-mul",
    "add-overflows?",
    "sub-overflows?",
    "mul-overflows?",
];

#[test]
fn mixed_operations() {
    // One component for each type of the first operand, at the same time.
    let count: usize = std::thread::scope(|scope| {
        let threads: Vec<_> = (NUMBERS.iter().enumerate())
            .map(|(i, a)| scope.spawn(move || mixed_operations_of(a, i as u64)))
            .collect();
        threads.into_iter().map(|thread| thread.join().unwrap()).sum()
    });
    assert!(count > 30_000, "{count}");
}

fn mixed_operations_of(a: &str, seed: u64) -> usize {
    let is_int = |ty: &str| !ty.starts_with('f');
    let mut text = String::new();
    let mut all = Vec::new();
    for b in NUMBERS {
        let ints = is_int(a) && is_int(b);
        for op in ANY.iter().chain(INTEGERS.iter().filter(|_| ints)) {
            if !can_mix(op, a, b) {
                let error = compile(&format!("(defn f [^{a} a ^{b} b] ({op} a b))")).err();
                let error = error.unwrap_or_else(|| panic!("{op} accepts {a} and {b}"));
                let is_wide = error.starts_with("error: `/` needs decimal numbers, but");
                assert!(is_wide == (*op == "/") && error.contains("can't"), "{error}");
                continue;
            }
            let name = format!("op-{}", all.len());
            writeln!(text, "(defn ^:export {name} [^{a} a ^{b} b] ({op} a b))").unwrap();
            all.push((name, *op, b));
        }
        if ints {
            for op in ["bit-shift-left", "bit-shift-right"] {
                let name = format!("op-{}", all.len());
                writeln!(text, "(defn ^:export {name} [^{a} a ^{b} b] ({op} a b))").unwrap();
                all.push((name, op, b));
            }
        }
    }
    let built = Built::new(&text);
    let mut random = Random(0x9e37_79b9_7f4a_7c15 ^ (seed + 1));
    for (name, op, b) in &all {
        for _ in 0..25 {
            let (x, y) = (random.number(a), random.number(b));
            let expected = match (*op, x, y) {
                ("bit-shift-left" | "bit-shift-right", Number::Int(x), Number::Int(y)) => {
                    match (0..a[1..].parse().unwrap()).contains(&y) {
                        true if *op == "bit-shift-left" => Ok(val(a, wrap(a, x << y))),
                        true => Ok(val(a, x >> y)),
                        false => Err("the shift amount is out of range".into()),
                    }
                }
                _ => model(op, (a, x), (b, y)),
            };
            let found = built.call(name, &[number_val(a, x), number_val(b, y)]);
            assert!(
                same(&found, &expected),
                "({op} {x:?} {y:?}) with {a} and {b}: {found:?}, not {expected:?}"
            );
        }
    }
    all.len() * 25
}

fn compile(text: &str) -> Result<Compiler, String> {
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(NoWit));
    match compiler.load_file("numbers", text) {
        Ok(_) => Ok(compiler),
        Err(e) => Err(Error::Compile(e).render(&compiler.sources, false)),
    }
}

/// Numbers become a wider type where one is expected, and nothing else.
#[test]
fn expected_types() {
    let places = |from: &str, to: &str| {
        [
            format!("(defn take [^{to} x] x) (defn ^:export f [^{from} a] (take a))"),
            format!("(defrecord R [^{to} x]) (defn ^:export f [^{from} a] (:x (->R a)))"),
            format!("(defn ^:export f ^{to} [^{from} a] a)"),
            format!("(defn ^:export f [^{from} a] (let [^{to} x a] x))"),
            format!("(defn ^:export f [^{from} a] ^{to} a)"),
            format!("(defn ^:export f [^{from} a] (let [g (fn [^{to} x] x)] (g a)))"),
        ]
    };
    let mut random = Random(7);
    for from in NUMBERS {
        for to in NUMBERS {
            let converts = common(from, to) == to;
            for text in places(from, to) {
                if !converts {
                    let error = compile(&text).err().unwrap_or_else(|| panic!("{text}"));
                    let start = format!("error: expected `{to}`, found `{from}`");
                    assert!(error.starts_with(&start), "{text}: {error}");
                    assert!(error.contains(&format!("use `({to} ...)`")), "{text}: {error}");
                    continue;
                }
                let built = Built::new(&text);
                for _ in 0..4 {
                    let a = random.number(from);
                    let found = built.call("f", &[number_val(from, a)]);
                    let expected = convert(a, to).map(|v| number_val(to, v));
                    assert!(same(&found, &expected), "{text} {a:?}: {found:?}");
                }
            }
        }
    }
    let array = "(defn take [^(Array s64) x] x) (defn f [^(Array u8) a] (take a))";
    assert!(compile(array).is_err());
}

/// The type of a function doesn't depend on the order of what is in it.
#[test]
fn inference_order() {
    let mut random = Random(99);
    let (mut accepted, mut rejected) = (0, 0);
    for _ in 0..400 {
        let known = [random.below(10), random.below(10)].map(|i| NUMBERS[i]);
        let names = ["p", "q", "r", "x", "y"];
        let mut statements = Vec::new();
        for _ in 0..2 + random.below(4) {
            let mut name = || names[random.below(names.len())];
            let (a, b, c) = (name(), name(), name());
            let (ab, ba) = (format!("{a} {b}"), format!("{b} {a}"));
            let forms = |f: &dyn Fn(&str) -> String| [f(&ab), f(&ba)];
            statements.push(match random.below(6) {
                0 => forms(&|s| format!("(+ {s})")),
                1 => forms(&|s| format!("(== {s})")),
                2 => forms(&|s| format!("(* (+ {s}) {c})")),
                3 => forms(&|s| format!("(max {s})")),
                4 => {
                    let ty = NUMBERS[random.below(10)];
                    forms(&|_| format!("(let [^{ty} t {a}] t)"))
                }
                _ => forms(&|s| format!("(/ {s})")),
            });
        }
        let mut results = Vec::new();
        for _ in 0..6 {
            for i in (1..statements.len()).rev() {
                statements.swap(i, random.below(i + 1));
            }
            let body: Vec<_> =
                statements.iter().map(|forms| forms[random.below(2)].as_str()).collect();
            let [x, y] = known;
            let text = format!("(defn f [p q r ^{x} x ^{y} y] {} 0)", body.join(" "));
            let result = compile(&text).ok().map(|compiler| {
                let id = compiler.state().defs().find(|(_, def)| def.name == "f").unwrap().0;
                compiler.state().signature(id).to_string()
            });
            results.push((result, text));
        }
        let (first, text) = &results[0];
        for (result, other) in &results {
            assert_eq!(result, first, "\n{text}\n{other}");
        }
        if first.is_some() { accepted += 1 } else { rejected += 1 }
    }
    println!("{accepted} accepted, {rejected} rejected");
    assert!(accepted > 100);
}
