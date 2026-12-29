//! Checks every integer operation and conversion at the boundaries of every type,
//! against the same calculation in 128 bits.

use abel_compiler::{Compiler, NoExports, NoLoader};
use abel_session::{Error, Program};
use abel_wit::{Component, World};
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
        let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(NoExports));
        fn render(c: &Compiler, e: Vec<abel_syntax::Diagnostic>) -> ! {
            panic!("{}", Error::Compile(e).render(&c.sources, false))
        }
        if let Err(e) = compiler.load_file("numbers", text) {
            render(&compiler, e)
        }
        let component = World::for_exports(compiler.state())
            .and_then(|w| w.build(&compiler))
            .unwrap_or_else(|e| render(&compiler, e));
        let program = Program::new(&component.bytes).unwrap();
        Self { compiler, component, program }
    }

    /// The result, or the message of a trap.
    fn call(&self, name: &str, args: &[Val]) -> Result<Val, String> {
        let source = Some((self.compiler.state(), &self.component.sites[..]));
        match self.program.invoke(name, args, source) {
            Ok(val) => Ok(val.unwrap()),
            Err(Error::Trap(diagnostic)) => Err(diagnostic.message),
            Err(Error::Compile(_)) => unreachable!(),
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
