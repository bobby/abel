//! What Abel has compiled for another version of Wasmtime, or for a processor that isn't there,
//! is compiled again when it is needed.

mod cases;

use abel_compiler::NoLoader;
use abel_session::Session;
use abel_session::prelude::{self, Native};
use abel_wit::Packages;
use cases::read;

/// Changes the version that native code says it is for.
fn spoil(bytes: &mut [u8]) -> usize {
    let version = b"52.0.1";
    let places: Vec<_> =
        (0..bytes.len() - version.len()).filter(|i| bytes[*i..].starts_with(version)).collect();
    places.iter().for_each(|i| bytes[i + version.len() - 1] = b'9');
    places.len()
}

#[test]
fn rejected_code_is_compiled() {
    let mut bytes = prelude::build(Native::Here).unwrap();
    assert!(spoil(&mut bytes) > 10);
    // SAFETY: Wasmtime rejects all native code in it.
    assert!(unsafe { prelude::provide(bytes.leak()) });
    let mut session = Session::new(Box::new(NoLoader), Packages::wasi()).unwrap();
    let mut eval = |text: &str| {
        let form = read(&mut session.compiler.sources, text);
        session.eval(&form).unwrap().to_string()
    };
    assert_eq!(eval("(-> [1 2] (conj 3) count)"), "3 : s64");
    assert_eq!(eval("(println \"a\")"), "() : unit");
    eval("(ns a (:require [abel.time :as t]))");
    assert_eq!(eval("(t/sleep (t/ms 1))"), "() : unit");
    let counts = prelude::counts();
    assert_eq!(counts.loaded, 0);
    assert!(counts.compiled >= 4, "{counts:?}");
}
