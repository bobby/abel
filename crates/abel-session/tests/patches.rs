//! What the compiler tells a session. The other tests of sessions apply such patches after writing
//! them to bytes and reading these.

use abel_compiler::{Compiler, NoLoader, Patch, Pending};
use abel_session::MacroHost;
use abel_syntax::read_one;
use abel_wit::Packages;

fn compiler() -> Compiler {
    let mut compiler = Compiler::new(Box::new(NoLoader), Box::new(Packages::wasi()));
    compiler.macros = Box::new(MacroHost::new().unwrap());
    compiler.keep_last = true;
    compiler
}

fn prepare(compiler: &mut Compiler, text: &str) -> Pending {
    let file = compiler.sources.add("test", text);
    let form = read_one(file, text, 0).unwrap().unwrap().0;
    compiler.prepare(|compiler| compiler.eval(&form)).unwrap_or_else(|e| panic!("{text}: {e:?}"))
}

fn commit(compiler: &mut Compiler, text: &str) -> Patch {
    let pending = prepare(compiler, text);
    let patch = pending.patch.clone();
    compiler.commit(pending);
    patch
}

/// A patch doesn't repeat what earlier ones said, so small forms have small patches.
#[test]
fn patches_say_only_what_is_new() {
    let c = &mut compiler();
    let sizes: Vec<_> = ["(+ 1 2)", "(+ 1 2)", "(def v [1 2])", "(conj v 3)", "(conj v 4)"]
        .into_iter()
        .map(|text| {
            let patch = commit(c, text);
            let size = patch.to_bytes().len();
            println!("{text}: {size} bytes, {} of them code", patch.wasm.len());
            (patch, size)
        })
        .collect();
    assert!(sizes[1].0.types.is_empty() && !sizes[2].0.types.is_empty());
    assert!(sizes[4].0.types.is_empty());
    assert!(sizes[1].1 < 1000, "{} bytes", sizes[1].1);
    assert!(sizes[4].1 < 3000, "{} bytes", sizes[4].1);

    // Which streams imports have is said when interfaces are required.
    let http = commit(c, "(ns user (:require [abel.http :as http]))");
    assert!(http.channels.is_some_and(|channels| !channels.is_empty()));
    assert!(commit(c, "(+ 1 2)").channels.is_none());
}

/// What a failed patch defined is gone, but its numbers aren't used again: tasks that go on can have
/// values of its types.
#[test]
fn numbers_of_failed_patches_stay_unused() {
    let c = &mut compiler();
    let first = commit(c, "(def x 1)");
    let macros = commit(c, "(defmacro both [a b] (ok `(do ~a ~b)))");
    assert_eq!((first.base, first.revision, macros.base), (0, 1, 1));

    let text = "(both (defrecord Item [^string name]) (def item (->Item \"a\")))";
    let pending = prepare(c, text);
    let failed = pending.patch.clone();
    c.abort(pending, &[]);
    let id = failed.types.iter().map(|(id, _)| *id).max().unwrap();
    assert!(!c.state().is_current(id));

    let again = commit(c, text);
    assert_eq!(again.base, macros.revision);
    assert!(again.revision > failed.revision && again.table >= failed.table);
    assert!(again.values[0].global > failed.values[0].global);
    assert!(again.types.iter().map(|(id, _)| *id).max().unwrap() > id);
    // Nobody has seen the types of the failed patch, so this describes all that it needs.
    assert_eq!(again.types.len(), failed.types.len());
}

#[test]
#[should_panic = "only one change can be pending"]
fn changes_wait_for_each_other() {
    let c = &mut compiler();
    let _pending = prepare(c, "(def x 1)");
    prepare(c, "(def y 1)");
}
