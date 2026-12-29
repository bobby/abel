# Abel

A small, statically typed Lisp that compiles to WASI 0.3 components. So far it has
numbers, characters, booleans and functions; [DESIGN.md](DESIGN.md) describes where it
is going.

## Use

```clojure
; fact.abel
(defn ^:export fact [n]
  (if (<= n 1) 1 (* n (fact (dec n)))))
```

```sh
cargo install --path crates/abel-cli
abel run fact.abel --invoke 'fact(20)'   # 2432902008176640000
abel build fact.abel                     # writes the component fact.wasm
abel check fact.abel                     # only reports errors
abel repl                                # evaluates forms as you type them
```

[examples/math](examples/math) is a project that implements a WIT world. In its
directory, the same commands work without a file name.

## Development

Abel needs Rust 1.99 or later. Run every check with:

```sh
./check.sh
```

`tests/corpus` holds language tests, each of which runs both in a session and as a
component. `tests/diagnostics` holds expected error messages; accept changes to them
with `UPDATE_EXPECTED=1 cargo test -p abel-session --test diagnostics`.

Work is tracked as git issues. List them with `git issue ls`.
