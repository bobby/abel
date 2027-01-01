#!/bin/sh
# Runs every check: formatting, dependency rules, lints, tests and the goals for time.
set -eu
cd "$(dirname "$0")"

cargo fmt --all --check

# The compiler must stay independent of the runtime that hosts it.
for crate in abel-syntax abel-compiler abel-wit; do
    tree=$(cargo tree --locked -p "$crate" --edges normal,build --prefix none)
    if printf '%s\n' "$tree" | grep -q '^wasmtime'; then
        echo "error: $crate must not depend on Wasmtime" >&2
        exit 1
    fi
done

# The terminal is a client of the engine like others.
if cargo tree --locked -p abel-repl --edges normal,build --prefix none | grep -q '^rustyline'; then
    echo "error: abel-repl must not depend on the terminal" >&2
    exit 1
fi

cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked --workspace
cargo bench --locked -p abel-cli
