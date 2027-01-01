# Milestone 0 findings

What the prototypes showed, with Wasmtime 52.0.1 and the 0.258 `wasm-tools` crates,
on 2026-12-29. `DESIGN.md` has the resulting design; this file has the evidence.

| Question | Answer | Evidence |
|---|---|---|
| Can session modules share memory and a table, and be redefined? | Yes | `tests/session.rs` |
| Does a session survive traps, stack overflow and interrupts? | Yes, if components are in a separate store | `tests/session.rs`, `tests/wasmtime_facts.rs` |
| Can the REPL call any WIT function? | Yes, through a generated forwarder | `tests/bridge.rs`, `tests/wasi.rs` |
| Can it use streams of types unknown when the host was compiled? | Yes, through a generated stream component | `tests/bridge.rs` |
| Does one core module behave the same in the REPL and as a component? | Yes, for the cases tested | `tests/bridge.rs` |
| Can compiled state machines be cancelled without leaks? | Yes, at each of five suspension points | `tests/cancel.rs` |
| Can a session start from precompiled code in under 100 ms? | Yes, in about 10 ms once warm | Section "Startup" |

## Sessions

- A slot in the shared table can be replaced while existing callers keep using it. A
  call with the wrong signature traps instead of misbehaving.
- After any trap or interrupt, Wasmtime refuses to run anything in a store that
  contains components, even if the trap was in unrelated core code. Session code
  therefore has its own store. A trap in a component means rebuilding only the
  component store: session memory survives, open streams and calls do not.
- Once an async host function is linked, which includes all of WASI 0.3, the store
  accepts only async calls, and its event loop can't be entered again from a host
  function. The session alternates between running guest code and running the
  component store's event loop.

## Bridge

- Wasmtime can't call a host function re-exported by a component, so each imported
  interface needs a component containing real code that forwards the call.
- The host API reads and writes a stream only with an element type known when the host
  is compiled. A generated component does it instead, exchanging `list<T>` values.
  This works for any `T`, because a list and a stream buffer have the same layout.
  Only the element's size and alignment are needed.
- Forwarders for all 21 interfaces of the WASI 0.3.1 `wasi:cli/imports` world can be
  generated. The test reads a file through them, which involves async calls, resources and a
  stream passed between components.
- A forwarder must drop each borrowed handle it receives before it returns.
- The host can't cancel a component call it has started: dropping the future leaves
  the call running. Cancelling from the REPL has to go through the forwarder, since a
  guest can cancel its subtasks. M0 did not prototype this; M4.4 does it with a generated
  caller (`crates/abel-session/src/caller.rs`).

## State machines

- A handle must leave its waitable set before it can be cancelled synchronously;
  otherwise the cancellation traps.
- A cancelled call may already have returned. Its result, which may contain handles,
  must then be released.
- An instance can't read a stream that it is also writing unless the elements are
  numbers. Streams used inside one component need an implementation in Abel.
- The checks do detect leaks: removing one release from the cancellation path fails
  the test, both for a frame and for a waitable set.

## Startup

Measured on an M3 Pro under heavy load from other work, so these are pessimistic.
The library is synthetic: 4,000 functions, 470 KB of Wasm, 4 MB of native code. The program that
measured this is no longer here, because `crates/abel-session/src/prelude.rs` does the same with the
real library, and `cargo bench -p abel-cli` measures it. Commit `6243963` has the program.

| Step | Warm | First run of a new binary |
|---|---|---|
| Create engine | 0.1–0.2 ms | 0.6–0.9 ms |
| Load library | 1.2–5 ms | 4–6 ms |
| Instantiate | under 0.1 ms | 0.1–0.2 ms |
| Compile and run a first form | 1–11 ms | 3 ms |
| Whole process | 9–18 ms | 460–540 ms |

- The first run's extra time is spent before `main`. The likely cause is macOS
  checking the new 20 MB executable, but this was not confirmed.
- Native code from another engine configuration or operating system, code needing a
  processor feature the machine lacks, or a damaged file is rejected with an error.
  Compiling the embedded Wasm instead took 125–180 ms.
- Building for a named target uses no optional processor features, so the same binary
  works on older machines.
- Generating and compiling the WASI forwarders takes 200–900 ms, which is too slow for
  startup. Loading them precompiled takes 2 ms and instantiating them 1–4 ms.

These times leave out type checking and reading Abel's own metadata.

## Not covered

- Futures, streams without a payload, cancelling a stream from the REPL, and
  `error-context`.
- Borrowed handles inside lists or records; only direct parameters are released.
- Resources passed to session code. The WASI test calls forwarders from Rust.
- Throughput. The bridge converts streams one element at a time, which will be slow
  for large `stream<u8>` transfers.
