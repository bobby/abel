# R0 findings: adapters

What the prototype showed, with Wasmtime 52.0.1, on 2027-01-01. Section 10 of `REPL.md` has the design.

**Decision: replace the bridge by adapters.** All conditions of section 10.5 hold.

| Condition | Result | Evidence |
|---|---|---|
| Values come back as through a built component | Yes: 120 functions of random types, 25 calls each, half of them async | `values_are_those_of_a_component` |
| Small calls take at most as long as now | The same within noise | below |
| Bytes in streams are three times as fast as 30 MB/s | 900 to 1600 MB/s, without a session around it | below |
| Two calls, one cancelled, leave nothing | Yes | `cancelled_calls_leave_nothing` |
| The host can read the adapter while calls are open | Yes | the same test |
| It isn't longer | About 455 lines for about 970 | below |

The tests compile `bridge.rs`, `caller.rs`, `asm.rs` and `join.rs` of `abel-session` as they are, so
"now" is the real code.

## How a call works

The host copies the core values of the arguments and all blocks that they refer to into one list, with
the places of the addresses at its end. The adapter adds the address of the list to each, and calls the
function. Its answer is an address, and how large its memory is. The host copies the result from a view
of that memory.

A layout has only three cases: nothing to change, a block, and cases with parts. Flat values are laid
out like memory, with eight bytes for each. So one walk serves both directions, memory and flat values.

## What differs from the first design

- **There is no `done`.** A call of its own for giving up a result took 16 µs, as long as a small call,
  because most of that is the way into the store. Each call says instead how many results were copied
  since the last one. If nothing else is open, the adapter then moves the arguments to the start of its
  memory.
- **Each function has its own export**, all of one type, instead of one export with a number.
- **Handles are copied like other numbers.** One adapter has the streams and resources of the session,
  so nothing is handed over or dropped after a borrow. That makes `Dropper` and `Borrowed` in
  `caller.rs` unnecessary, as well as `adopt` and `release` in `flow.rs`.
- The answer has the size of memory in its upper half, so the host knows when its view is too short.

## Time

Best of 40 rounds that alternate, release build, on an M3 Pro under heavy load from other work. Typical
of three runs:

| Call | Now | Adapter |
|---|---|---|
| two numbers | 14.6 µs | 14.4 µs |
| a short string | 15.2 µs | 15.3 µs |
| 1000 records with a string | 533 µs | 102 µs |
| 2000 numbers | 76 µs | 23 µs |
| two numbers, async | 17.1 µs | 17.0 µs |
| a short string, async | 17.3 µs | 17.0 µs |
| 1000 records, async | 603 µs | 107 µs |

Streams passed 64 KB at a time at 900 to 1600 MB/s, into a component and back. That leaves out the
session's own code. On the same machine and under the same load, the test `throughput` of a whole
session gave 3.4 to 4.6 MB/s, not the 30 MB/s of M4.11. So the gain in a session is still to be measured.

## Length

Lines without blank ones, comments and tests:

| Now | | Adapter | |
|---|---|---|---|
| `bridge.rs` | 507 | `copy.rs` | about 200 |
| changed part of `caller.rs` | 466 | `adapter.rs` without streams | about 255 |

`flow.rs` isn't counted on either side. What is listed below will add to the right side.

## What is left for the real one

- **Numbers of an earlier instance.** After components were started again, a session can still have
  handles of the old ones. Their numbers must not mean new ones, so the walk needs a fourth case that
  translates handles. Dropping what a call never took needs it too.
- **A call that is cancelled before it starts.** The adapter reports it, but no test got there.
- **Functions of the host.** An adapter imports all that it may call, and starting one fails if the host
  lacks something. Now each import of the host has its own component for that reason. With several
  adapters, a handle must cross from one to another.
- **Memory while a call stays open.** It is free again only when nothing is open, as now. Reads of
  streams already avoid that in `flow.rs`, and the prototype doesn't.
- Futures, and functions that belong to a world.
- `allocate` in `caller.rs` should align to eight bytes. The prototype passes `list<u64>` instead, which
  copies once more.

## For when Wasmtime changes

`a_list_stays_a_view_of_memory` checks what the documentation doesn't promise: a `WasmList<u8>` still
sees the memory after it has grown, with its old length.
