# R0 findings: images

What the prototype showed, with Wasmtime 52.0.1, on 2027-01-01. Section 7 of `REPL.md` has the design.

**Decision: go on with images in R5.** A copy of a session behaves as the original does, and making
one takes less time than evaluating a small form until memory has tens of megabytes.

## What an image has

- the memory up to the end of what was handed out
- the globals that all modules of the session share
- the private globals of each module
- the modules in order, and the size of the table
- the root context (`context.get 0`)
- the types, tags and holders that the host learned from patches, for its checks of memory

The table itself isn't copied. Instantiating the modules in order fills its slots again, and later
modules replace what earlier ones put there.

## What was tested

- `copies_of_corpus_sessions_go_on`: each session of the corpus is copied after every form, and goes on
  in both. 1329 forms worked and 58 trapped, with the same results in both, and the checks of memory
  passed. After a trap, the last image still works.
- `copies_are_separate`: atoms, closures, literals and `*1` work in a copy, and changes to one aren't
  seen in the other.

## Private globals

Modules don't export them yet, so the prototype changes the modules (`expose`). There are two kinds:

- the address of each string literal
- two words of each module that `RESET` in `emit.rs` names

Without the first, nothing leaks without end and nothing is shared wrongly: the copy just makes its
literals once more, as blocks that stay. That would still add up with each undo, so the emitter should
export them for sessions. `copies_are_separate` fails if they are left out.

## How long it takes

Best of 20, release build, on an M3 Pro under heavy load from other work.

| Session | Make | Restore |
|---|---|---|
| 1 module | under 0.001 ms | 0.011 ms |
| 10 modules | 0.002 ms | 0.022 ms |
| 100 modules | 0.022 ms | 0.129 ms |
| 1000 modules | 0.201 ms | 1.457 ms |
| 1.23 MB of memory | 0.017 ms | 0.080 ms |
| 13.5 MB | 0.251 ms | 0.778 ms |
| 61 MB | 1.203 ms | 3.663 ms |

So the first limit for an image before each form can be 16 MB and not 4 MB. Memory for the images that
are kept matters more than time.

## What was not tested

- sessions with components, open streams or waiting tasks
- images after a patch that failed halfway
