# REPL design: sessions as event logs

Status: in progress, 2027-01-01. Section 12 says which steps are done. What is built is described in
sections 7 and 8 of [DESIGN.md](DESIGN.md).

## 1. Summary

A session becomes a **log of events**. Each form that is evaluated is compiled to a **patch**, which
the log records with what came of it. Everything else follows from the log:

```
 terminal   editors   MCP   nREPL          frontends: text and protocols, no Abel semantics
     └─────────┴───┬───┴──────┘
                   ▼ requests            ▲ events, from any position
             ┌───────────┐
             │  engine   │──── appends ───▶  log
             └─────┬─────┘                    │
         ┌─────────┴────────┐                 ├──▶ live session   what runs now
         ▼                  ▼                 ├──▶ shadow         the component it would build
     compiler ── patch ─▶ runtime             ├──▶ transcript, history
                            │                 └──▶ images, forks, undo
                            ▼
                   adapters ─▶ components, WASI
```

There are five parts, each useful without the later ones:

1. **The patch** is all that the compiler gives to a running session. They no longer share `State`.
2. **The engine** has the only read-evaluate loop. Frontends send requests and receive events.
3. **The log** makes history, forks and undo possible.
4. **The shadow** is the component that the session would build, kept current in the background.
5. **Adapters** let Wasmtime apply the canonical ABI, in place of code that converted each value.

## 2. Goals

- A new frontend, such as MCP or nREPL, needs no change in the compiler, the runtime or the engine.
- A client that loses its connection can go on where it was.
- The prompt can say that code works in the session but doesn't build, soon after it is typed.
- A session can be forked, and a form can be undone with what it did to memory.
- There is less code that imitates Wasmtime, and what is left knows less about values.
- A small form stays as fast as it is now: 0.5 ms for `(+ 1 2)`, and 15 ms to the prompt.

### Non-goals

- **Self-hosting.** It stays a non-goal. The compiler and the runtime are written in Rust.
- **Undoing effects.** A file that was written stays written.
- **Merging forks.** One of them can become the session. Their values are never combined.
- **Patching programs in production.** Patches would allow it, but who may do that, and what happens
  to open requests, needs a design of its own.
- **A session on several threads.** It still does one thing at a time.

## 3. What is there now

| Concern | Where | Problem |
|---|---|---|
| Reading and evaluating forms | `evaluate` in `abel-cli/src/repl.rs`, `eval` in `listen.rs` | Two loops. A third protocol would bring a third |
| Compiling | `Compiler::eval`, which returns a `Unit` | A `Unit` refers to definitions in `State`, so it means nothing without that |
| Emitting | `Session::execute` calls `emit::session` | The runtime drives a part of the compiler |
| Values, leaks, traps | `value.rs`, `heap.rs`, `trap.rs` | They read layouts, names and spans from `State` |
| Undoing a form that failed | `Session::run` with `Compiler::save` and `restore` | Compiles the old functions again |
| Calling imports | `bridge.rs`, `caller.rs`, `calls.rs`, `flow.rs` | A second implementation of the canonical ABI. It went in R7 |

That was before R1, which changed emitting, undoing, and what values, leaks and traps need, and before
R2, which made one loop of the two.

These properties must stay:

- One memory and one table for a session. Nothing is evaluated again, so effects happen once.
- Two Wasmtime stores, so that a trap at the prompt doesn't end the components.
- Redefinition through table slots whose signature never changes.
- A form that fails leaves definitions as they were and memory without leaks.
- Tasks go on while the prompt waits.

## 4. The patch

A patch is **data**: it can be stored, sent and compared. It has everything that a runtime needs to
apply one change, given the patches before it. It is `Patch` in `abel-compiler/src/patch.rs`:

| Field | What it says |
|---|---|
| `base`, `revision` | The patch before this one, and its own number. Applying it to any other state is an error |
| `wasm` | The module to add, if any code is new |
| `library` | Modules compiled with the library that it needs |
| `table`, `functions` | How large the table must be, and which slots the module fills |
| `values`, `replaced` | The globals that it computes, and those whose old values must be dropped |
| `steps`, `old`, `run` | What to run: initializers in turn, then an expression or nothing, then dropping old values |
| `types` | The shapes of types that no earlier patch described |
| `channels` | Which imports have which streams and futures, if that changed |
| `details` | For traps and repairs: sites, tags, holders and restores |

What changed for people (what is defined, what broke and why, warnings) is still in the `Unit` that
the compiler keeps next to the patch. The log (section 6) has the text of each change instead.

### 4.1 Who needs what

| Used now | By | Afterwards |
|---|---|---|
| Flat forms, layouts, which types are counted | Globals, `heap.rs`, reading values | `types` |
| Resources, links of lists, the type of bindings | `heap.rs` | A role of each type in `types` |
| Replacements of imports | Repairs after a trap | Marked in `values` |
| Names of fields and cases, aliases of the namespace | Printing | Not in the runtime: see below |
| Spans, names of functions, whether a file is the library's | `trap.rs` | The runtime reports a site. The engine explains it |
| Tests, the HTTP handler | `test.rs`, `serve.rs` | Questions to the compiler, asked by the engine |

**Reading and printing are separated.** How a constructor is written depends on the aliases of the
current namespace, which is none of the runtime's business. The runtime reads a value into a neutral
tree of type numbers, case numbers and scalars, with today's limit on its size. The engine writes that
as text with the compiler's names. An editor or an agent can later get the tree instead of text.

### 4.2 Commit and abort

The compiler is ahead of the runtime while a patch is applied, so they must agree at the end:

1. `compiler.prepare(change)` gives a pending change with its patch. Any error ends it here, and
   nothing has changed.
2. `runtime.apply(&patch)` adds the module and runs it.
3. If that works, `compiler.commit(pending)`. If not, `compiler.abort(pending, &kept)`.

Only one change can be pending. Some details matter:

- **Old functions come back without compiling.** Before the runtime fills slots, it keeps the
  references that are in them, and puts them back if the form fails.
- **Old values are dropped last.** An expression that comes after a definition in the same form can
  still fail, and then the old value must be there.
- **The library's values stay,** even if the form that used them first failed, because tasks can use
  them. `kept` tells the compiler which.

Slots, globals and types of a failed patch aren't used again. That wastes a few words and means that
a number always stands for the same thing, in a log and for tasks that go on after the failure.

### 4.3 Emission

Emission moves from `Session::execute` into `prepare`, so the table's next free slot is the compiler's
to know. `abel-compiler` still doesn't depend on Wasmtime, and reaches macros through its trait.
The `session` checks in the emitter (issue `b045bf9`) can be gathered before or after this. The
steps that `load` and `eval_expanded` share (issue `11e63d9`) both end in a patch.

`Session` stays as a facade of a compiler and a runtime, for `abel test` and for programs that use
the crate.

## 5. The engine

The engine owns the compiler, the runtime and the log, on one thread. It takes one request at a time,
and lets tasks go on between them. R2 built it in `abel-repl`, and R3 added the log.

**The goal is one interface for all uses:** the prompt, piped input, editors, `abel test` and later
frontends. One part is still missing: `abel test` uses `Session`.

### 5.1 Requests

| Request | Does |
|---|---|
| `eval` | Evaluates the forms of a text. The client chooses whether to go on after one fails |
| `load` | Loads a file, also again |
| `type`, `describe`, `complete`, `source`, `memory` | Questions. They change nothing and aren't in the log |
| `interrupt` | Stops an evaluation of the same client. It doesn't wait for its turn |
| `cancel` | Cancels tasks |
| `fork`, `switch`, `undo` | See section 7 |
| `build` | What the shadow says now, or a component |

A request has the client, an id that the client chose, and optionally a namespace and a place in a
file. It can also have an `expected` revision. If the session is at another one, the request is
refused. So an agent can't change code that somebody else changed since it looked.

Commands such as `:repl/help` belong to the terminal, which turns those that aren't only about the
terminal into requests.

### 5.2 Clients

A client has a namespace and a queue of events. `*1` stays one value for the session.

- All clients that subscribe see all events, and a frontend chooses what to show. Output of an evaluation has the
  id of its request, and that of a task has none.
- `subscribe(after)` gives the events after a position, first old ones and then new ones. A client that
  reconnects passes the last position that it saw.
- A queue has a limit. A client that is too slow is disconnected, and can come back with its position.
  It never holds up the session. What it was evaluating is stopped, because nobody else could do that.

### 5.3 Frontends

A frontend translates. It never reads a form, prints a value or touches `State`.

| Frontend | Transport | State |
|---|---|---|
| Terminal | rustyline, in this process | Moves to the engine first |
| Editors | JSON lines over TCP, protocol 1 of `docs/editors.md` | Moves with it, without a change that clients can see |
| MCP | stdio; HTTP perhaps later | The first new one |
| nREPL | bencode over a socket | Possible. Not planned until somebody needs it |
| `--serve` | HTTP | Not a frontend: requests are work for the session's tasks. It stays as it is |

**MCP.** `abel mcp` starts a session for the project, or uses a running one through `.abel-repl`.
Its tools are `eval`, `load`, `type`, `describe`, `complete`, `build`, `fork`, `undo`, `branches` and
`close`. Results have a limit on their size and say when something is left out. If an agent uses a
person's session, it works in a fork unless it is told otherwise. MCP 2026-07-28 wants all that lasts
between calls to be named in each, so a call names its branch, and there is no `switch`. Section 8.7 of
DESIGN.md has the details.

**nREPL.** DESIGN.md rejected it as *the* protocol, and the reasons hold: its clients evaluate
Clojure to find out more, and it has no place for types or errors with several places. As one adapter
of several it costs the others nothing. `clone`, `close`, `describe`, `eval`, `load-file`,
`interrupt`, `completions` and `lookup` map to requests. `clone` makes another client of the same
session, not a fork, because that is what its clients expect. Middleware isn't supported.

### 5.4 Access

Whoever can evaluate code has the rights of the session. So for every frontend:

- It listens on this computer only, unless an address is given.
- A connection over TCP needs the token. nREPL has no place for one, so it would use a Unix socket
  that only the user can open, and TCP only with a flag that says what that means.
- HTTP checks `Origin` and needs the token, because web pages can reach local ports.
- `--http`, `--net` and the directories are granted to the session, when it starts. No client can
  widen them.

## 6. The log

### 6.1 Events

Requests are what somebody wants. Events are what happened. Only events are in the log.

| Event | Has |
|---|---|
| `started` | Version of Abel, revision, grants |
| `submitted` | Client, request, namespace, place, text of the form or file |
| `read` | A file that something needs, with its text |
| `rejected` | Diagnostics. Nothing changed |
| `prepared` | The patch, by its hash |
| `evaluated` | The value as text, its type, or what was defined; what broke |
| `failed` | The trap, or that it was interrupted. Definitions are as before |
| `wrote` | Text for `out` or `err`, and for which request |
| `task-failed`, `tasks-cancelled` | The diagnostic |
| `components-restarted` | The import that failed, and how many streams, futures and resources are lost |
| `log-failed` | Why nothing more is written to files |
| `imaged` | An image, by its hash |
| `forked`, `switched` | From which position, and to which branch |
| `built` | What the shadow found, for which revision |

The names of events in the code differ a little. R3 built all down to `log-failed`, except for
`components-restarted`, which came in R7.

Each has a position, a time and, from R5, a branch. `submitted` is written before anything is compiled, and
`prepared` before anything runs. If the process dies in between, the log shows a form whose end isn't
known. **It is never evaluated again by itself,** because it may have had effects.

`load` is one change, as now. The log keeps the texts of the files that it read, since they will be
different later.

### 6.2 Where it is

In memory by default, with a limit: old output is dropped first, then the oldest events. Patches are only
kept in files. `abel repl --log` also writes it to `.abel/sessions/<id>/`:

- `log.jsonl`, one event per line, only ever appended to
- `blobs/<hash>` for patches and images

The source text is the truth, and patches are a cache: they are only used by the same version of Abel
and are otherwise made again. That works because compiling the same text twice gives the same bytes.

A log has what was typed and printed, and an image has all of memory, which can include passwords and
customers' data. So writing is off unless it is asked for, only the user can read the files, and
`.abel/` has a `.gitignore` for itself. There is no promise that secrets are found and removed.

### 6.3 Projections

| Projection | Made from | Can be rebuilt |
|---|---|---|
| Compiler state | Texts of changes that were committed | Yes |
| Live session | Patches, and values in memory | Only from an image, or by replaying with a journal |
| Shadow | Texts of changes that were committed | Yes |
| Transcript, history of a name, what broke when | Events | Yes |

The second line is the honest limit. Patches say which code there is, not what an atom holds after an
HTTP request. Sections 7 and 9 are about that.

## 7. Images, forks and undo

Built in R5, and described in section 8.1 of DESIGN.md. Images aren't written to files yet.

### 7.1 Images

An image is enough to make a runtime that goes on from a position:

- the memory, up to the end of what was handed out
- all globals of the session
- the **private globals of each module**. String literals keep their addresses there. They aren't
  exported now, and a copy that lacked them would make its literals again, as blocks that stay. So
  session modules must export them
- the modules in order and the size of the table. Instantiating them in order fills its slots again
- the root context, and what the host learned from patches for its checks of memory
- the current namespace, `*1` and the compiler's revision

Restoring makes a new store, instantiates the modules of the log in order without running their
initializers, and then writes memory and globals. `init` is an export of a session's module and not
its start function, so instantiating has no effects on values. Modules are compiled once and shared
between forks.

**Streams, resources and calls can't be in an image.** Their other ends are in components. In a fork,
using one is an error that says why. After an undo, the components go along, so what is still there can
be used. Tasks are cancelled in both, while nothing that they do reaches the outside. They can't just be
forgotten, because values have their numbers. The answer to a fork or an undo says how many tasks and
handles are missing.

### 7.2 When images are made

Before each form while memory is small, and otherwise so that it takes at most a twentieth of the
time. The prototype in `prototypes/images` took 0.25 ms to make an image of 13.5 MB and 0.8 ms to
restore it, so the limit for small memory is 16 MB. How many images are kept is limited by their size.
None is made while code runs.

### 7.3 Forks

A fork is a branch of the log with a runtime of its own, and starts from the image nearest to where it
was asked for. It has its own tasks and components, with the same grants. Forks live in one process
and take turns, so a fork that runs forever must be interrupted like any other form.

`switch` makes a branch the one that new requests use. It moves all clients of the branch that was
current, and tells them. A client that forks to try something alone moves only itself. The others stay
until they are closed.

Between requests, only tasks of the branch that the session's owner uses go on. Any other is
**paused**: its tasks don't run, so a form that was undone has no further effects. They go on if
somebody switches back, but the other end of a connection may have given up by then.

### 7.4 Undo

`:repl/undo` goes back to before the last form or load, whoever sent it and also if it was only an
expression: definitions, atoms and everything else in memory. It
is a fork from the image before that form and a switch to it, so the undone branch is still there and
undo can itself be undone. It says what it can't take back:

```
Undone: (reset! orders [])
Files, requests, output and what components did stay as they are.
This is branch 2 now. `:repl/switch 1` goes back.
Left out, since tasks can't go back: 2 tasks.
Used or closed since then, and so gone: 1 stream or resource.
```

The running components and their open handles go along, so that undoing a typo doesn't close a
connection. The branch that was left starts its own again if somebody goes back to it. Section 8.1 of
DESIGN.md has the details.

If there is no image from just before the form, it says so and offers the nearest. It never evaluates
forms again to get closer.

## 8. The shadow component

Built in R4, and described in section 8.1 of DESIGN.md. After each change that is committed, a worker
builds what `abel build` would make of the definitions that the session has now. If there are newer
changes, it skips to the last one.

At a terminal, it says by itself only what is new and works there but not in a file:

```
user=> (def started (time/now))
; started : Instant
warning: this works here, but not in a file: the value of `started` can't use an import
```

`:repl/build` shows problems or the size, and the definitions that no file has or that differ.

- It is a **second state that is managed independently**. It can't slow the prompt or break the
  session, and it has no values: a component starts with fresh atoms.
- **It compiles text, not a copy of `State`.** The first design used a copy. But the rules for files, such
  as the one above and the order of values, are checked when a file is loaded and not when a component is
  built, so they would have had to become a check of their own. Since the log has the text of each form,
  the worker can write the files that would have them, and load those. Compiling everything again takes 20
  ms for a small program and 180 ms for `examples/shop`, next to the prompt.
- A session outside of a project has no world. Then a component has what is exported, and if nothing
  is, the shadow only checks that the definitions could be in files.
- Definitions in test namespaces aren't checked, because `abel build` doesn't build these.
- It tells nothing by itself when input isn't a terminal. `abel test` has none.

`:repl/compare form` evaluates an expression both ways: in a fresh fork of definitions without the
session's values, and in a component built with it as an export. It shows both results if they
differ. It is explicit, because it can have effects twice. It shares its way of calling a component
with `abel test --component` (issue `fb2c642`). It isn't a part of R4, and has issue `ed5df78`.

## 9. Journal and replay

To rebuild values without an image, or to reproduce a bug elsewhere, a session can also record what
came from outside. `--log=effects` adds:

- what each call of an import did: its results, the blocks that it allocated and what it wrote to
  memory. That includes reads of streams, input, clocks and random values
- which call ended next, each time that the session's code waited
- what the host decided because of its components, such as which tasks lost what they waited for
- undo, forks and switches between branches
- the project's WIT and components, so that the log is enough

This is recorded where the session's core module ends, and not for each kind of import. So streams,
resources, requests and a server needed nothing of their own: there, all of these are numbers.

**Replay** (`abel replay`) compiles the same texts and runs them with a host that answers from the
journal and touches nothing. Session code runs on one thread, so with the same answers in the same order
it does the same. It compares the code of each patch and each result. At a terminal, a prompt with the
values of then follows, where imports fail. Exceptions:

- **Interrupts** come between any two instructions. What memory and globals have is recorded after each,
  and replay goes on from that. The same is done when the stack is full.
- **A macro that was interrupted** isn't expanded again. It had changed nothing.
- **A process that was killed** leaves a log that ends anywhere. The form that ran isn't done again, and
  tasks stop where the log does.
- **Bits of NaN** can differ between processors. Replay on another computer compares text, and the
  configuration can make them canonical if this turns out to matter.
- **If replay asks for a call that the journal doesn't have next,** it stops and shows both. It never
  falls back to the real one.

A log has everything as it was, also passwords, since leaving something out would change what the
session does. So it is only written if it is asked for, and the first line that is shown says so.

## 10. Adapters

### 10.1 The idea, and what is wrong with its first form

The bridge, which was there before R7, read each argument from session memory into a `Val`, and
Wasmtime then wrote it into the memory of a component. The first idea was a generated component whose
memory has everything at the same addresses as the session's, so that Wasmtime could lift it from
there.

That doesn't work as such:

- The host can **read** a component's memory, but not write to it. Wasmtime gives out no `Memory` for a
  component: `debug_memory` needs `guest_debug`, which slows all code. But `WasmList<u8>` borrows from
  the memory that a list is in, and an adapter can return a list that covers all of its memory. Bytes
  get in only as arguments.
- Results can't be put at addresses that the session's allocator chose. Wasmtime calls `realloc` in a
  state in which it may not call imports, so it can't ask the session.
- One physical memory behind both is possible with a custom `MemoryCreator`, but that is unsafe, and
  two allocators would share it.

But the same addresses aren't needed. Pointers can be **moved** while bytes are copied.

### 10.2 One copy that moves pointers

The host gets a single operation that knows layouts but not values: copy a value from one memory to
another, and correct the pointers in it. An adapter's functions all have one type if they are async,
and another if not:

```wit
interface adapter {
  /// `passed` has the core values of the arguments, as the session's code passed them, then all
  /// blocks that they refer to, and then the places of addresses in all that: `count` of them, from
  /// `addresses` on. Of the results that were copied since the last call, `freed` blocks are in the
  /// arena with the address `freed-at`.
  call0: async func(ticket: u32, passed: list<u8>, addresses: u32, count: u32, freed-at: u32, freed: u32) -> u64;
  call1: func(passed: list<u8>, addresses: u32, count: u32, freed-at: u32, freed: u32) -> u64;
  /// All of the adapter's memory, which the host reads without copying it.
  memory: func(freed-at: u32, freed: u32) -> list<u8>;
}
```

1. The host walks the arguments in session memory, and copies their blocks into `passed`.
2. The adapter adds the address at which `passed` arrived to each pointer, and calls the real import.
   **Wasmtime lifts and lowers**, and checks strings, characters and cases as it does for any component.
3. The result is in the adapter's memory. The answer is its address, with the size of memory in the
   upper half. The host walks it there, through the list that `memory` returned, with the same
   operation in the other direction. It allocates each block in the session with its tag.
4. The next call says that the result was copied, and the adapter can use its memory again. A call just
   for that would take as long as a small call itself: 16 µs, most of them for
   the way into the store.

A test with Wasmtime 52.0.1 showed that such a list stays a view: it sees later writes, also after
memory has grown, but keeps its old length, so the host asks for it again then. Results are therefore
copied once. The documentation doesn't promise this, so a test must watch it when the version changes.

What this changes:

- `Val` is gone from calls. With one type for all adapters, the host can use typed functions.
- Only layouts and one walk stay. The conversion of every kind of value in each direction goes.
- An adapter cancels calls as the component did that `caller.rs` generated.
- A chunk of a stream is a copy of the same kind, so bytes no longer become one `Val` each.

### 10.3 Resources and streams

The adapter itself has the session's resources and its ends of streams. So a handle is a number that is
copied like any other, and nothing has to be handed over. A function that borrows a resource gets it
from the adapter directly, so nothing must be dropped after the call either. The prototype showed
this for resources and for streams of bytes.

A handle still means nothing in another adapter, and none after the components were started again. So
the walk translates handles between the session's numbers and the adapter's.

### 10.4 What a failure costs

A session's memory outlives its components. At first any error in a component started all of them again,
which ended all calls, streams and resources. Now each group of connected components has its own store,
and only a real trap ends one (DESIGN.md, section 8.3). An import that nothing implements costs nothing,
and neither does an interrupt while components wait.

The event `components-restarted` is only there if the session's values refer to something that is lost.
The prompt then shows, for example:

    note: components were started again for `shop:db/orders`; 1 stream and 2 resources are lost

An undo costs nothing either, since the components go along (7.4).

This is also the answer to making **a new component for each form**. Components share no memory, so each
would need a copy of all values, and atoms and closures would stop being the same. Forms stay core
modules in one memory. The component that grows with each form is the shadow.

### 10.5 What the prototype showed

It passed strings, nested lists, variants and results through sync and async calls, next to the code of
that time. **The bridge was replaced in R7**, because all conditions held:

- Random values come back the same as through a built component.
- A call with small arguments takes as long as before, and one with 1000 records a fifth of that.
- Bytes in streams pass at 900 MB/s or more, without the session's own code. The condition was 90.
- Two async calls at a time, one of them cancelled, leave nothing in any memory.
- The host can read the adapter's memory while other calls are open.

The prototype is gone, because the real one is in `abel-session`: see the history for its findings.

### 10.6 What R7 found

| In a session | Before | Now |
|---|---|---|
| A small call | 13.5 µs | 13.5 µs |
| The same, async | 16.6 µs | 16.6 µs |
| 1000 records in and out | 652 µs | 208 µs |
| Streams of bytes | 28 MB/s | 1.2 GB/s |
| The first call of a component | 6.5 ms | 7.9 ms |

- The first call takes longer because all functions of a group are compiled at once.
- **There isn't less code.** It was about 3000 lines without tests, and is 3500. What handled values is
  half as long, as the prototype said, but separate stores and what is lost with them are new.
- An interrupt raises Wasmtime's epoch, which stops whatever runs next, even if it would be done at
  once. So components get 100 ms to end by themselves.
- The adapter has several arenas, and counts the blocks in each. So a call that stays open for long
  doesn't keep the memory of others.

## 11. Interfaces

Inside `abel`, these are Rust types and traits. The WIT below says the same, for two reasons: it keeps
the boundary made of data, and a frontend could become a component, perhaps written in Abel. It is
published only for the engine, and only once something outside uses it. The runtime can't be a
component, because a component can't instantiate modules.

```wit
package abel:repl@0.1.0;

interface types {
  type revision = u64;
  type position = u64;
  type branch = u32;

  record place { file: string, line: u32, column: u32 }
  enum severity { error, warning, note }
  record diagnostic {
    severity: severity,
    message: string,
    places: list<tuple<place, string>>,
    notes: list<string>,
    rendered: string,
  }
}

interface compiler {
  use types.{revision, place, diagnostic};

  variant change {
    form(string),
    load(tuple<string, string>),
    require(string),
  }
  record request { namespace: string, at: option<place>, change: change }
  /// `details` has the other parts of section 4 in an encoding with a version.
  record patch {
    base: revision,
    revision: revision,
    wasm: option<list<u8>>,
    details: list<u8>,
  }

  resource pending {
    patch: func() -> patch;
    commit: static func(this: pending);
    /// `kept` are values of the library that stay.
    abort: static func(this: pending, kept: list<u32>);
  }
  prepare: func(request: request) -> result<pending, list<diagnostic>>;
}

interface engine {
  use types.{revision, position, branch, place, diagnostic};

  enum output { out, err }
  record evaluation {
    text: string,
    namespace: option<string>,
    at: option<place>,
    expected: option<revision>,
  }
  record definition { name: string, shown-type: string }
  variant outcome {
    value(tuple<string, string>),
    defined(definition),
    namespace(string),
  }
  variant event {
    submitted(string),
    rejected(list<diagnostic>),
    evaluated(outcome),
    broken(tuple<string, list<diagnostic>>),
    failed(diagnostic),
    wrote(tuple<output, string>),
    task-failed(diagnostic),
    components-restarted(string),
    built(result<u64, list<diagnostic>>),
    switched(branch),
  }
  record entry {
    position: position,
    branch: branch,
    /// The client and its id for the request, unless no request caused this.
    cause: option<tuple<u32, string>>,
    event: event,
  }
  variant refusal { stale(revision), unknown-namespace(string), closed, other(string) }

  resource client {
    constructor(name: string);
    subscribe: func(after: option<position>) -> stream<entry>;
    /// Returns once all forms are done. What they did is in the events.
    eval: async func(id: string, what: evaluation) -> result<revision, refusal>;
    load: async func(id: string, file: string, text: string) -> result<revision, refusal>;
    interrupt: func(id: string);
    fork: async func(at: option<position>) -> result<branch, refusal>;
    switch: async func(to: branch) -> result<revision, refusal>;
    undo: async func() -> result<revision, refusal>;
  }
}
```

### Crates

| Crate | Change |
|---|---|
| `abel-compiler` | `Patch`, `prepare`, and emission for sessions. Still no Wasmtime |
| `abel-session` | The runtime, images and adapters. `Session` as a facade |
| `abel-repl` (new) | The engine, the log, the shadow |
| `abel-cli` | Frontends, and starting them |

## 12. Steps

Each can be merged by itself and leaves `abel repl` working.

| | Step | Done when |
|---|---|---|
| R0 (done) | Prototypes: adapters (10.5), and an image that is restored in a new store | The findings are written down, with a decision for each. Both go on |
| R1 (done) | The patch, with commit and abort | The runtime doesn't name `State` or `Compiler`. All tests pass, and the times of 10.2 in DESIGN.md hold |
| R2 (done) | The engine. Terminal and editors use it | There is one evaluation loop. The tests of protocol 1 pass unchanged |
| R3 (done) | The log, subscriptions, `--log` | A client that reconnects misses nothing. A process that is killed leaves a log that can be read |
| R4 (done) | The shadow, `:repl/build` | The time to evaluate a form is the same with and without it |
| R5 (done) | Images, forks, undo | The corpus gives the same results if each session is restored from an image after every form |
| R6 (done) | MCP | An agent can evaluate, fork and undo. The engine only got the branch of a request for it |
| R7 (done) | Adapters, and a store for each group of components | The host doesn't convert values any more. The corpus and random types pass. A component that fails leaves the others as they are |
| R8 (done) | Journal and replay | A session with HTTP and timers replays offline with the same log |

R4, R5 and R6 need R3 and not each other. Forking in R6 needs R5, and can come later. R7 only needs R0.
nREPL isn't a step: once R2 and R6 are done, it is an adapter that anybody can write.

## 13. Tests

- **Patches:** write each to bytes and read it again before it is applied, in all session tests.
- **Abort:** make each form of the corpus fail after its last effect on memory, then check that
  definitions, slots and memory are as before.
- **Images:** the leak check passes after each restore, and random programs go on the same in a fork
  and in the original.
- **Order:** two clients with random requests, interrupts and disconnections. Each sees the events in
  the order of the log, once.
- **Shadow:** it agrees with `abel build` on the same definitions, byte for byte.
- **Replay:** the session tests with components, timers, files, sockets and requests record what they do.
  At its end, each does all of it again without these.
- **Both ways:** the corpus still runs in a session and as a component. That stays the main defense,
  also with adapters.

## 14. Risks

| Risk | Response |
|---|---|
| A patch must carry so much about types that it is slow or large | It has only what is new. Measured in R1: the patch for `(+ 1 2)` has about 250 bytes, 160 of them code, and the one for `(conj v 4)` 2.3 KB, 2.1 of them code. Forms take as long as before |
| Images miss state that a module hides | A list of all mutable globals of a module, checked when it is emitted |
| Restoring gets slow with thousands of patches | Leave out modules whose functions nothing can reach. First measure whether it matters |
| The shadow's notes distract | Each is shown once, and `:repl/shadow off` exists |
| Logs leak secrets | Off by default, private files, and a warning when writing starts |
| Forks surprise people who expect effects to be undone | Say what stayed, each time |
| The engine becomes a framework | It gets what the terminal, editors and MCP need, and nothing for clients that don't exist |

## 15. Alternatives

- **A component for each form.** Rejected for live sessions: see 10.4.
- **A component for each namespace.** Calls between namespaces would copy values, and generic functions
  and atoms couldn't cross.
- **An interpreter in a component,** which would call imports without a bridge. It would be a third way
  to run Abel, next to sessions and builds, that must agree with the other two.
- **Evaluating all forms again** to restore a session. Effects would happen twice.
- **nREPL or MCP as the engine's own protocol.** Neither can express types, several places or
  positions in a log. Both can be made from something that does.
- **The compiler as a component now.** It would be possible, since it doesn't need Wasmtime, but nobody
  has another compiler to put in its place.

## 16. Questions to decide

1. Should images be made before each form by default, or only with `:repl/undo on`? Decided: by
   default, below the limit on memory.
2. Should the shadow be on at the prompt from the start? Decided: yes, for errors only.
3. Should an agent that joins a person's session work in a fork unless told otherwise? Decided: yes.
   It has the grants of the session, and only a person can give more.
4. Is `*1` one value for the session or one for each client? Decided: one for each branch.
5. Is a log on disk worth its risk for privacy before replay exists? Decided: yes, with `--log`. What
   came from outside is only in it with `--log=effects`.
