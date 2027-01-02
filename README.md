# Abel

A small, statically typed Lisp that compiles to WebAssembly components.

> **This is an alpha.** The language, the library and the commands still change, and programs will
> break. Nobody should depend on it yet. [What doesn't work](#known-limitations) is listed below.

## Why Abel?

- **It feels like Clojure.** Immutable data, functions over it, macros, and a prompt where you try
  things while your program runs.
- **Mistakes show before anything runs.** Types are checked, and nearly all are inferred. There is no
  `nil`. Messages say what to write instead.
- **Components are small and start at once.** There is no virtual machine and no garbage collector in
  them: one with a few functions on numbers has under 200 bytes of code, and an HTTP service that
  says "hello" has 50 KB.
- **It works with other languages.** An interface in WIT is a namespace, and its records and variants are
  Abel's. What you build can be used from any language that has components.
- **Waiting needs no `async`.** The compiler finds out which functions wait.
- **One command has it all:** the prompt, tests, a formatter, a linter and a language server.

If you want Clojure itself on WebAssembly, with its dynamic types, look at
[Suss](https://github.com/bobby/suss).

[docs/guide.md](docs/guide.md) teaches Abel from the start, and [DESIGN.md](DESIGN.md) says why it is
as it is.

## Use

There are no releases yet. You need Rust 1.99 or later, and the first build takes a while:

```sh
git clone https://github.com/bobby/abel
cd abel
cargo install --path crates/abel-cli
```

```clojure
; fact.abel
(defn ^:export fact [n]
  (if (<= n 1) 1 (* n (fact (dec n)))))
```

```sh
abel run fact.abel --invoke 'fact(20)'   # 2432902008176640000
abel build fact.abel                     # writes the component fact.wasm
abel build fact.abel --sizes             # also shows what makes it large
abel check fact.abel                     # only reports errors
abel test fact.abel                      # runs the tests in it
abel serve app.abel                      # answers HTTP requests
abel fmt fact.abel                       # formats it
abel lint fact.abel                      # finds likely mistakes
abel lsp                                 # helps your editor with all of that
abel repl                                # evaluates forms as you type them
abel repl --serve                        # and answers HTTP requests with what you define
abel repl --log                          # and writes what happens to files, which `abel log` shows
abel repl --log=effects                  # and what came from outside, so that it can be replayed
abel replay                              # does again what that session did, without reaching anything
```

A program starts with the function that is marked `^:main`. It works wherever WASI 0.3 does:

```clojure
; greet.abel
(defn ^:main greet [args]
  (println "Hello" (get args 0 "stranger") "- what do you want?")
  (match (read-line)
    (some line) (do (println "Here you are:" line) (ok unit))
    (none) (err "nothing at all?")))        ; goes to standard error, with exit status 1
```

```sh
echo tea | abel run greet.abel -- Ada
abel build greet.abel
echo tea | wasmtime run -S p3=y -W component-model-async=y greet.wasm Ada
```

`abel.cli` has `exit` and `env`, for environment variables that `--env` lets the program see.

Numbers have WIT's types, such as `u8`, `s64` and `f64`. Operations can mix them if
there is a type that holds all values of both: `(+ (u8 1) 2.5)` is `3.5`. Whatever could
round or trap must be written, as in `(u8 n)` or `(f64 n)` for an `s64`.

Records and variants are checked, and pass to other components as they are:

```clojure
; shop.abel
(defrecord Item [^string name ^s64 cents])
(defvariant Discount (full-price) (percent [^s64 amount]))

(defn ^:export price [^Item item ^Discount discount]
  (match discount
    (full-price) (:cents item)
    (percent p) (- (:cents item) (quot (* (:cents item) p) 100))))
```

```sh
abel run shop.abel --invoke 'price({name: "tea", cents: 450}, percent(10))'   # 405
```

A function works for every type that its body allows, and each use is compiled for the
types it has:

```clojure
(defn add [a b] (+ a b))                      ; (Fn [a a] a), where a is a number
(add (u8 1) 2.5)                              ; 3.5 : f64
(defrecord Pair [^a first ^b second])
(defn flip [^(Pair a b) p] (->Pair (:second p) (:first p)))
```

Vectors are persistent: every version stays as it was, and versions share most of their
memory. Arrays are flat, and other components see them as lists. Both work with the same
functions:

```clojure
(let [a [1 2 3]] [(conj a 4) (assoc a 0 9) a])  ;=> [[1 2 3 4] [9 2 3] [1 2 3]]
(defn ends [xs] (tuple (nth xs 0) (nth xs (dec (count xs)))))
(ends ["a" "b"])                                ;=> (tuple "a" "b")
(ends (array 1 2 3))                            ;=> (tuple 1 3)
```

So are maps and sets. All values of a map have one type; a record holds fields of different
types. Anything that can be compared can be a key:

```clojure
(let [m {:tea 450 :milk 120}] [(assoc m :tea 500) (dissoc m :milk)])
(get {"tea" 450} "tea")                         ;=> (some 450)
(get {"tea" 450} "milk" 0)                      ;=> 0
(contains? (conj #{1 2} 3) 3)                   ;=> true
```

The core library has the functions and macros that Clojure programmers expect:

```clojure
(->> (range 10) (filter odd?) (map (fn [x] (* x x))) (reduce +))     ;=> 165
(for [x [1 2 3] :when (odd? x)] (tuple x (* x x)))                   ;=> [(tuple 1 1) (tuple 3 9)]
(frequencies ["a" "b" "a"])                                          ;=> {"a" 2 "b" 1}
(into [] (comp (map inc) (filter even?) (take 2)) (range 1000000))   ;=> [2 4]
```

Any value can be written as text and read again. The expected type decides what is read:

```clojure
(str "total: " 1.5 " " [1 2])                                        ;=> "total: 1.5 [1 2]"
(pr-str {:name "tea"})                                               ;=> "{:name \"tea\"}"
(let [^(Result (Vec u8) ReadError) v (read-string "[1 2]")] v)       ;=> (ok [1 2])
```

At the REPL, `*1` is the last value, and `(type *1)` shows its type.

Whether a function may suspend is inferred too, starting from async functions in WIT. The
result type `^(~> s64)` says that it may, and `^s64` promises that it doesn't. A
function that suspends can be used like any other, also at the REPL, where Ctrl-C cancels
what a form waits for.

State changes only between a program's steps or while it waits. `atomic` makes sure that
its body doesn't wait:

```clojure
(atomic (reset! from 0) (swap! to + amount))  ; an error if anything here may suspend
```

`defer` runs something when its function ends, also if `?` returns early or the task is
cancelled while it waits:

```clojure
(defn with-turn [url]
  (swap! active inc)
  (defer (swap! active dec))
  (load url))
```

`spawn` starts a task that goes on while the program does something else, and `join` waits for
its result. A task belongs to a scope, and leaving `with-scope` cancels what is still running:

```clojure
(defn first-page [a b]
  (with-scope
    (let [x (spawn (fetch a))
          y (spawn (fetch b))]     ; both are fetched at the same time
      (str (join x) (join y)))))
```

`par` is a `let` whose values are computed at the same time, and `pmap` does that for a
collection. If one fails, the others are cancelled:

```clojure
(par [stock (? (find-stock item))
      price (? (find-price item))]
  (ok (->Offer stock price)))
```

A stream has an end that is written to and one that is read from, which another component can
have. `select` goes on with the first of several operations and cancels the others:

```clojure
(let [(tuple writer reader) (stream)]
  (spawn (write! writer (array 1 2 3)))
  (select
    [items (read! reader)] (str items)       ; (some (array 1 2 3))
    [_ (pause 1000)] "nothing came"))
```

A buffer is a mutable array with one owner. `freeze` turns it into an immutable one without
copying, after which the compiler rejects any other use of it:

```clojure
(defn read-all ^(~> (Array u8)) [^(Reader u8) reader]
  (let [all (buffer)]
    (loop [] (when (read-into! reader all) (recur)))
    (freeze all)))
```

At the REPL, tasks go on while you type, and `:repl/cancel` stops them. A `def` can hold a stream
that later forms read.

Atoms that refer to each other in a circle are never freed. The compiler warns of types that allow
that, and `(weak atom)` makes a reference that doesn't keep its atom. `:repl/memory` lists what is
in memory, what changed since `:repl/mark`, and circles.

`def` in a file can't wait or call imports. `deflazy` can, since it computes its value when
that is first needed:

```clojure
(deflazy config (load-config "app.edn"))
```

Protocols are implemented for types, and calls are resolved when compiling:

```clojure
(defprotocol Show
  (show ^string [self]))

(extend Show string (show [self] self))
(extend Show (Option a)
  (show [self] (match self (some x) (show x) (none) "nothing")))

(show (some "tea"))  ;=> "tea"

(defrecord Item [^string name]
  Show
  (show [self] (:name self)))
```

A protocol's name is also a type, for values of different types. Calls find the implementation when
the program runs:

```clojure
(defn show-all [^(Vec Show) all] (map show all))

(show-all ["tea" (some "milk") (->Item "cake")])  ;=> ["tea" "milk" "cake"]
```

Macros are written as in Clojure, but return a `Result`, so that they can reject their
arguments. They run while a program is compiled, without access to anything outside:

```clojure
; control.abel
(ns control)
(defmacro either [a b]
  (ok `(let [x# ~a] (if x# x# ~b))))
```

A file can use the macros of the namespaces that it requires. In the REPL, a macro works
in the next form.

[examples/shop](examples/shop) is an HTTP service with JSON, routes and tests, and
[examples/math](examples/math) is a project that implements a WIT world.
[examples/embedding](examples/embedding) is a host in Rust that answers each request with a new
instance of a handler, and all of them share a store.

In a project's directory, the same commands work without a file name. A project can also use
other components: `(:require ["demo:shop/stock" :as stock])` imports a WIT interface, and
`:components` in `abel.edn` lists what implements it. They can import from each other, and
their functions can be async. `abel build` makes them a part of the result, unless
`--no-components` is there. `:deps ["../pricing"]` lets a project use the namespaces of another.

Clocks and random values are there too:

```clojure
(ns user (:require [abel.time :as time] [abel.random :as random]))
(time/format (time/plus (time/now) (time/minutes 5)))   ; "2026-12-30T17:05:00.120Z"
(select
  [page (fetch url)] page                  ; a function of yours that waits
  [_ (time/sleep (time/seconds 2))] "too slow")
(random/rand-nth ["red" "green"])
```

Functions for text have the names of `clojure.string`:

```clojure
(ns user (:require [abel.string :as string]))
(string/join ", " (map string/capitalize (string/split "tea,milk" ",")))   ;=> "Tea, Milk"
(string/split-once "name=tea" "=")                 ;=> (some (tuple "name" "tea"))
```

`abel.json` reads and writes JSON, and `defjson` makes both directions for a record:

```clojure
(ns user (:require [abel.json :as json]))
(json/defjson Item [^string name ^s64 cents ^(Option string) note])
(json/write (->Item "tea" 450 (none)))    ;=> "{\"name\":\"tea\",\"cents\":450,\"note\":null}"
(Item-from-json (? (json/read text)))     ; an `Item`, or what is wrong and where, as in `tags[2]`
```

## An HTTP service

A program can't use anything else unless you allow it. `run`, `repl` and `test` have the same
flags for that: `--dir`, `--read-dir`, `--env`, `--http` and `--net`. If one is missing, `abel`
says so.

`abel.fs` reads and writes files, in the directories that `--dir` lets the program use:

```clojure
(ns notes (:require [abel.fs :as fs]))

(defn ^:main start []
  (? (fs/append "notes/today" "Water the plants\n"))
  (println (? (fs/slurp "notes/today")))
  (ok unit))
```

```sh
mkdir notes
abel run notes.abel --dir notes
```

`abel.net` has TCP, UDP and name lookup, which `--net` allows. This server answers any number
of clients at the same time:

```clojure
(ns echo (:require [abel.net :as net]))

(defn echo [^net/Connection client]
  (match (net/receive client)
    (ok (some bytes)) (do (net/send client bytes) (recur client))
    _ unit))

(defn ^:main start []
  (net/serve (? (net/listen "127.0.0.1" 7000)) echo)
  (ok unit))
```

`abel.http` follows Ring. A handler is a function from a request to a response:

```clojure
(ns app (:require [abel.http :as http]))

(defn count-down ^(~> unit) [^(Writer u8) out ^s64 n]
  (when (and (> n 0) (write! out (bytes (str n "\n"))))
    (recur out (dec n))))

(defn ^:http-handler app [^http/Request request]
  (match (:uri request)
    "/" (-> (http/response "Hello") (http/content-type "text/plain"))
    "/count" (match (stream)
               (tuple out in)
                 (do
                   (spawn (count-down out 1000))   ; goes on after the response is returned
                   (http/response in)))
    _ (http/not-found "No such page")))
```

```sh
abel serve app.abel          # answers on http://localhost:8080
abel build app.abel          # and any server for WASI 0.3 can run the result
wasmtime serve -S p3=y -W component-model-async=y app.wasm
```

At the REPL, `(app (http/->request :get "/"))` calls it. The same namespace makes requests,
which `abel run`, `abel repl` and `abel test` allow with `--http`:

```clojure
(match (http/get "https://example.com/")
  (ok response) (println (:status response) (http/body-string response))
  (err error) (println "failed:" error))
```

Tests need no server: `(binding [http/*send* (fn [request] (ok (http/response "Hello")))] …)` answers
what its body asks for.

## More about WASI

WASI 0.3's own interfaces need no setup. A resource has one owner and is dropped straight after its
last use. `share` lets several others use it:

```clojure
(ns app (:require ["wasi:http/types" :as http]))
(defn accepts-all? [^http/fields headers]
  (not (http/fields.has headers "accept")))   ; only borrows them
(let [headers (share (http/->fields))
      both [headers headers]]
  (map (fn [h] (accepts-all? @h)) both))
```

A function value takes over what it is called with, unless its type says `^:borrow`:

```clojure
(defn check-twice [^(Fn [^:borrow http/fields] bool) f ^http/fields headers]
  (and (f headers) (f headers)))
(check-twice accepts-all? (http/->fields))
```

A program can also implement a resource. With a WIT world that exports one, `^:export` marks the
type and its functions, which have the same names as those of an imported resource:

```clojure
(defrecord ^:export Counter [^(Atom s64) value])
(defn ^:export ->counter [start] (->Counter (atom start)))
(defn ^:export counter.get [self] @(:value self))
```

`abel run` and the REPL have all of WASI. Directories, the network and HTTP requests need a flag.

Tests are written as with `clojure.test`, and a project's are in its `test` directory.
`abel test` runs them, shows what each failed check compared, and reports memory that a test
leaves behind. `with-redefs` replaces what is imported from other components:

```clojure
(ns shop.core-test
  (:require [abel.test :refer [deftest is testing]]
            [shop.core :as shop]
            ["demo:shop/clock" :as clock]))

(deftest ages
  (with-redefs [clock/now (fn [] 42)]
    (is (= 2 (shop/age 40)))))
```

`(assert condition "why")` stops a program that has gone wrong.

## Known limitations

- **Windows is untested.** Abel is developed on macOS and tested on Linux.
- **Components need WASI 0.3**, which few runtimes have so far. Wasmtime does, with the flags that are
  shown above.
- **The library is small.** It has no regular expressions and no dates with time zones.
- **`abel serve` is for trying things.** Use a server that is made for it, such as Wasmtime, for anything
  that others depend on.
- **WIT's `map` type isn't supported**, and a few combinations of resources, streams and lists
  aren't either. [DESIGN.md](DESIGN.md#61-type-mapping) lists them.
- **Functions have a fixed number of arguments.** There are no `& rest` parameters and no `apply`.
- **Circles of atoms are never freed.** The compiler warns of types that allow them.
- **There is no package registry.** A project can use another one that is next to it.

Somebody who comes from Clojure finds all that differs in
[the guide](docs/guide.md#differences-from-clojure).

## Editors

`abel lsp` is a language server: it shows problems while you type, types, definitions and uses, and
completes, renames, formats and fixes. There is support for Emacs, VS Code and Zed, and a
tree-sitter grammar for others. With `abel repl --listen`, Emacs and VS Code also evaluate code in a running
session. See [docs/editors.md](docs/editors.md).

`abel mcp` lets AI agents use a session over MCP, in branches of their own. See [docs/agents.md](docs/agents.md).

## How Abel was made

Bobby Calderwood decides what Abel is and what comes next. Most of its code, tests and documentation
were written by Claude, an AI model, under that direction, starting in December 2026. Commits that Claude
worked on name it as a co-author, and the issues record what was decided and why.

## Development

Abel needs Rust 1.99 or later. The tests also build components in Rust. Run every check
with:

```sh
rustup target add wasm32-unknown-unknown wasm32-wasip2
./check.sh
```

The tests of `editors/` skip what isn't installed: Emacs, Node.js and `tree-sitter`.

`tests/corpus` holds language tests, each of which runs both in a session and as a
component. `tests/components` has an interface with every kind of type, implemented in
Rust and in Abel. `tests/diagnostics` holds expected error messages; accept changes to them
with `UPDATE_EXPECTED=1 cargo test -p abel-session --test diagnostics`. `tests/performance` holds
programs and what they are known to cost; if a change makes that better or worse on purpose, accept
it with `UPDATE_EXPECTED=1 cargo test -p abel-session --test performance`.

Every example in `docs/guide.md` is run too. `UPDATE_EXPECTED=1 cargo test -p abel-cli --test guide`
writes what they print into it.

GitHub runs `check.sh` for each pull request and whenever `main` changes.

If something is wrong or missing, please [open an issue on GitHub](https://github.com/bobby/abel/issues).

The work itself is tracked in the repository, with
[git-native-issue](https://github.com/remenoscodes/git-native-issue). A clone doesn't have these issues
until you fetch them:

```sh
git fetch origin 'refs/issues/*:refs/issues/*'
git issue ls
```

## License

Abel is licensed under either of the [Apache License 2.0](LICENSE-APACHE) and the
[MIT license](LICENSE-MIT), whichever you prefer.

Unless you say otherwise, what you contribute to Abel is licensed in the same way, without any
additional terms.
