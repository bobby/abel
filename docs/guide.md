# A guide to Abel

Abel is a small Lisp for programs that run as WebAssembly components. It looks and feels like
Clojure: immutable data, functions over it, a few places where state changes, and a prompt where
you try things while a program runs. Unlike Clojure, it finds mistakes in types before anything
runs, and what it builds is a small file that needs no virtual machine of its own.

You don't need to know Clojure to read this. If you do, start with
[what is different](#differences-from-clojure).

Every example here is run by a test, so what you see is what Abel prints.

## Installation

Abel is built from source, with Rust 1.99 or later:

```text
git clone https://github.com/bobby/abel
cd abel
cargo install --path crates/abel-cli
```

This gives you one command, `abel`. It can run what it builds. To run components elsewhere,
you can use any runtime that has WASI 0.3, such as [Wasmtime](https://wasmtime.dev).

[Editors](editors.md) can highlight Abel, evaluate code in a running session, and show types.

## A first component

Put this into a file `greet.abel`:

```clojure greet.abel
(defn greeting [name]
  (str "Hello, " name "!"))

(defn ^:main start [^(Array string) args]
  (doseq [name args]
    (println (greeting name))))
```

`defn` defines a function, with its parameters in square brackets. The value of its last form is
what it returns. `^:main` marks the function that a program starts with. It gets the arguments, an
array of strings.

```console
$ abel run greet.abel -- Ada Grace
Hello, Ada!
Hello, Grace!
```

`abel build` makes a component of it, which is all that you have to pass on:

```console
$ abel build greet.abel
wrote greet.wasm (15584 bytes, of which 11704 are code)
$ wasmtime run -S p3=y -W component-model-async=y greet.wasm Ada
Hello, Ada!
```

A component doesn't need to be a program. It can also have functions that others call, in
whatever language those are written. `^:export` marks them:

```clojure fact.abel
(defn ^:export fact [^u64 n]
  (if (<= n 1) 1 (* n (fact (dec n)))))
```

```console
$ abel run fact.abel --invoke 'fact(20)'
2432902008176640000
```

Mistakes are found before anything runs. This function returns a string in one case and a number
in the other:

```clojure wrong.abel
(defn ^:export describe [^s64 n]
  (if (> n 100) "many" n))
```

```console
$ abel check wrong.abel
error: expected `string`, found `s64`
 --> wrong.abel:2:24
1 | (defn ^:export describe [^s64 n]
  |                           --- declared `s64` here
2 |   (if (> n 100) "many" n))
  |                 ------ this is a string
  |                        ^ this is `s64`
```

## The prompt

`abel repl` starts a session. You enter a form, and it prints the value:

```clojure repl
user=> (+ 1 2)
3
user=> (str "tea" " and " "milk")
"tea and milk"
user=> [1 2 3]
[1 2 3]
user=> (type *1)
(Vec s64)
```

What it prints for a value is code for the same value, unless there is none, as for a function. The
types that Abel has found are only shown if you ask with `type`, which doesn't evaluate its form.
A form with nothing to say gives `unit`, the only value of the type `unit`:

```clojure repl
user=> (println "tea")
tea
unit
```

What you define stays, and later forms use it. `*1` is the last value. For a definition, a comment
shows the type:

```clojure repl
user=> (defn square [x] (* x x))
; square : (Fn [a] a), where a is a number
user=> (square 12)
144
user=> (+ *1 1)
145
```

Nobody said what `square` takes, so it takes any number. Its type is that of a function,
`Fn`, from some type `a` to the same one. `a` can be any type of number:

```clojure repl
user=> (square 1.5)
2.25
user=> (square "tea")
error: expected a number, found `string`
 --> repl:1:9
1 | (square "tea")
  | -------------- `square` needs a number
  |         ^^^^^ this is `string`
```

You can define something again. What uses it then uses the new one:

```clojure repl
user=> (defn area [side] (square side))
; area : (Fn [a] a), where a is a number
user=> (defn twice-area [side] (* 2 (area side)))
; twice-area : (Fn [a] a), where a is a number
user=> (defn square [x] (* x x 1.0))
; square : (Fn [a] a), where a is a decimal number
user=> (twice-area 3.0)
18.0
```

If a change breaks something else, you find out at once, and not when that is called:

```clojure repl
user=> (defn square [x] (str x " squared"))
; square : (Fn [a] string)

This change breaks `twice-area`. Calling them will fail until they are fixed.

error: expected a number, found `string`
 --> repl:1:30
1 | (defn twice-area [side] (* 2 (area side)))
  |                          - `*` needs a number
  |                              ^^^^^^^^^^^ this is `string`; `area` returns `string`
```

In a project's directory, the session has all of its code. `(ns shop.core)` changes to one of its
namespaces. `:repl/help` lists what else the prompt can do. Ctrl-C stops what is running, and Ctrl-D
leaves.

## Values

Numbers have the types that components use everywhere: `s8` to `s64` with a sign, `u8` to `u64`
without, and the decimals `f32` and `f64`. A number that you write is an `s64` or `f64`, unless its
place needs another type. Different types can be mixed as long as no value could be changed by that:

```clojure repl
user=> (+ (u8 200) (s64 100))
300
user=> (type *1)
s64
user=> (+ (u8 1) 2.5)
3.5
user=> (quot 7 2)
3
user=> (/ 7.0 2)
3.5
```

What could change a number must be written, with the name of the type:

```clojure repl
user=> (* 1.5 (s64 3))
error: `f64` and `s64` can't be mixed, because no type holds all their values
 --> repl:1:4
1 | (* 1.5 (s64 3))
  |    ^^^ this is `f64`
  |        ------- this is `s64`
  = convert it with `(f64 ...)`, which rounds large integers
user=> (* 1.5 (f64 (s64 3)))
4.5
user=> (u8 300)
error: 300 doesn't fit in `u8`
 --> repl:1:5
1 | (u8 300)
  |     ^^^
  = `u8` holds 0 to 255
```

A number that gets too large ends the program, or at the prompt the form, instead of becoming
another one:

```clojure repl
user=> (+ (u8 200) (u8 100))
error: integer overflow
 --> repl:1:1
1 | (+ (u8 200) (u8 100))
  | ^^^^^^^^^^^^^^^^^^^^^
```

`let` gives names to values, and `if` chooses. The condition has to be a `bool`: nothing else is
true or false.

```clojure repl
user=> (let [price 450 count 3] (if (> count 2) (* price count) price))
1350
user=> (if 1 "yes" "no")
error: expected `bool`, found a number
 --> repl:1:5
1 | (if 1 "yes" "no")
  |  -- this needs a condition
  |     ^ this is a number
  = Abel has no truthiness: compare the value explicitly
```

### Vectors, maps and sets

These never change. A function that adds something returns a new one, and the old one is still there.
The two share most of their memory, so that isn't slow.

```clojure repl
user=> (def drinks ["tea" "milk"])
; drinks : (Vec string)
user=> (conj drinks "water")
["tea" "milk" "water"]
user=> drinks
["tea" "milk"]
user=> (def prices {"tea" 450 "milk" 120})
; prices : (Map string s64)
user=> (assoc prices "water" 0)
{"water" 0 "tea" 450 "milk" 120}
user=> (contains? #{1 2 3} 2)
true
```

All items of a vector have one type, and so do all keys and all values of a map.

There is no `nil` or `null`. Whatever may be missing is an `Option`: either `some` with a value,
or `none`. You can't forget about the second case, because an `Option` isn't the value itself:

```clojure repl
user=> (get prices "tea")
(some 450)
user=> (get prices "coffee")
(none)
user=> (get prices "coffee" 0)
0
user=> (+ 1 (get prices "tea"))
error: expected a number, found `(Option s64)`
 --> repl:1:6
1 | (+ 1 (get prices "tea"))
  |  - `+` needs a number
  |      ^^^^^^^^^^^^^^^^^^ this is `(Option s64)`
  |       --- `get` returns an `Option`
```

Functions for collections take functions. `fn` makes one without a name. `#(...)` is shorter: `%` is
its argument, and with several they are `%1`, `%2` and so on. `->>` passes a value through several
calls, each time as the last argument:

```clojure repl
user=> (map (fn [n] (* n n)) [1 2 3])
[1 4 9]
user=> (->> (range 10) (filter odd?) (map #(* % %)) (reduce +))
165
user=> (for [x [1 2] y ["a" "b"]] (tuple x y))
[(tuple 1 "a") (tuple 1 "b") (tuple 2 "a") (tuple 2 "b")]
```

To repeat something, `loop` gives names their first values, and `recur` goes back with new ones:

```clojure repl
user=> (loop [n 27 steps 0] (if (= n 1) steps (recur (if (even? n) (quot n 2) (+ (* 3 n) 1)) (inc steps))))
111
```

## Types of your own

A record has named fields. Their types are written before them, after `^`:

```clojure repl
user=> (defrecord Item [^string name ^s64 cents])
; Item : type
user=> (def tea (->Item "tea" 450))
; tea : Item
user=> (:cents tea)
450
user=> (assoc tea :cents 500)
(->Item "tea" 500)
user=> (:price tea)
error: `Item` has no field `:price`
 --> repl:1:2
1 | (:price tea)
  |  ^^^^^^
  = its fields are `:name`, `:cents`
```

A variant is one of several cases, each with its own fields. `match` finds out which:

```clojure repl
user=> (defvariant Discount (full-price) (percent [^s64 amount]) (fixed [^s64 cents]))
; Discount : type
user=> (defn price [^Item item discount]
         (match discount
           (full-price) (:cents item)
           (percent p) (- (:cents item) (quot (* (:cents item) p) 100))
           (fixed c) (max 0 (- (:cents item) c))))
; price : (Fn [Item Discount] s64)
user=> (price tea (percent 10))
405
```

If you leave out a case, the compiler says which:

```clojure repl
user=> (defn is-free [discount] (match discount (percent p) (= p 100) (fixed _) false))
error: this `match` doesn't cover `(full-price)`
 --> repl:1:26
1 | (defn is-free [discount] (match discount (percent p) (= p 100) (fixed _) false))
  |                          ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  = add a case for it, or `_` for everything else
```

A pattern that always matches can also take a value apart where you give it a name: in `let`,
`loop`, parameters, `for` and `doseq`. A record's fields are named, and a tuple's are in order:

```clojure repl
user=> (let [{:name name :cents cents} tea] (str name " costs " cents))
"tea costs 450"
user=> (for [(tuple name cents) {"tea" 450 "milk" 120} :when (> cents 200)] name)
["tea"]
user=> (let [(some price) (get {"tea" 450} "milk")] price)
error: this pattern doesn't match `(none)`
 --> repl:1:7
1 | (let [(some price) (get {"tea" 450} "milk")] price)
  |       ^^^^^^^^^^^^
  = use `match` or `if-let`, which can say what happens then
```

You rarely have to write types, since they follow from what the code does. They do help readers, and
make the messages about mistakes better. `^Item item` is the type of a parameter, and what a
function returns goes before the parameters: `(defn price ^s64 [^Item item discount] ...)`. A type
with arguments is a list, as in `^(Vec Item)`. As in Clojure, `^Item item` is short for
`^{:tag Item} item`, which you may meet in macros. A single small letter stands for any type:

```clojure repl
user=> (defrecord Pair [^a left ^b right])
; Pair : type
user=> (defn swap-pair [^(Pair a b) p] (->Pair (:right p) (:left p)))
; swap-pair : (Fn [(Pair a b)] (Pair b a))
user=> (swap-pair (->Pair 1 "one"))
(->Pair "one" 1)
```

A protocol is a set of functions that each type has its own version of:

```clojure repl
user=> (defprotocol Show (show ^string [self]))
; Show : protocol
user=> (extend Show Item (show [self] (str (:name self) ": " (:cents self))))
; Show for Item : implementation
user=> (extend Show string (show [self] self))
; Show for string : implementation
user=> (map show [tea (->Item "milk" 120)])
["tea: 450" "milk: 120"]
```

A record or variant can also implement protocols where it is defined, as in Clojure:

```clojure repl
user=> (defrecord Shelf [^string name ^(Vec Item) items]
         Show
         (show [self] (str (:name self) " with " (count (:items self)) " items")))
; Shelf : type
user=> (show (->Shelf "top" [tea]))
"top with 1 items"
```

### Failures

What can fail returns a `Result`: `ok` with a value, or `err` with a reason. `?` takes the value
out, and if there is none, the function returns the failure right there:

```clojure repl
user=> (defn half [n] (if (even? n) (ok (quot n 2)) (err (str n " is odd"))))
; half : (Fn [a] (Result a string)), where a is an integer
user=> (defn quarter [n] (let [h (? (half n))] (half h)))
; quarter : (Fn [a] (Result a string)), where a is an integer
user=> (quarter 12)
(ok 3)
user=> (quarter 6)
(err "3 is odd")
```

`or-else` has a value for when there is none, both for a `Result` and an `Option`. `parse-long` and
`parse-double` make numbers of texts that people write:

```clojure repl
user=> (or-else (half 3) 0)
0
user=> (parse-long "42")
(some 42)
user=> (or-else (parse-long "a lot") 1)
1
```

At the prompt you can use `?` without a function. A failure then ends the form:

```clojure repl
user=> (+ 1 (? (half 6)))
4
user=> (+ 1 (? (half 3)))
error: this failed with `(err "3 is odd")`
 --> repl:1:6
1 | (+ 1 (? (half 3)))
  |      ^^^^^^^^^^^^
```

A mistake in the program itself, such as an index that doesn't exist, can't be handled. It ends the
program, or at the prompt the form. `(assert condition "why")` does that on purpose.

```clojure repl
user=> (nth [1 2] 5)
error: the index is out of range
 --> repl:1:1
1 | (nth [1 2] 5)
  | ^^^^^^^^^^^^^
```

## State

Most code doesn't change anything, it computes new values from old ones. What must change is in an
atom, which holds one value at a time:

```clojure repl
user=> (def ^(Atom (Vec string)) cart (atom []))
; cart : (Atom (Vec string))
user=> (swap! cart conj "tea")
["tea"]
user=> (swap! cart conj "milk")
["tea" "milk"]
user=> @cart
["tea" "milk"]
```

The type is there because an empty vector doesn't say what it is for.

`swap!` calls a function with the value, and any other arguments, and keeps what that returns.
`@` reads the value. What you read never changes, whatever happens to the atom later:

```clojure repl
user=> (def before @cart)
; before : (Vec string)
user=> (reset! cart [])
[]
user=> before
["tea" "milk"]
```

There are no threads that could interfere. Another task can run only while yours waits for
something, such as a file or the network. If several changes belong together, `atomic` makes sure
that nothing between them waits. It costs nothing, since it is checked when compiling:

```clojure repl
user=> (def from (atom 100))
; from : (Atom s64)
user=> (def to (atom 0))
; to : (Atom s64)
user=> (defn move [amount] (atomic (swap! from - amount) (swap! to + amount)))
; move : (Fn [s64] s64)
user=> (move 30)
30
user=> [@from @to]
[70 30]
```

Memory is freed as soon as nothing uses it. The one thing that you must avoid is atoms that lead back
to themselves, because those keep each other. The compiler warns of types that allow it:

```clojure repl
user=> (defrecord Node [^string name ^(Atom (Vec Node)) neighbors])
; Node : type

warning: an atom in `neighbors` can refer to itself
 --> repl:1:50
1 | (defrecord Node [^string name ^(Atom (Vec Node)) neighbors])
  |                                                  ^^^^^^^^^ this leads back to `Node`
  = nothing frees values that refer to each other in a circle
  = a `(Weak …)` in place of an `(Atom …)` doesn't keep what it refers to
  = `(defrecord ^:cyclic Node …)` turns this warning off
```

A weak reference doesn't keep its atom, and `upgrade` returns the atom while something else does:

```clojure repl
user=> (def home (atom "Oslo"))
; home : (Atom string)
user=> (def link (weak home))
; link : (Weak string)
user=> (match (upgrade link) (some town) @town (none) "gone")
"Oslo"
```

Some values are the same for most of a program and need to differ for a part of it, such as how much
to fetch at a time. `^:dynamic` marks a definition that `binding` can change for everything that is
called in its body:

```clojure repl
user=> (def ^:dynamic *currency* "EUR")
; *currency* : string
user=> (defn price [n] (str n " " *currency*))
; price : (Fn [a] string)
user=> (binding [*currency* "NOK"] (price 5))
"5 NOK"
user=> (price 5)
"5 EUR"
```

Tasks that are started in the body see the new value too, and all others keep their own.

## Waiting

Functions that wait look like all others. There is nothing like `await` to write, and nothing to
mark. Abel finds out which functions may wait, and shows it with `~>`:

```clojure repl
user=> (ns user (:require [abel.time :as time]))
; in user
user=> (defn brew [drink] (time/sleep (time/ms 20)) (str "hot " drink))
; brew : (Fn [a] (~> string))
user=> (brew "tea")
"hot tea"
```

Calls run one after the other. With `par`, they run at the same time, and the body starts when all of
them are done. `pmap` does the same for a collection:

```clojure repl
user=> (par [a (brew "tea") b (brew "milk")] (str a " and " b))
"hot tea and hot milk"
user=> (pmap brew ["tea" "milk" "cocoa"])
["hot tea" "hot milk" "hot cocoa"]
```

`pmap` makes at most 16 calls at once. The next one starts as soon as one ends, so a call must not
wait for that of a later item. If a server allows fewer, or you want more, change `*pmap-limit*`:

```clojure repl
user=> (binding [*pmap-limit* 2] (pmap brew ["tea" "milk" "cocoa"]))
["hot tea" "hot milk" "hot cocoa"]
```

`spawn` starts a task that goes on while you do something else. `join` waits for its result:

```clojure repl
user=> (def order (spawn (brew "coffee")))
; order : (Task string)
user=> (join order)
"hot coffee"
```

`(with-scope ...)` cancels the tasks that were started in it and still run when it ends, so that
nothing is left behind. `select` goes on with the first of several things to happen, and cancels the
others:

```clojure repl
user=> (select [drink (brew "tea")] drink [_ (time/sleep (time/ms 1))] "too slow")
"too slow"
```

You can promise that a function never waits, by writing its result without `~>`. If it does, or
starts to after a change somewhere else, you are told why:

```clojure repl
user=> (defn quick ^string [] (time/sleep (time/ms 1)) "done")
error: `quick` can't suspend, but it calls `sleep`, which may
 --> repl:1:24
1 | (defn quick ^string [] (time/sleep (time/ms 1)) "done")
  |              ------ declared `string` here, without `~>`
  |                        ^^^^^^^^^^^^^^^^^^^^^^^^ `sleep` may suspend
  = write the result as `^(~> string)` if it may suspend
```

`atomic` and `swap!` check the same thing.

A stream passes items from one task to another, or to another component. Its two ends are
separate, and writing waits until somebody reads:

```clojure repl
user=> (defn write-numbers [writer n]
         (loop [i 1]
           (when (<= i n) (write! writer (array i)) (recur (inc i))))
         (close! writer))
; write-numbers : (Fn [(Writer s64) s64] (~> unit))
user=> (defn add-all [reader]
         (loop [sum 0]
           (match (read! reader)
             (some items) (recur (reduce + sum items))
             (none) sum)))
; add-all : (Fn [^:borrow (Reader s64)] (~> s64))
user=> (let [(tuple writer reader) (stream)]
         (spawn (write-numbers writer 4))
         (add-all reader))
10
```

An end of a stream has one owner. After you gave it away or closed it, the compiler doesn't let
you use it again.

## Files, network and HTTP

A program can use its arguments, the standard streams, clocks and random numbers. For anything else
you have to give it permission when you run it. Here `--dir` lets it use one directory:

```clojure notes.abel
(ns notes (:require [abel.fs :as fs]))

(defn ^:main start []
  (? (fs/append "notes/today" "Water the plants\n"))
  (print (? (fs/slurp "notes/today")))
  (ok unit))
```

```console
$ mkdir notes
$ abel run notes.abel --dir notes
Water the plants
$ abel run notes.abel
(->Error "notes/today" (error-code.other (some "it isn't in a directory that the program was given, for example with `--dir`")))
```

`abel.http` has requests and responses. A handler is a function from one to the other. This one is in
a [project](#projects-and-tests), so that the prompt finds it:

```clojure abel.edn
{:paths ["src"]}
```

```clojure src/app.abel
(ns app (:require [abel.http :as http]))

(def visits (atom 0))

(defn ^:http-handler app [^http/Request request]
  (match (:uri request)
    "/" (-> (http/response (str "Visit " (swap! visits inc)))
            (http/content-type "text/plain"))
    _ (http/not-found "No such page")))
```

`abel serve` answers requests on `http://localhost:8080` until you press Ctrl-C. `--addr` chooses
another address:

```text
$ abel serve
Listening on http://localhost:8080
```

All requests have the same instance of your program, so `visits` goes on counting. If the program
stops because of a mistake, the requests that were open then fail too. You see where the mistake is,
and the next request starts the program again.

While you write a service, `abel repl --serve` is more useful. It answers requests from the prompt's
session. Define a function again, and the next request uses it, while `visits` keeps its value. Look
at `@app/visits`, or change it. A mistake ends only its own request, and is shown at the prompt:

```text
$ abel repl --serve
Listening on http://localhost:8080
user=> @app/visits
3
user=> (reset! app/visits 0)
0
```

Requests wait while the session evaluates something that doesn't wait itself.

`abel build` makes a component that any server for WASI 0.3 can run. At the prompt and in tests, you
need no server, because a handler is only a function:

```clojure repl
user=> (ns user (:require [app :as app] [abel.http :as http]))
; in user
user=> (:status (app/app (http/->request :get "/nowhere")))
404
user=> (http/body-string (app/app (http/->request :get "/")))
(ok "Visit 1")
```

`abel.json` reads and writes JSON. `defjson` defines a record that it can write, and a function that
makes one of what was read. That says where something is wrong:

```clojure repl
user=> (ns user (:require [abel.json :as json]))
; in user
user=> (json/defjson Price [^s64 cents ^string currency])
; Price-from-json : (Fn [Json] (Result Price Problem))
user=> (json/defjson Offer [^string name ^Price price ^(Vec string) tags])
; Offer-from-json : (Fn [Json] (Result Offer Problem))
user=> (json/write (->Offer "tea" (->Price 450 "EUR") ["hot"]))
"{\"name\":\"tea\",\"price\":{\"cents\":450,\"currency\":\"EUR\"},\"tags\":[\"hot\"]}"
user=> (? (json/read "{\"a\": [1, null]}"))
(json/object [(tuple "a" (json/items [(json/int 1) (json/null)]))])
user=> (Offer-from-json (? (json/read "{\"name\": \"tea\", \"price\": {\"cents\": \"450\"}}")))
(err (json/->Problem "price.cents" "expected a whole number"))
```

A field that can be missing is an `Option`. In `abel.http`, `query-params` has what follows the `?`
of an address, and `url-encode` makes a text fit into one.

The flags for requests to others and for other connections are `--http` and `--net`. They and `--dir`
work with `abel repl` and `abel test` as well.

To look again at what happened in a session, start it with `abel repl --log=effects`. It writes what you
type and all that comes from outside to `.abel/sessions`: responses, files, times, random numbers and
input. `abel replay` does the same again, without sending a request or opening a file. Then there is
a prompt with the values of that time. The log is for your eyes: **it can have passwords and what
customers sent you**.

## Projects and tests

A project is a directory with a file `abel.edn`. Each file of code is a namespace, whose name says
where it is: `shop.price` is in `src/shop/price.abel`.

```clojure abel.edn
{:paths ["src"]}
```

```clojure src/shop/price.abel
(ns shop.price)

(defn total [prices]
  (reduce + 0 prices))

(defn with-discount [total percent]
  (- total (quot (* total percent) 100)))
```

```clojure src/shop/core.abel
(ns shop.core
  (:require [shop.price :as price]))

(defn ^:export checkout [^(Array s64) prices]
  (price/with-discount (price/total prices) 10))
```

Components pass each other arrays, which are plain memory, and not vectors. Most functions take
either.

In the project's directory, the commands need no file:

```console
$ abel run --invoke 'checkout([450, 120])'
513
```

Tests are in `test`. `is` checks one thing, and `testing` says what for:

```clojure test/shop/price-test.abel
(ns shop.price-test
  (:require [abel.test :refer [deftest is testing]]
            [shop.price :as price]))

(deftest totals
  (is (= 570 (price/total [450 120])))
  (testing "nothing to pay"
    (is (= 0 (price/total [])))))

(deftest discounts
  (is (= 400 (price/with-discount 450 10))))
```

```console
$ abel test
ok     shop.price-test/totals
failed shop.price-test/discounts

error: this check failed
  --> test/shop/price-test.abel:11:7
11 |   (is (= 400 (price/with-discount 450 10))))
   |       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
   = expected: 400
   = actual:   405

1 passed, 1 failed
```

The second one is wrong: ten percent off 450 is 405. A failed check shows both values.

Two more commands look after the code itself. `abel fmt` indents it and decides the space between
forms, while you decide where lines end. `abel lint` finds what compiles but is likely a mistake,
such as a name that nothing uses, and `abel lint --fix` writes some things in a simpler way.
[lint.md](lint.md) lists all that it looks for.

## Interfaces in WIT

Components in different languages agree on what they have in common with WIT, a language for
interfaces. This one describes a shop that needs somebody else's stock:

```wit wit/shop.wit
package demo:shop;

interface stock {
  record item { name: string, cents: u32 }
  find: async func(name: string) -> option<item>;
}

interface orders {
  /// The price of some of an item, unless there is no such item.
  price: async func(name: string, count: u32) -> result<u32, string>;
}

world shop {
  import stock;
  export orders;
}
```

`abel.edn` says where it is, and which world the component implements:

```clojure abel.edn
{:paths ["src"]
 :wit ["wit"]
 :world "demo:shop/shop"}
```

A string in `:require` is an interface. Its functions and types are then used like those of a
namespace. The exported function gets its types from WIT, so they needn't be written:

```clojure src/shop/core.abel
(ns shop.core
  (:require ["demo:shop/stock" :as stock]))

(defn ^:export price [name count]
  (match (stock/find name)
    (some item) (ok (* (:cents item) count))
    (none) (err (str "there is no " name))))
```

Most types have the same names in both, or nearly so: `option<item>` is an `(Option item)`, and
`map<string, u32>` a `(Map string u32)`. A `list<string>` is an `(Array string)`, not a vector.

The stock can come from a component in any language. Here it is written in Abel too, in a
directory of its own:

```clojure stock/abel.edn
{:paths ["src"]
 :wit ["../wit" "stock.wit"]
 :world "demo:stock/warehouse"}
```

```wit stock/stock.wit
package demo:stock;

world warehouse {
  export demo:shop/stock;
}
```

```clojure stock/src/stock/core.abel
(ns stock.core
  (:require ["demo:shop/stock" :as stock]))

(def ^(Map string u32) items {"tea" 450 "milk" 120})

(defn ^:export find [name]
  (match (get items name)
    (some cents) (some (stock/->item name cents))
    (none) (none)))
```

```console
$ cd stock && abel build -o ../stock.wasm
wrote ../stock.wasm (9542 bytes, of which 7765 are code)
note: whoever chooses the keys of its maps can make them slow; the world can prevent that with `import wasi:random/insecure-seed@0.3.0;`
```

The note is about servers: somebody who chooses many keys on purpose could make a map slow. Here the
keys are fixed.

`:components` in the shop's `abel.edn` lists what implements its imports. They then run with the
program, and `abel build` puts them into the result:

```clojure abel.edn
{:paths ["src"]
 :wit ["wit"]
 :world "demo:shop/shop"
 :components ["stock.wasm"]}
```

```console
$ abel run --invoke 'price("tea", 2)'
ok(900)
$ abel run --invoke 'price("cocoa", 1)'
err("there is no cocoa")
```

To test code that calls others, you don't need them. `with-redefs` puts a function in the place of
an import, for as long as its body runs:

```clojure test/shop/core-test.abel
(ns shop.core-test
  (:require [abel.test :refer [deftest is]]
            [shop.core :as shop]
            ["demo:shop/stock" :as stock]))

(deftest prices
  (with-redefs [stock/find (fn [name]
                             (if (= name "tea") (some (stock/->item "tea" 450)) (none)))]
    (is (= (ok 900) (shop/price "tea" 2)))
    (is (= (err "there is no milk") (shop/price "milk" 1)))))
```

```console
$ abel test
ok     shop.core-test/prices
1 passed, 0 failed
```

Requests to other servers are simpler still. `http/get` and the others send them with `http/*send*`,
which a test can bind to a function that answers:

```clojure test/app-test.abel
(ns app-test
  (:require [abel.test :refer [deftest is]]
            [abel.http :as http]))

(defn greeting [^string url]
  (or-else (http/body-string (or-else (http/get url) (http/response "nobody is there"))) "?"))

(deftest greetings
  (let [sent (atom [])]
    (binding [http/*send* (fn [request]
                            (swap! sent conj (:uri request))
                            (ok (http/response "Hello")))]
      (is (= "Hello" (greeting "http://example.com/hi"))))
    (is (= ["/hi"] @sent))))
```

The function gets the request as your code made it. It can wait, answer with a stream, or return an
`err`, as a server that can't be reached would.

## Differences from Clojure

The syntax is the same, and so are `let`, `loop`, `->`, `for`, `#(...)`, transducers, atoms and macros.
Many functions have the names that you know. But types change how programs are written, and some of
what is common in Clojure isn't there at all. This is what differs. If you write a name that only
Clojure has, the message says what to use instead.

**Types are checked before anything runs.** You can use most code from a tutorial without writing a
type, but a vector can't hold a number and a string. Use a record for things that belong together, a
variant for things that are one of several, or a `tuple`:

```clojure repl
user=> [1 "one"]
error: expected a number, found `string`
 --> repl:1:4
1 | [1 "one"]
  |    ^^^^^ this is `string`
user=> (tuple 1 "one")
(tuple 1 "one")
```

**There is no `nil`.** `get` returns an `Option`, and `match`, `if-let` or a default value deals
with it. Conditions are `true` or `false`, so `(if (seq items) ...)` becomes `(if (empty? items) ...)`:

```clojure repl
user=> (if-let [price (get {:tea 450} :tea)] (inc price) 0)
451
user=> (if (get {:tea 450} :tea) 1 0)
error: expected `bool`, found `(Option number)`
 --> repl:1:5
1 | (if (get {:tea 450} :tea) 1 0)
  |  -- this needs a condition
  |     ^^^^^^^^^^^^^^^^^^^^^ this is `(Option number)`
  |      --- `get` returns an `Option`
  = Abel has no truthiness: compare the value explicitly
```

**Destructuring is for tuples and records.** It uses the patterns of `match`. `[a b]` isn't one,
because nobody knows how long a vector is before the program runs. There is no `:keys` or `:as`:

```clojure repl
user=> (let [(tuple n text) (tuple 1 "one")] (str text n))
"one1"
```

**There are no exceptions.** There is no `try`, `throw` or `ex-info`. Functions that can fail return a
`Result`, and `?` passes failures on. A mistake in the program, such as an index that is too large,
stops it, and nothing can catch that.

**Numbers don't grow.** `s64` is what Clojure's `long` is, and there are no ratios or big integers.
`/` always gives a decimal number. An `s64` must be converted for that, because a large one would be
rounded. `quot` divides integers:

```clojure repl
user=> (/ (s64 10) 4)
error: `/` needs decimal numbers, but `f64` can't hold every `s64`
 --> repl:1:4
1 | (/ (s64 10) 4)
  |    ^^^^^^^^ this is `s64`
  |             - this is 4
  = convert it with `(f64 ...)`, which rounds large integers
  = `quot` divides integers
user=> (/ (f64 (s64 10)) 4)
2.5
user=> (quot 10 4)
2
user=> (= 1 1.0)
true
```

**A map isn't a record.** All values of a map have the same type. `(:name item)` is checked if `item`
is a record, and records have only the fields that they were defined with.

**Collections aren't lazy.** `map` and `filter` return vectors. For long chains use transducers, which
make no collections in between. There is no infinite `(range)`:

```clojure repl
user=> (into [] (comp (map inc) (filter even?) (take 2)) (range 1000000))
[2 4]
```

**`^` always gives a type or a property.** `^string name` is checked, and isn't a hint. `^:private` and
the like are as in Clojure, but one that Abel doesn't know is an error. A function's result type goes before its parameters.

**A function has one parameter vector, and its length is fixed.** There are no functions with several
arities, no `& rest` and no `apply`. Only macros take any number of forms. Give a function a vector
instead.

**`require` is only for `ns`.** What a file needs is at its start:
`(ns my.app (:require [abel.time :as time]))`. There is no `(require ...)`, `:use` or `:import`.

**There are no multimethods.** A `defvariant` with `match` takes their place if all cases are known, and
a protocol if others can add some.

**There are no regular expressions.** `abel.string` can split, search and replace plain text.

**Keywords are mostly for fields and keys.** `(:name item)` works, but a keyword isn't a function that
can be passed on: write `(map #(:name %) items)`.

**`binding` needs no conveyance.** It works as in Clojure, and every task starts with what is bound
where it is started. There is no `set!`, so put an atom in the definition if it must change.

**There are no threads, refs, agents or `core.async`.** Atoms never retry, since only one task runs at
a time. `spawn`, `par` and `select` take the place of `future`, `pmap` and `alt!`, and a function that
waits needs no `go` around it.

**Protocols are for types that are known when compiling.** To mix several in one collection, write the
protocol's name as the type of its items:

```clojure repl
user=> (defprotocol Area (area ^f64 [self]))
; Area : protocol
user=> (defrecord Square [^f64 side]
         Area (area [self] (* (:side self) (:side self))))
; Square : type
user=> (defrecord Circle [^f64 radius]
         Area (area [self] (* 3.0 (:radius self) (:radius self))))
; Circle : type
user=> (defn total [^(Vec Area) all] (reduce + 0.0 (map area all)))
; total : (Fn [(Vec Area)] f64)
user=> (total [(->Square 2.0) (->Circle 1.0)])
7.0
```

Only what is written there is converted. A `(Vec Square)` that exists already isn't a `(Vec Area)`.
Where no type is given, `(dyn Area x)` makes such a value.

So `[^Area a]` is a parameter for values whose type is only known when the program runs. Without a
type, a parameter takes any type that has what the function calls, and nothing is wrapped. That is
the usual way.

**Macros return a `Result`.** Then they can reject what they are given with a message of their own.
They see syntax, with its place in the source, instead of lists:

```clojure repl
user=> (defmacro unless [condition body] (ok `(if ~condition unit (do ~body unit))))
; unless : macro
user=> (unless (= 1 2) (println "different"))
different
unit
```

**There is no `eval` and no Java.** A program has what WASI and other components offer.

## Where to go next

- `abel --help` lists all commands, and `abel run --help` what each can do.
- The [README](../README.md) shows more of the libraries, one short example each.
- [examples/math](../examples/math) is a project that implements a WIT world.
- [examples/shop](../examples/shop) is an HTTP service with JSON, routes, middleware and tests.
- [DESIGN.md](../DESIGN.md) explains why things are as they are, in detail.
- [editors.md](editors.md) is about Emacs, VS Code and others.
