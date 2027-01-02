# Abel design

The initial prototype results are in [FINDINGS.md](prototypes/m0/FINDINGS.md).
Work and milestones are tracked as git issues (`git issue ls`).

## 1. Purpose

Abel is a small, statically typed, functional Lisp that compiles to WASI 0.3
components. It uses bare WebAssembly with linear memory: no WasmGC and no large
runtime. It can import and export any WIT world, and it has a REPL that starts
quickly.

Its sibling, [Suss](https://github.com/bobby/suss), brings Clojure's semantics to WasmGC. Abel borrows
Clojure's surface and its approach to state, but not its dynamic typing, and it
does not promise Clojure compatibility.

### Who it is for

Anyone who writes components and likes a Lisp, whether or not they know Clojure. It is built as if
many will use it, because that makes it better even if few do:

- Everything that daily work needs is one command, `abel`: the session, tests, a formatter, a linter
  and a language server. None of them needs to be installed or configured by itself.
- Editors get their help through the Language Server Protocol, so none is left out.
- Messages say what to write instead. Each public name of `clojure.core` is either in Abel or has
  such a message, which a test checks (`crates/abel-compiler/src/clojure.txt`). The guide assumes no knowledge of types or of Clojure.

### Goals

- Components that contain only the code they use.
- WIT types that map directly to Abel types, usually without conversion.
- Immutable data by default, with state held in a few explicit reference types.
- Automatic memory management with prompt release of memory and WIT resources.
- A compiled REPL that is ready in well under a second and keeps its state.

### Non-goals

- Clojure or ClojureScript source compatibility.
- WasmGC, browser output, or WASI versions before 0.3.
- Parallel threads within an instance.
- Exceptions, `nil`, or runtime reflection.
- Self-hosting. The compiler is written in Rust.

## 2. Decisions

| Area | Decision |
|---|---|
| Typing | Static and inferred; annotations mainly at boundaries |
| Memory | Compiler-inserted reference counting with inferred ownership |
| Data | Immutable by default; persistent vectors and maps, plus flat arrays |
| State | Atoms. No STM. Agents may come later as a library |
| Absence and errors | `Option` and `Result`; no `nil`, no exceptions |
| Polymorphism | Generics and statically resolved protocols; dynamic dispatch on request |
| Async | Direct style, suspension tracked in types, structured tasks |
| Async implementation | State machines over the component callback ABI |
| Macros | Abel functions over syntax, run at build time in embedded Wasmtime |
| REPL | Native host, incremental compiled modules in one session |
| Platform | WASI 0.3 as it is, with small Abel libraries in Clojure's style on top |
| Implementation | Rust, using Wasmtime and the `wasm-tools` crates |

## 3. Language

### 3.1 Syntax

The reader accepts Clojure's familiar forms: lists, `[]`, `{}`, `#{}`, keywords,
strings, characters, comments, `#_`, and quote and syntax quote. Source files use
the `.abel` extension.

`#(f % %2)` is read as `(fn [%1 %2] (f %1 %2))`. In a syntax quote, these parameters get names of
their own, so that a macro can be used in another `#(...)`. As in Clojure, one can't be written in
another. `%&` is an error, because functions have a fixed number of parameters.

```clojure
(ns shop.pricing)

(defrecord Item
  [^string name
   ^s64 cents
   ^s64 quantity])

(defvariant Discount
  (full-price)
  (percent [^s64 amount])
  (fixed [^s64 cents]))

(defn subtotal ^s64 [^(Vec Item) items]
  (reduce + 0 (map (fn [i] (* (:cents i) (:quantity i))) items)))

(defn apply-discount [total d]
  (match d
    (full-price) total
    (percent p) (- total (quot (* total p) 100))
    (fixed c) (max 0 (- total c))))
```

Type annotations use Clojure's metadata syntax, on parameters and fields, and on the
parameter vector for the result:

```clojure
(defn total ^s64 [^(Vec Item) items] ...)          ; can't suspend
(defn fetch-user ^(~> User) [^string id] ...)      ; may suspend
(defn retry [^s64 times ^(Fn [] (~> a)) action] ...)  ; takes a suspending function
(def ^string greeting "hello")
```

- `^` before a symbol or a list gives a type, and before a keyword a mark. As in Clojure,
  these stand for a map: `^string name` is `^{:tag string} name`, and `^:borrow ^Source from` is
  `^{:tag Source :borrow true} from`. The short forms are the usual ones. A map helps where
  something has a value, as in `^{:export "path"}`, and macros that put several things together.
- A map describes one name, not a whole signature. Each place reads the types and marks that it
  has a use for.
- What nobody knows is an error, as is a second type. So a misspelled `:borrow` is found.
  Clojure ignores it, since its metadata is open and there for libraries to read.
- A form keeps the way that it was written, and macros see that.
- `(~> r)` marks a result that may suspend. An annotated result without it promises
  that the function never suspends, and the compiler checks this.
- `(Fn [a b] r)` is a function type: parameter types, then the result.
- A single lowercase letter is a type variable, as in `^(Array a)`. Nothing else is, so
  a misspelled type is still an error. A variable promises that the function works for
  any type within the inferred limits, and that different letters can be different types.

Annotations are optional except where inference needs help. With no result annotation,
both the type and whether the function suspends are inferred, so there is no separate
`defn-async`. Clojure's own reader rejects a list after `^`, so some Clojure tools may
complain about these annotations.

### 3.2 Types

- **Scalars** use WIT's names: `bool`, `s8`–`s64`, `u8`–`u64`, `f32`, `f64`, `char`.
- **`string`** is immutable UTF-8, as in the component ABI. Indexing by character
  is not constant time.
- **Records and variants** are nominal and can refer to themselves. Reading a field is
  checked at compile time. The types of fields must be given, because
  there is no code to infer them from. The fields of a case are named like those of a
  record, but are constructed and matched in order.
- **Functions** have type `(Fn [a b] r)`, or `(Fn [a b] (~> r))` if they may suspend
  (section 5).
- **Generics** are inferred for top-level functions, in the Hindley–Milner style.
  Local bindings are not generalized. The type variables in the parts of a record or
  variant are its parameters, in the order in which they first appear, so `Pair` below is
  used as `(Pair a b)`. There is no separate list of them:

```clojure
(defrecord Pair [^a first ^b second])
(defvariant Tree (leaf) (node [^Tree left ^a value ^Tree right]))
(defn flip [^(Pair a b) p] (->Pair (:second p) (:first p)))
```

  Within its own definition, the name of a type alone means the type with its own
  parameters, so `^Tree` above is `^(Tree a)`. A generic type may not contain itself with
  ever larger arguments.

```clojure
(->Item "tea" 450 2)                          ; fields in order
(map->Item {:name "tea" :cents 450 :quantity 2})
(:cents item)
(assoc item :cents 500 :quantity 1)           ; a changed copy
(percent 10)                                  ; a case is called like a function
(tuple 1 "a")                                 ; a (Tuple s64 string)
```

`match` takes patterns that can be nested: a case or `tuple` with patterns for its
parts, `{:cents c}` for some fields of a record, literals, a name, which matches
anything, or `_`. A missing case is an error with an example of what isn't covered, and
so is a pattern that can never match. Constructors and built-in operations can be
passed as functions.

The same patterns take values apart in `let`, `loop`, `for`, `doseq` and the parameters of functions:

```clojure
(let [(tuple writer reader) (stream)] ...)
(defn length [^Line {:from {:x a} :to {:x b}}] (- b a))
(for [(tuple name cents) prices] ...)
```

- One that doesn't always match is an error there, since nothing could follow.
- Clojure's `[a b]` was rejected. It suggests a vector, whose length the compiler can't check.
- `recur` gives the whole value again, so that it has as many arguments as there are patterns.

#### Numbers

The numbers are WIT's ten types, with WIT's sizes and nothing added at run time: a `u8`
is a `u8` in memory, in an array and in an interface. When types are mixed, the compiler
inserts the conversion, usually one instruction or none.

Operations on two types first convert both to one type, which is also the result's:

| Operands | Converted to |
|---|---|
| The same type | That type |
| Both signed, or both unsigned | The wider one |
| Signed and unsigned | The smallest signed type that holds both |
| `f32` and `f64` | `f64` |
| `f32` and an integer of up to 16 bits | `f32` |
| `f32` and an integer of 32 bits | `f64` |
| `f64` and an integer of up to 32 bits | `f64` |
| `u64` and a signed type | An error |
| `s64` or `u64` and a decimal | An error |

The type is the smallest that holds every value of both, so a conversion that isn't written
never changes a number and never traps. Where there is no such type, the program says what it
wants: `(f64 n)` rounds an integer beyond 2^53, and `(s64 n)` traps if a `u64` doesn't fit.

- **Where a type is expected**, as for an argument, a field, a result or an annotated
  binding, a number converts if the table gives the expected type. Anything else must be
  written. Types that contain numbers don't convert: an `(Array u8)` is never an
  `(Array s64)`.
- **Literals** take the type of the other operand, or the type that is expected. One
  that doesn't fit the other operand counts as `s64`, or `f64` if there are decimals. With
  nothing to decide, they are `s64` and `f64`. A literal is never rounded to fit.
- **A `let` or `loop` name** that starts as an integer literal is `s64`, or `u64` or `f64`
  if that is what it meets. It is only one of them, wherever it is used. The total in a loop
  that starts at 0 and adds bytes is therefore not a `u8`. An annotation, as in
  `(loop [^u32 i 2] …)`, chooses another type.
- **Division:** `/` always gives a decimal: `f32` for two `f32`s, otherwise `f64`. `quot`,
  `rem` and `mod` are for integers. Dividing 64-bit integers therefore needs a conversion,
  `(/ (f64 a) (f64 b))`, or is meant to be `quot`.
- **Comparison** follows the same table, so it is exact: `=`, `<` and the like convert both
  numbers and compare the values. `(= (s32 1) 1.0)` is true, unlike in Clojure, where the
  type counts. `==` does the same as `=`, but accepts only numbers.
- **Overflow** and integer division by zero trap. A result never changes type to fit its
  value. `(wrapping-add a b)` keeps the low bits, `(add-overflows? a b)` tells whether
  `(+ a b)` would trap, and `(checked-add a b)` returns an `Option`.
- **Explicit conversion** uses the type's name, as in `(u8 n)`, and traps if the value
  doesn't fit; `(wrapping-u8 n)` never does. Decimals are cut off toward zero.

There are no big integers, ratios or big decimals. They would need allocation and have no
WIT type, so they belong in a library, with types and functions of their own.

#### Generic functions

A function whose types nothing decides is generic. What it does with a value becomes a
constraint, which is inferred too:

```clojure
(defn add [a b] (+ a b))        ; (Fn [a a] a), where a is a number
(add 1 2)                       ; 3 : s64
(add (u8 1) 2.5)                ; 3.5 : f64
```

- The built-in constraints are number, integer, decimal, equality and order. Records,
  variants, arrays and the rest have equality if their parts do.
- Operands of unknown type share one type variable. The table is applied to the
  arguments of each call, before the call. The function is then compiled for that one
  type, so its body contains no conversions for them.
- If one operand's type is known, the unknown one takes it.
- If a type variable is also part of another parameter's type, as `b` is in
  `(Fn [b a] b)`, that decides it first, and the argument is converted to it. If nothing
  does, an integer literal counts as a name that starts as one: `(reduce + 0 bytes)`
  adds up an `s64`.
- A literal in the function's body limits the types to those that it fits in.
- A function that is exported without WIT isn't generic.
- Where one type is needed, as for a result at the prompt or an export without WIT, an
  undecided number is `s64`, or `f64` for a decimal.

Conditions must be `bool`. There is no truthiness, because there is no `nil`.

### 3.3 Absence and errors

`(Option a)` and `(Result a e)` are ordinary variants that map to WIT `option` and
`result`. `(? expr)` unwraps a success or returns the failure from the enclosing
function:

```clojure
(defn load-config [path]
  (let [text (? (read-file path))]
    (parse-config text)))
```

Error types must match. `(? expr f)` applies `f` to the error first. `(or-else expr default)` works for both types. The compiler
makes a `match` of it, since no type of a function says "an `Option` or a `Result`". `if-let` and
`when-let` match `some`, and accept a pattern for what is inside. `when` and `when-let`
return nothing.

A programming error, such as overflow or a failed assertion, is a **trap**. It
can't be caught in Abel. In a deployed component a trap ends the instance; in the
REPL it ends the evaluation (section 8.4).

`(assert condition)` traps if the condition is false. A literal string after the
condition says why, and is shown with the source when the trap is explained. It takes no
room in the program. Assertions are never left out of a build.

### 3.4 Protocols

Protocols resemble Rust traits. Calls resolve at compile time, and generic code is
specialized for each concrete layout it is used with.

```clojure
(defprotocol Show
  (show ^string [self]))

(extend Show Item
  (show [self] (str (:name self) " x" (show (:quantity self)))))
```

As in Clojure, the definition of a type can hold implementations, after its fields or cases:

```clojure
(defrecord Square [^f64 side]
  Area
  (area [self] (* (:side self) (:side self)))
  Show
  (show [self] (str "a square of " (:side self))))
```

- This is short for the type and an `extend` for each protocol, with the same rules. A record
  with type variables implements a protocol for all of their types.
- Fields aren't in scope by name in the methods, as they are in Clojure. `self` is an ordinary
  parameter, so where a value comes from is always written.
- `defvariant` has the same, since nothing is different there. A name after the cases is only a
  protocol if a method follows. So `(defvariant Color (red) green)` still says that a case needs
  parentheses.
- If a type is defined again in a session, it loses the implementations that the new definition
  leaves out. So the session does what the source says. One that `extend` added or replaced isn't
  a part of the definition, and stays.

An implementation must live with its protocol or its type, so there is at most one
per pair. A protocol method that may suspend must say so in its declaration, with `(~> r)`.

- The first parameter of a method has the type that implements the protocol. Other
  parameters and the result need types, in which `Self` is that type and single letters
  are types that the caller chooses.
- A type with arguments is implemented for all of them at once: `(extend Show (Option a)
  ...)`, but not `(extend Show (Option s64) ...)`. What `a` must implement is inferred
  from the methods. It can't be limited to numbers.
- Function types can't implement protocols.
- What a function needs is inferred and is part of its type, next to the requirements
  for numbers, `=` and `<`: `(Fn [a] string), where a implements `Show``.
- An error about a missing implementation shows the calls that need it, down to the
  method.

The name of a protocol is also a type. `^Show x` is a dynamic value, of which only the protocol is
known. So one collection can hold values of different types, and a call finds the implementation
when the program runs. A value becomes dynamic where a protocol was written as its type:

```clojure
(defrecord Menu [^string title ^(Vec Show) entries])
(def menu (->Menu "today" [1 (->Item "tea" 2)]))
(map show (:entries menu))
```

- `^Show` is not a limit on a type variable. `(defn describe [^Show x] ...)` is one function that
  takes dynamic values. `(defn describe [x] (show x))` is compiled for each type that it is used
  with, and needs no annotation, since `where a implements `Show`` is inferred. Rust has to
  write `dyn` in the type to tell these apart. Abel doesn't, because it writes no limits.
- This used to be written `(Dyn Show)`. The shorter name says the same, and is what other
  languages with interfaces do. A type and a protocol in one namespace can't share a name anyway.
- This is the rule that numbers have (section 3.2): a place whose type is known converts what is
  put there. Such places are arguments, fields, results, and bindings with an annotation. The
  type is passed on to what gives the value: the branches of `if` and `match`, the last
  expression of `let` and `do`, and the parts of a literal or a constructor, such as
  `[(->Square 2.0) (->Circle 1.0)]` for a `(Vec Shape)`. The order of expressions doesn't matter.
- Only the value itself is converted. A `(Vec Square)` that exists is never a `(Vec Shape)`, since
  that would copy all of it, and a function for one isn't a function for the other. The errors
  show what to write instead.
- Without a type that was written, nothing becomes dynamic. `[(->Square 2.0) (->Circle 1.0)]`
  alone is an error, which suggests the annotation if the types share a protocol. `(dyn Show x)`
  makes a dynamic value where no type is expected. `(get shapes k (->Square 1.0))` needs it too,
  because the type of the default is a type variable that `shapes` decides.
- Before, only `dyn` made dynamic values, because a call through one costs more and the value is
  copied to the heap. But that cost appears only where somebody wrote a protocol as a type, and
  writing it again at each value said nothing new.
- The type `Show` implements the protocol `Show` itself, so generic code works with it as with any other
  type. It implements no other protocol unless `extend` says so. To have several, a protocol
  can have the methods of all.
- For types, suspension and the tags of section 4.4, it is a record with one function for each
  method, all of which hold the value. In memory it is two words, however many methods there are:
  where the first one is in the function table, and what they hold (section 4.6). So it takes one
  allocation to make, and a method takes no more to call than a function value.
- A protocol has no dynamic values if a call would need a type that isn't known: if `Self` is in
  another place than the first parameter, or if a method has a type variable of its own. The
  error shows the method.
- Something with one owner can't be a dynamic value, since that can be copied. A record with a
  `Shared` can.
- In a session, a new implementation is used by the values that exist. If the protocol
  itself changes, they keep their old type, like those of a redefined record.

Which implementation other calls use depends on types, so the compiler finds out what
implementations need only after it has inferred all types. This works because a protocol
never decides a type. For the same reason, the order in which values are initialized
follows compiled code, and not names.

### 3.5 Collections

| Type | Literal | Representation |
|---|---|---|
| `(Vec a)` | `[1 2 3]` | Persistent wide-branching tree; small vectors are one leaf |
| `(Map k v)` | `{:a 1 :b 2}` | Persistent hash trie |
| `(Set a)` | `#{1 2}` | Persistent hash trie |
| `(Array a)` | `(array 1 2 3)` | Flat and contiguous; same layout as WIT `list<a>` |
| `Bytes` | — | `(Array u8)` |

All are immutable values. An update copies only what is shared, and happens in place
when the value has a single owner (section 4.2). Updating a shared `Array` copies all
of it.

Trees and arrays store their items inline, whatever their size. Copying a node costs more
the wider its items are, and every counted part of them gains a reference, so M3.8 measured
the alternative, a pointer to each item, with nodes of 32 records of an `s64` and 1 to 16
strings:

| | 16 bytes, inline / pointer | 40 bytes | 136 bytes |
|---|---|---|---|
| Update an item of a shared node | 0.21 / 0.27 µs | 0.60 / 0.30 µs | 2.23 / 0.40 µs |
| Update an item in place | 9 / 28 ns | 21 / 48 ns | 84 / 133 ns |
| Read an item | 4 / 11 ns | 16 / 24 ns | 64 / 84 ns |
| Build a node with `conj` | 0.5 / 1.1 µs | 1.0 / 1.7 µs | 3.5 / 5.5 µs |

A pointer only helps updates of shared nodes with wide items, where it saves 2 µs at most.
It makes everything else slower, and needs at least 12 more bytes for each item. A leaf is
therefore an ordinary `Array`, which conversions can share, and `Array` keeps WIT's layout.

A vector is a tree of arrays of 32 items. Its last items are in a separate array, the tail,
which is only empty if the vector is. The shape depends on nothing but the number of
items, so equality compares arrays, and skips those that both vectors share unless they
hold floats. It is written in Abel, in `abel.core`: `array-take` moves a node out of its
parent, so that each node that nothing else refers to is changed in place. Converting a
vector to an array copies whole leaves, and an array of up to 32 items becomes a vector's
tail without a copy.

`count`, `nth`, `get`, `contains?`, `conj`, `assoc`, `concat`, `slice`, `pop` and `empty`
work on every type of collection that has them. Inference records which types a parameter
can still have, together with the types of its keys, values and items, so a function that
uses `nth` takes a `Vec` or an `Array`, and is compiled for each. If nothing decides, the
type is a `Vec`. Outside of `abel.core`, what a vector consists of is hidden, and vectors
can't be passed to other components, whose lists are arrays.

`nth`, `assoc` and `slice` trap on positions that a collection doesn't have, and `pop` on
an empty one. `get` returns an `Option`, or a third argument instead of `none`. Strings are
joined with `str`, which takes only strings, and cut with `subs`, whose positions are in
bytes and must be between characters. `chars` and `bytes` turn a string into an array;
`(bytes->string b)` returns an `Option`, because not all bytes are valid text.

A map is a tree that the hashes of its keys lead through, five bits at a time (a CHAMP
trie). A node holds an array of entries and one of children, with a bit for each, and a
child has at least two entries below it. Equal maps therefore have trees of the same shape,
so `=` compares nodes, and only looks for entries in any order where whole hashes collide.
A set is a map from its items to `unit`, which takes no memory. `dissoc`, `disj`, `keys`,
`vals`, `vec`, `set` and `into-array` complete the operations above. The order of entries
follows from the hashes and means nothing.

Every type that works with `=` can be a key, and `(hash x)` returns a `u32` that is the
same for equal values. It is derived for each type like `=` itself. There is no protocol
to implement for either, so the two can't disagree. As keys, all NaNs are the same, unlike
with `=`, because they could never be found otherwise. `-0.0` and `0.0` are the same key,
as they are equal. An atom hashes by its identity.

Hashes are those of SipHash-1-3 with a secret key, so whoever chooses a program's keys, such
as the headers of a request, can't make its maps slow:

- A component gets the key from `wasi:random/insecure-seed`, which exists for this, when it
  starts. Hashes and the order of entries therefore differ from run to run. Only components
  that use hashes import it.
- A world that is named must import it itself. If it doesn't, the key is always the same, and
  `abel build` says so.
- In sessions, tests and macros the key is always the same. What they print and build doesn't
  change between runs.

A secret alone wouldn't be enough: with a simpler function, some changes to a key leave the hash
as it is, whatever the secret. Hashing a number takes about 9 ns, instead of 1 ns with
multiplication, and a short string 17 ns, as before.

A keyword such as `:name` is a value of the type `Keyword`, which has a name and works
with `=`. `(assoc m :name value)` sets a field of a record or the value of a keyword in a
map, depending on the type of `m`. `(:name m)` only reads fields of records, which are
always there; `(get m :name)` finds a key, which may not be. A keyword can be a pattern of
`match`. `(name :a)` is its text and `(keyword "a")` makes one.

Maps are homogeneous: every value has the same type. Data with a fixed set of
differently typed fields is a record, not a keyword map. This is the largest change
in habit for Clojure programmers.

#### Functions of the core library

`abel.core` needs no `:require`, and a program can define any of its names again. Its
functions take every type of collection. They go through it with an internal iterator that
gives out one leaf after another as an `Array`, so a `reduce` costs about as much for a
vector as for an array.

`map`, `filter` and similar functions are eager and return a `Vec`, whatever they are given.
Laziness is not the default because it would cost an allocation per element, and because
delayed work could suspend, or use a resource, far from where it was written.

With one argument less, they return a **transducer**, which changes the step of a
reduction. Pipelines of those make no collections in between, and stop early:

```clojure
(transduce (comp (map inc) (filter even?)) + 0 items)
(into [] (comp (remove even?) (take 3)) items)
```

A step returns a `Step`, which is `(continue result)` or `(reduced result)`. There is no
step at the end as in Clojure, so `partition-all` is only eager. In a component, the compiler
copies functions for the functions that they are given (section 7), so the first example becomes
one loop: on a million integers, it takes 1.5 ms, as does one `reduce` with everything in its
function. In a session, each step is called through a function value.
A transducer in a `def` has no type yet; a function that returns it works.

Function parameters have no annotations in the library, so all of these functions accept
functions that may suspend, and may suspend themselves then.

Where Clojure's functions depend on `nil` or on changing types, Abel's differ:

- `first`, `second`, `last`, `max-key`, `find-first` and `index-of` return an `Option`. `any?` is Clojure's
  `some`, whose name constructs an `Option` here. There is no `rest`, because it would copy.
- `keep` takes a function that returns an `Option`. So do all steps of `some->`.
- `update` gives its function an `Option`; `update-or` has a default instead.
- `reduce` without a first value traps if there are no items.
- `case` and `condp` need a last form for everything else.
- `sort-with` takes a function like `<`. `sort` needs a type that works with `<`.
- `doseq` and `for` accept `:when` and `:let`. Their bodies are functions, so `recur` and
  `?` can't leave them.

A trap in the library is reported at the call that led to it.

#### Values as text

- `(pr-str x)` writes any value as source, as the REPL prints it. The REPL leaves out parts
  of large values, and adds a namespace to a constructor where its own needs that.
- No printed value has commas between its parts: `{:a 1 :b 2}`, and not `{:a 1, :b 2}` as in Clojure.
  The reader takes them as whitespace, so they would say nothing.
- `(str x ...)` joins the texts of any values. Strings and characters stand for themselves,
  as in Clojure, and everything else is written as by `pr-str`.
- `(read-string text)` makes a value of a text. What it makes depends on the type that is
  expected, as in `(let [^(Result (Vec u8) ReadError) v (read-string text)] ...)`. It only
  makes data and calls nothing. A mistake in the text is a `ReadError`, with a message and
  the characters to blame.

`parse-long` and `parse-double` are for numbers that people write. They return an `Option`, take no
space and no other notation, and need a fraction of the code.

Text has no types: a `(Vec u8)` is written `[1]`. That is no loss to `read-string`, which
knows the type. At the REPL, `*1` is the last value with its exact type.

Functions are written `#<function>`, tasks `#<task>`, and atoms with their value. None can be
read: a function would be code, and an atom would be a new one. A type with one is an error at
`read-string`, and types of functions say so: `a works with read-string`.

A keyword whose name can't follow a colon is written as `(keyword "a b")`, and can be read.

The value of the type `unit` is written `unit`. That is a literal like `true`, so nothing else can
have the name except a field. `()` isn't a value: it would look like an empty list, which Abel
doesn't have. As a form it is one, which macros can use.

A `Syntax` is written with a quote before it, and can be read from any form. The reader is
the same as the compiler's, which tests ensure. Like that, it allows 200 levels of nesting,
because each uses some stack, so a longer linked list can be written but not read.

The compiler writes a version of both functions for each type, from resolved expressions,
and the rest is Abel. Floating-point numbers get the shortest digits that are read as the
same number, which takes exact arithmetic with large numbers. Measured in a session: about
0.1 us for an integer and 4 us for a number with 17 digits to write, and 0.6 us and 7 us to
read. A component that writes an integer takes 1.9 KB, one that writes an `f64` 7 KB, and
one that reads a vector 31 KB.

### 3.6 State

An atom is the only mutable reference in the core language.

```clojure
(def ^(Atom s64) hits (atom 0))

(defn record-hit [] (swap! hits inc))
```

- `deref`/`@`, `reset!`, `swap!` and `compare-and-set!` work as Clojure
  programmers expect. `compare-and-set!` compares by identity for heap values and by
  value for scalars. `=` on two atoms tells whether they are the same one.
- An instance runs one task at a time and switches only at suspension points. A
  function passed to `swap!` can't suspend, so `swap!` never retries.
- `swap!` moves the value out while its function runs, which lets the update happen
  in place. Using the same atom inside that function traps, as does any use but `reset!`
  after a trap interrupted `swap!`, which only the REPL survives. The other arguments of
  `swap!` are evaluated before that.
- To change two atoms together, use an `atomic` block (section 5.2). This is why
  Abel has no refs or STM.

Buffers are mutable arrays for low-level code. Like resources, they have one owner
(section 4.3), and they can be frozen into an `Array` without copying.

```clojure
(defn read-all ^(~> (Array u8)) [^(Reader u8) reader]
  (let [all (buffer)]
    (loop [] (when (read-into! reader all) (recur)))
    (freeze all)))
```

| Form | Does |
|---|---|
| `(buffer)`, `(buffer array)`, `(buffer n x)` | Makes a `(Buffer a)`: empty, with an array's items, or with `n` times `x` |
| `(alength b)`, `(aget b i)` | The number of items, and one of them |
| `(aset b i x)` | Replaces an item |
| `(conj! b x)`, `(append! b array)` | Adds one item, or those of an array, at the end |
| `(truncate! b n)` | Removes all but the first `n` items, and keeps their room |
| `(aclone b)`, `(aclone b start end)` | The items, or some of them, as an `Array` |
| `(freeze b)` | Turns the buffer into an `Array`. It can't be used afterwards |
| `(read-into! reader b)`, `(read-into! reader b max)` | Waits for items of a stream and adds them. `false` is the end of the stream |

- The names are those of Clojure's arrays and transients. Unlike there, the functions that
  change a buffer return nothing, because the buffer stays the same one.
- A change is made in place. Only if the array is shared, because the buffer was made from it
  or `aclone` returned all of it, does the first change copy it.
- Positions are checked before anything changes.

### 3.7 Top-level values

`def` initializers run once, in dependency order, when the component is
instantiated. They can't suspend or call WIT imports, but their values can hold functions that
do, such as the handlers in a table of routes:

```clojure
(def routes [(route :get "/items" list-items)])
(def ^:http-handler app (-> dispatch wrap-log))
(def ^:dynamic *send* http/request)
```

What may be called is found from the code that runs to compute the value. A function in it counts
as called if that code calls any function value of the same type. Only the methods of dynamic values
are told apart. So a program that would work can be refused, but only if the code calls another
function of that type. Following everything that is named refused all of the above.

`(deflazy config (load-config))` runs its initializer once, on first use, and may do
both. Tasks that need the value while it is being computed wait for it. Reading it counts as
a call that may suspend only if the initializer may. If the task that computes it is
cancelled, the next one that needs it starts again, as does a session after a trap.

Its name stands for the value, without `@` or `force`, so a lazy value that isn't computed
yet can't be passed on or stored. A definition that needs its own value is an error if the
compiler can see that, and a trap otherwise.

A `def` entered at the REPL prompt has no such limits, so `(def user (fetch-user 1))`
works there. In a file, the rule applies even when the REPL loads it.

`binding` gives a definition that is marked as `^:dynamic` another value while its body is
evaluated, as in Clojure:

```clojure
(def ^:dynamic *page-size* 50)

(defn list-orders [] (fetch-page "orders" *page-size*))

(binding [*page-size* 10] (list-orders))
```

- **Only a `def` can be dynamic**, and `binding` of anything else is an error that says so. A
  reader sees from the definition that the value can differ, and all others cost nothing. The
  asterisks are a convention, as in Clojure, and nothing checks them.
- **The new value has the definition's type**, and is converted like an argument of that type.
  All values are evaluated before any is bound, as in Clojure.
- **A binding belongs to the task.** A task that starts has what is bound at that moment, and no
  task sees what another one binds, also while the body waits. What was bound before comes back
  when the body ends, when `?` leaves it, and when the task is cancelled. `defer` in the body sees
  what the body does.
- **A function value sees what is bound where it is called**, not where it was made. To keep a
  value, name it with `let` first. Clojure differs only for lazy sequences, which Abel hasn't.
- **The initializer of `deflazy` sees no bindings.** Its value is the same for all, so it can't
  depend on who needs it first. Neither does a call of an export see what its caller has bound.
- **A value with one owner can't be dynamic**, because all tasks that start in the body have it
  too. Put it in a `Shared`.
- `^:dynamic` keeps `(def *handler* (fn ...))` a value, so its type can have no variables.
- After a trap in a session, the next form sees the definitions again. But what `defer` does at the
  end of the form that failed can still see a binding of a function that can't suspend, because
  such a function keeps no record of what it must do.

What is bound is a list, and each task has a reference to its own in its block. Reading a
dynamic definition looks for its number there. That takes about 400 instructions if something is
bound, so a loop should read it once, before it begins. A component in which nothing binds a
definition has neither the lists nor the search: reading it is then the same as for others. In a
session, a definition that gets another type forgets what waiting tasks have bound.

### 3.8 Macros

A macro is an Abel function from syntax to `(Result Syntax MacroError)`. Syntax
values carry source locations, so type errors in expanded code point to the source.
They also carry metadata, so macros can read, keep and add types and `^:export`.

```clojure
(defmacro unless [condition & body]
  (ok `(if ~condition unit (do ~@body unit))))

(defmacro def-getter [name type field]
  (match (:kind field)
    (abel.syntax/keyword _ _) (ok `(defn ~name [^~type item#] (~field item#)))
    _ (err (abel.syntax/error field "expected a keyword"))))
```

- Each parameter is a `Syntax`, and the one after `&` an `(Array Syntax)`.
- Macros are expanded before type checking. The compiler expands a use when it resolves
  the names around it, so a local name can hide a macro.
- They are compiled like any other code. Each use runs in a new Wasmtime store with no
  imports, so builds stay reproducible. Work is limited by counting instructions, and
  memory by size, so a macro that doesn't finish is an error on every computer.
- A macro and its helpers must be in a module compiled before its use. The REPL
  compiles each form in turn, so a macro is usable in the next form.
- A macro can make definitions, several with `do`.
- `->`, `->>`, `as->`, `cond->`, `cond->>`, `some->`, `some->>`, `doto`, `if-not`,
  `when-not`, `case`, `condp`, `while`, `dotimes`, `doseq`, `for` and `comment` are macros
  written in Abel. `and`, `or`, `cond`, `when`, `if-let` and `when-let` are part of the
  compiler, because the library itself uses them, and macros only run once it is compiled.
- Names that syntax quote qualified work wherever the macro is used, even if the user's
  namespace doesn't require the one they are in.
- Code that isn't in the source of a use gets the position of the whole use. Messages
  about it name the macro.

#### Syntax values

`'form` and `` `form `` are values of the type `Syntax`. It is an ordinary record in the
namespace `abel.syntax`, which comes with the compiler:

```clojure
(defrecord Syntax [^Kind kind ^Span span ^(Array Syntax) meta])

(match (:kind form)
  (abel.syntax/list items) (count items)
  _ 0)
```

- `Kind` has a case for each kind of form, such as `(symbol namespace name)`. A decimal
  number keeps its text, because its type isn't known yet.
- `Syntax` and `MacroError` can be named anywhere. The rest of `abel.syntax` needs its
  prefix, but not `:require`.
- `=` ignores spans, so `(= form ':else)` works.
- The REPL prints syntax as quoted source.

Syntax quote works as in Clojure:

- `~x` puts in a form and `~@xs` an `(Array Syntax)`. Both keep the metadata of what they
  put in, and `^t ~x` adds to it. Unlike in Clojure, `x` must be syntax already.
- Symbols are qualified in the namespace that contains the syntax quote, also in types.
  Names that are built in belong to `abel.core`, so `+` in a macro means the same where
  the user has defined another `+`. Special forms, `&`, `_` and type variables stay as
  they are.
- `name#` is a new name, the same one throughout a syntax quote. Each expansion has its
  own, so a macro can use itself.
- `~'name` gives a symbol that isn't qualified, such as the name of a record's field.

The few primitive forms (`fn`, `let`, `if`, `match`, `loop`/`recur`, `def`, `quote`
and the concurrency forms) are built in. Most others, including threading macros,
are ordinary macros.

### 3.9 Rules for every kind of value

These hold for each type in the language, and for each one that is added to it: scalars,
type constructors, types of the library, and whatever WIT or the runtime brings. A new
kind of value isn't finished until it follows all of them.

1. **It prints.** `pr-str`, `str` and the REPL accept every value, and no type is an
   exception. Printing only looks at a value: it doesn't change or use it up, wait, suspend,
   or call imports. So a stream is printed without its items.
2. **It prints as source, if that can make an equal value.** The text is what a program would
   write. Anything else prints as `#<what it is>`, which no reader accepts. The text shows
   nothing of how a type is implemented.
3. **It reads back, or is rejected when compiling.** If the text is source, `read-string`
   makes a value from it that `=` finds equal, or the same key where a NaN is involved.
   Otherwise the type is an error at `read-string`, wherever it is inside another type. It is
   never an error only at run time.
4. **The REPL and `pr-str` agree.** They differ only in what the REPL cuts short and in the
   prefixes of constructors.
5. **It compares and hashes, or does neither.** `hash` works for exactly those types that `=`
   works for, and equal values have the same hash. Whatever has an identity, such as an atom,
   is compared by that. A type that can't be compared is an error when compiling.
6. **It has a type that can be written.** Messages and the REPL show that, and it can be
   used in an annotation.
7. **Its memory is accounted for.** Leak checks know what it refers to (section 11), and it
   says which category of section 4.1 it belongs to.
8. **It crosses WIT, or says why not.** Section 6.1 has its WIT type, or using it in an
   export is an error that names what to use instead.

| Values | Print as | Read | Compare and hash |
|---|---|---|---|
| Scalars, strings, keywords, `Syntax` | Source | Yes | By value |
| Records, flags, variants, `Option`, `Result`, tuples | Source | If their parts do | If their parts do |
| `Vec`, `Map`, `Set`, `Array` | Source | If their parts do | If their parts do |
| Atoms | `(atom 1)` | No, it would be another one | By identity |
| Weak references | `#<weak>` | No | By the atom's identity |
| Tasks | `#<task>` | No | By identity |
| Ends of streams and futures | `#<reader>`, `#<writer>`, `#<future>`, `#<promise>` | No | By identity |
| Buffers | `#<buffer>` | No | By identity |
| Resources | Their type, such as `#<http/request>` | No | By identity |
| `Shared` | `#<shared>` | No | By identity |
| Functions | `#<function>` | No | No |
| Dynamic values | Their protocol, such as `#<dyn Show>` | No | No |

Atoms are the one exception to rule 2: their text is source, but makes another atom.
Kinds of values that are planned get a row here when they are designed.

To keep these rules, the compiler's decisions about them name every type constructor and have
no default, so adding one doesn't compile until each is made. Tests in
`crates/abel-session/tests/text.rs` print and read random values of random types, and fail if
a scalar or a type of the library isn't among them.

## 4. Memory and ownership

### 4.1 Categories of value

| Category | Examples | Management |
|---|---|---|
| Plain | Scalars, records and variants of plain values | Copied; no counts |
| Counted | Strings, collections, closures, atoms, tasks, values containing these | Reference counted |
| Owned | WIT `own<T>`, stream and future ends, mutable buffers | One owner; moved, then dropped |

Counts are not atomic because an instance never runs Abel code in parallel.

### 4.2 Inferred ownership

Programmers write no lifetimes, and don't need to say what is borrowed. Lowering:

1. Decides whether each parameter is **borrowed** or **consumed**.
2. Inserts increments and drops, with each drop straight after the last use.
3. Turns final uses into moves.
4. Adds in-place update paths, guarded by a check that the count is one.

A function borrows a parameter if it only looks at it. Its caller keeps the value and drops
it after the call, if that was the last use. A local that names a part of something borrowed,
such as the rest of a list, is borrowed too, so a function that walks through a list counts
nothing. The analysis assumes that everything is borrowed and takes that back until nothing
changes, which also decides it for functions that call each other. Consumed are:

- what is returned, stored or captured as a whole.
- what the function could change in place if it owned it: arrays and strings that it adds to, and
  values whose parts it uses to make a value of the same type.
- parameters of functions that are called from outside or can wait.
- parameters that would make a loop of tail calls use more of the stack each time, because the
  caller would still have to drop something. Tail calls that can't lead back to the same
  function may become ordinary calls.

A value that is taken apart at its last use gives its parts away, so nothing is counted for
`(match tree (node left x right) (node (insert left y) x right))` as long as nobody else has the
tree. Its parts that live in a block of their own are read from there, and if nothing else refers
to the block, it is freed. The next block of the same size gets that memory, which costs a few
instructions more than writing to the block directly, but works no matter which code comes between.
Records are not in blocks at all, so `assoc` only changes locals. Arrays, and with them vectors,
maps and sets, check the count of each block that an update leads to, and write to it if it is
one. `swap!` takes the value out of the atom while its function runs, so that this works there too.

A component is analyzed as a whole. In a session any definition can be replaced, so only
local functions borrow there, and definitions consume all that they are given. A function
value consumes its arguments as well: if its function borrows them, a small wrapper drops them.

The rules in section 4.3 are only a check, and owned values are counted like all others. The
count of an owned value is one whenever its owner is the only one that uses it, which is what
lets `freeze` keep a buffer's memory.

Drop code is generated per layout. Dropping long structures must not recurse
without a bound, so recursive layouts use a work list: blocks that are waiting to be
freed are linked to each other.

Borrowing and taking parts can be turned off with an option of the compiler, so tests can compare
the results and the costs. For the programs in `tests/performance`, they save half of all changes
of reference counts, and 96% of the increments where trees are read and rebuilt.

### 4.3 Owned values

Ownership is visible in one place: using an owned value after it has been given away
is a compile error, which shows where that happened.

- `^:owned` before the name of a record or variant gives each of its values one owner:
  `(defrecord ^:owned Ticket [^s64 number])`.
- A record, variant or tuple containing an owned value is itself owned.
- A function takes over an argument if it gives it away in turn: by returning it, putting
  it into another value or passing it to something that takes it over. Otherwise the
  function only borrows it, and its caller can go on using it. This is inferred. When a
  session redefines a function that borrowed an argument as one that takes it over, callers
  that rely on that are reported as broken. The next section is about how types say this.
- `let` gives a value another name. A `match` or a field access can take a part out,
  after which the other parts can still be used.
- A value that is given away in a loop must be new each time, or be what `recur` passes on.
- Persistent collections, arrays, atoms, lazy values and ordinary closures can't hold owned
  values. `par` and `spawn` bodies can capture them, because those bodies run once, and
  take them over. The body of `with-scope` can borrow them. A task whose result is owned is
  itself owned, and `join` takes it over.
- The value of a `def` can be borrowed but not given away.
- A generic function can be used with owned values if its code treats them correctly. This
  is checked for each type it is used with.
- An owned value is dropped straight after its last use, like any other.
- `(share x)` turns an owned value, such as a resource, into a counted `(Shared a)`, which
  can be stored and passed around freely. `@shared` borrows what is inside, as in
  `(http/fields.get @shared "accept")`. Giving that away is an error. It is dropped with the
  last reference.

### 4.4 Ownership in types

Whether a function takes over or borrows an argument with one owner is shown with its type.
Where there is a body, that is inferred. Where there is none, the type has to say it:

```clojure
(defn each-line [^(Fn [^:borrow http/fields string] unit) f ^http/fields headers] ...)

(defn copy-into ^unit [^:borrow ^Source from ^:take ^Sink to] ...)

(defprotocol Store
  (put ^unit [^:borrow ^Self store ^string key ^string value])  ; borrows the store
  (finish ^unit [store]))                                       ; takes it over
```

- **`^:borrow` marks a parameter that is only borrowed.** It is a tag beside the type and not part
  of it, and can be written for a parameter in a `Fn` type, a method or a `defn`, and nowhere
  else: a result, a field or a type argument always owns what it has. A plain `T` in a `Fn` type
  or a method is taken over, unless a body says more. For a `T`
  without a single owner, the tag means nothing and is allowed, so generic code can use it:
  `(Fn [^:borrow a] b)`.
- **A function that borrows fits where one that takes over is expected**, but not the other way
  round. This costs nothing at run time, because a function holds a reference of its own to what
  it borrows, so all calls work the same way (section 4.2).
- **In a `defn`, `^:borrow` is a promise.** Giving the parameter away is then an error in that
  function, and not in those that call it. Without it, a public function is inferred like any
  other, and its type shows the result: `name-of : (Fn [^:borrow item] string)`. Whoever maintains
  a library sees a change there, and can fix it with an annotation.
- **`^:take` marks a parameter that is taken over**, even if the body only borrows it. It goes on
  the parameter too, as others of the same function may differ. In a `Fn` type or a method it is
  allowed, but says what holds anyway.
- A function that calls its parameter gets a requirement if it needs one:
  `(defn twice [f x] (f x) (f x))` works for an `x` with one owner if `f` borrows it. This is
  inferred together with what the function takes over, by the same pass. If the types are
  known, the function's type shows it: `(Fn [(Fn [^:borrow Token] s64) ^:borrow Token] s64)`. For
  a function that works with any types, this depends on those it is used with, so its type shows
  only what was written.
- An implementation of a method may borrow what the method takes over. If it gives away what the
  method borrows, that is an error in the implementation, with the declaration as a second place.
- What is known about a function value stays with it in locals, records, options, results,
  tuples and what functions return. If it goes through a collection, an atom or a type
  variable, it counts as one that takes over its arguments. A record with an annotated field
  keeps it there.
- WIT says the same with `borrow<T>` and `own<T>`, so imports and exports need no annotations.
- An error names both places: where the callback is given and what gives its argument away, or
  where the value is used again and which parameter took it.
- There are no lifetimes. A borrowed value can't be returned, stored or captured by a function
  value that stays, which is the present rule for every borrowed parameter. A type such as
  "borrowed from this argument" isn't planned; `share` is the way out.

The modes aren't part of type inference. Types are equal if they differ only in these, and the pass
that checks owners compares them afterwards. This keeps inference as it is, and errors about
owners separate from those about types.

Both are keywords because `^name` is always a type: `^borrow` would be a type variable. `^:name`
is a property, like `^:export`.

Writing `@T` for a borrowed `T` was considered. `@` dereferences, which is something code does to a
value, and a type would have used it to say how an argument is passed.

Requiring an annotation on every public function was considered. It would make types with one
owner the only ones that need annotations, and most functions only borrow. As code from other
projects is compiled from source, a change that breaks a caller is always found when compiling.

### 4.5 Cycles

Strict immutable data can't form cycles; atoms can. A cycle leaks. The compiler
warns when an atom's type could reach itself, including through a function type,
and `Weak` references break cycles. REPL and test sessions can report live
allocations by type.

`(weak atom)` is a `(Weak a)`, and `(upgrade reference)` gives the atom, or `none` once it is
gone. As values are dropped after their last use, an atom that only a local refers to is gone
after that local's last use, which can be before the end of its scope. Only atoms can be
referred to weakly, because nothing else can be part of a cycle or has an identity.

An atom and its weak references share a counted block that holds the atom's address. The atom
makes it when the first weak reference is needed and clears it when it is freed. After a trap,
the repair of the heap does that. This takes two words in each atom, which a component only
has if something in it calls `weak`. In sessions they are always there, because later
definitions can ask for them.

The warning is given at the type through which the atom leads back to itself. It isn't given
if a `Weak` is on the way. `(defrecord ^:cyclic Node …)` turns it off for that type. Closures can
form cycles that no type shows, so those are left to the reports of live memory. Warnings
never stop a build, and only definitions of the program itself get them.

`:repl/memory` lists what is in a session's memory by type, with resources and the ends of
streams apart, and what changed since `:repl/mark`. It also finds values that refer to each
other in circles, whether something still uses them or nothing does. It follows references
from the session's definitions and tasks, as leak checks do. What these don't reach has no
known type, so there any word that is a block's address counts as a reference.

### 4.6 Layout

- Counted objects have a header of two words before the payload: the size of the block with
  three flags, and the count. Pointers refer to the payload. A count of zero marks a literal,
  which is never freed. In sessions and checked builds a block also ends with a number for its
  type, so that leaks can be named.
- In locals and between functions, a value is the list of core values into which the
  canonical ABI would flatten it.
- A field whose type contains the record or variant itself is a pointer to a counted
  block. WIT has no such types, so this affects no interface.
- Strings and arrays are a pointer and a length, so records in memory match the
  canonical ABI's layout.
- A map is its size and a pointer to a block with the root of its tree. That is as much as a list,
  so what has maps in it also matches, once these are converted (section 6.1). The root was part of the
  map before, which took 28 bytes. The block costs an allocation for each new map, and 4.5% more
  instructions in a program that does nothing but update them.
- `cabi_realloc` reserves space for the header. Abel can therefore adopt strings and
  arrays received from the host without copying them.
- An atom is a pointer to a counted block with an `Option`, which is `none` while `swap!`
  works on the value.
- A closure is a function-table index and a counted environment, which starts with the
  index of its drop function. A local function that is only called needs neither: what
  it captures is passed as arguments, so a recursive one doesn't refer to itself.
- A dynamic value is a function-table index and an environment too. The methods of an
  implementation are in consecutive places of the table, and the index is that of the first, so a
  call adds the number of the method. All of them find the value in the same environment. That
  needs no table of methods in memory, and a method can be taken out as a function value by
  counting the environment once more. A module for a session adds such places for the dynamic
  values that it makes, and never changes them. What is there calls the current implementation.
  Before, a dynamic value was a record of closures, each with an environment of its own. With
  five methods, making one took five allocations instead of one, and a loop that calls three of
  them took half as many instructions again.
- The allocator keeps freed blocks of up to 448 bytes on a list for each size, which makes most
  allocations a few instructions. It joins larger ones with their free neighbors at once, and
  finds and splits them with eight bins for each power of two, so at most a ninth of a block is
  unused. Before memory grows, all small free blocks are joined too. Memory that a program
  freed is therefore available for every size, and a service that runs for a long time needs
  no more than at its busiest moment, except for gaps between blocks that are still in use.
- An array or string that grows in place gets room for half as much again.
- The allocator is written in WAT, and the compiler copies only the functions a module needs,
  about 1 KB. Its state is in the first 1176 bytes of memory, which lets every module of a
  session use its own copy. `runtime/layout.rs` says where everything is in the blocks that the
  runtime shares with the compiler and the session. The WAT uses the same constants by name.

## 5. Asynchronous execution

### 5.1 Direct style

A call that may suspend looks like any other call. There is no `async` or `await`.

```clojure
(defn load-page [id]
  (let [user (fetch-user id)]            ; may suspend
    (par [posts (fetch-posts user)       ; run together, wait for both
          prefs (fetch-prefs user)]
      (render user posts prefs))))
```

Whether a function may suspend is part of its type. It is inferred from the function's
body, starting from WIT `async func` imports. Higher-order functions are
generic over it, so there is one `map`, specialized for each case.

Function types have a part for this, next to the result, and it can be a type variable.
Each call adds a lower bound for the function that contains it, and the least solution is
chosen:

- `(~> r)` as the result of a function or of a function type says that it may suspend. A
  function that never does fits where one may, because each mention of a function as a
  value gets a type of its own.
- `r` alone promises that it doesn't. A parameter `^(Fn [a] b)` therefore takes only
  functions that can't suspend, and in a function with a plain result, so do unannotated
  parameters that it calls.
- Without annotations, a function may suspend if anything that it calls may, including
  the functions that it is given. No syntax says so; the REPL shows it.
- An error shows the calls that lead from the promise to what suspends.

Such functions wait anywhere, in components and in sessions. Computing the value of a `def`
can suspend at the REPL prompt, but not in a file, because a component's values are
initialized before it can wait.

### 5.2 Controlling interleaving

State can change under a task only while that task is suspended. Suspension is
therefore made easy to see and to forbid:

- The REPL, error messages and editor tooling show which functions and calls may
  suspend.
- `(atomic body...)` is a compile-time check that its body can't suspend. It has no
  runtime cost: it compiles to the same code as `do`. The check covers what the body calls.
  A function that is only made there may suspend when it is called elsewhere.
- Functions given to `swap!` are checked in the same way.

### 5.3 Structured tasks

Calls run in order unless the program asks otherwise.

- **`(spawn body...)`** starts a task and returns a handle to it, a `(Task a)`. The body
  captures what it mentions, as `fn` does, and owned values move into it.
- **The task belongs to the innermost scope that is running**, even if a caller opened
  that. `(with-scope (helper))` therefore makes sure that nothing `helper` starts goes on.
- **It runs at once until it first waits.** Since it can change state there, `spawn` counts
  as a call that may suspend. It is an error in `atomic`, in `swap!` and in exports that
  aren't async.
- **`(join task)`** waits for the result. A handle is an ordinary shared value: it can be in
  a collection and be joined more than once, and `(map join tasks)` waits for several. Only a
  task whose result is an owned value has an owned handle. The function that joins strings is
  `join` in `abel.string`.
- **`(cancel task)`** cancels it. `join` then traps, and `try-join` returns `none`. Since an
  import may take time to stop, `cancel` counts as a call that may suspend. A task that
  cancels itself goes on until it next has to wait.
- **A task that joins itself traps.** Tasks that wait for each other in a circle wait forever,
  which the REPL reports.
- **`?` in a body ends only that task**, whose result is then the failure. Ignoring the
  handle of a task that returns a `Result` is an error, so that no failure goes unnoticed.
- **`(with-scope body...)`** creates a scope. Leaving it cancels any tasks not yet joined.
- **Each async export has a root scope.** It is the exception: it stays open after
  the export returns its value, until its spawned tasks finish or the caller cancels.
- **`(par [a x b y] body...)`** runs its bindings concurrently and waits for all of them.
  They can't use each other's names. All of them start. If `?` fails in one, the enclosing function returns
  that failure and the others are cancelled. If several have failed by then, the first in
  the source counts.
- **`(pmap f coll)`** does this for a collection and keeps its order. At most `*pmap-limit*`
  calls go on at once, and the next one starts as soon as one ends. That is 16 unless `binding`
  changes it (section 3.7), and less than 1 is a trap. 16 is a guess: more than one, and few
  enough for most servers and for the files that a process may open. The number of processors
  doesn't matter, because the calls mostly wait.
  - The limit is for each `pmap`. If the calls use `pmap` too, both limits multiply.
  - A call that waits for that of a later item can wait forever, because the later one may not
    have started. Without a limit, it couldn't.
  - For no limit, bind the number of items.

`par` ends the scope of its tasks before the body begins, so the body is like that of `let`:
what it starts belongs to the scope around it, and `recur` works there.

The root scope is what lets an HTTP handler return a response while a spawned task
is still writing the body.

### 5.4 Cancellation

Cancellation arrives only at suspension points. The task's live values are dropped,
which releases memory and handles; pending reads, writes and calls are cancelled
first. `with-redefs` and `binding` put back what was there before.

`(defer cleanup...)` runs code of the program's own when the function or task that it is in
ends: after its result is known, when `?` returns early, or when the task is cancelled. It is
for what no value stands for, such as a change to an atom that must be undone:

```clojure
(defn with-turn ^(~> string) [url]
  (swap! active inc)
  (defer (swap! active dec))
  (fetch url))
```

- **It covers what follows it in the body.** So it must be where the rest of the body is the
  last thing that the function does: in the function's own body, or in a `let`, `do`, `when`,
  `if` or `match` at its end. Anywhere else it is an error, since it would seem to run at the
  end of the inner form. `recur` can't leave what it covers.
- **Several run in the opposite order**, the last one first.
- **It can't suspend**, which is checked like the body of `atomic`: a cancelled task has no
  time to wait. `?` can't leave it, because the function already has a result.
- What it names is kept until then. If it takes over a value with one owner, the rest of the
  body can only borrow that.
- A trap ends a component's instance, so nothing is cleaned up. In a session, a trap ends a
  task or form as if it was cancelled, so this runs, but only for functions that may suspend:
  the others keep no record of what they must do.
- A form at the prompt isn't a function, so it can't have one.

Memory, handles and pending calls need no `defer`: they belong to values, which are dropped.

### 5.5 Streams and futures

WIT `stream<T>` and `future<T>` are owned values with separate read and write ends.
Reads and writes move `Array` chunks, suspend for backpressure, and report the end of
the stream as `none`.

```clojure
(let [(tuple writer reader) (stream)]
  (spawn (write! writer (array 1 2)) (close! writer))
  (read! reader))                          ; (some (array 1 2)), and later (none)
```

| Form | Does |
|---|---|
| `(stream)` | Makes a `(Writer a)` and a `(Reader a)` |
| `(read! reader)`, `(read! reader max)` | Waits for items. `none` is the end of the stream |
| `(write! writer items)` | Waits until all are read. `false` if nobody can read any more |
| `(close! writer)` | Waits until all are read, and ends the stream |
| `(promise)` | Makes a `(Promise a)` and a `(Future a)` |
| `(deliver promise value)` | Gives the future its value, without waiting. `false` if nobody can use it |
| `(await future)` | Waits for the value, and traps if the promise is gone |
| `(try-await future)` | The same, but `none` if the promise is gone |

- A chunk has at least one item. How items are divided into chunks means nothing: the
  component model may join what was written separately.
- Dropping an end closes it. The end of a stream is therefore also the end of the scope that
  its writer is in.
- A write that is cancelled before anything was read is withdrawn. Otherwise the rest is
  still sent, by the next operation of the writer. Dropping the writer drops that rest.
- A read that is cancelled loses nothing: what came anyway is what the next read returns.
- Reading a future doesn't use it up, unless its value has an owner.
- In the component model a future can't be closed without a value. If a program drops a
  promise whose future another component has, that is a trap. If it was cancelled, the
  future stays without a value.

Only the ends that are read, `Reader` and `Future`, can be passed between components. They can
be in records, variants, options, results and tuples, but not in lists, or in other streams
and futures. An end that a component gives away can still have items that were read or written:
these are sent first, by a task of the call's root. That task goes on if the call is cancelled,
because the other component relies on it. An export that isn't `async` has no such task, so
there this is a trap.

`select` waits for the first of several operations:

```clojure
(select
  [items (read! reader)] (use items)
  [_ (time/sleep (time/ms 100))] (give-up)
  :default (do-something-else))
```

Each vector has a name and an operation, which can be any expression. They start in source
order, each as a task. The first that is done wins, the others are cancelled before they can
do anything more, and only then does the winner's body run. With `:default` nothing waits. The
bodies are in tail position, and `?` works in the operations.

CSP channels, `go` blocks and agents are not in the first version. They can be built
as libraries on `spawn`, atoms and futures.

### 5.6 Implementation

Suspending functions become state machines with their live values saved in heap
frames. Async exports use the callback ABI: they return to the host to wait and are
resumed with an event. Non-suspending functions remain plain WebAssembly functions.

In Wasmtime 52, component async is on by default, while stackful async, component
threading and core stack switching are off, and the first two are documented as very
incomplete. Direct style hides this choice, so Abel could move to one of them later
without source changes.

A function that may suspend, according to its type, takes its caller's frame as another
parameter. It returns zero once it is done, with its result in that frame. Otherwise it
returns the frame of the import that it waits for, and so does each of its callers, after
saving what it still needs in a frame of its own:

- A frame belongs to one activation of a function. It is allocated at the first call that
  may suspend, and reused for the later ones. It has the caller's frame, the place to
  continue at, room for the result of a call, and what the function saves.
- A tail call passes the caller's frame on, so loops written as recursion run in constant
  memory, whether they wait or not.
- An import has a frame while it is pending, or if it takes its arguments in memory. The
  frame holds them until the import has started, which is when it reads them.
- Several tasks can be active in one instance, each with its own frames. They share
  top-level values, such as atoms, and what they capture.
- When everything is done at once, nothing is saved, and no waitable set is made.

To continue, the innermost function is called again with its frame. It skips what comes
before the place where it left, loads what it saved, and goes on as if the call had just
returned. There is one copy of the code, so what follows a branch or is in a loop needs no
special treatment. When the function is done, its caller continues in the same way. This is
a loop in the callback, so it needs no stack. Cancelling goes through the same frames and
drops what each has saved.

What to save needs no analysis of its own. Once ownership is decided, the locals that the
rest of a function mentions are exactly those that still have a value. A call that may
suspend counts as an early return for this: what comes before it in the same expression
gets a local first, so that nothing is on the stack. All places in a function share the code
that saves and loads locals. That moves some that a place doesn't need, but the code for each
place would be long: a stream alone consists of ten values.

A function value is called in one of the two ways, according to its type. A function that
can't suspend, used where one may, gets a small wrapper.

**Tasks.** Each call of an async export, and each `spawn`, is a *fiber*: a block that ends the
chain of frames and gets the result. The scheduler is in `runtime.wat`, which describes all of
its blocks:

- A fiber belongs to a scope, which lists its fibers. The outermost scope is part of a *root*,
  of which there is one for each call of an async export, and one for a session. A root has one
  waitable set for all its fibers, made when one first waits, and a queue of those that can go on.
- A fiber also refers to what `binding` has bound in it. The code of a new one begins by taking
  over what is bound where it is started. Both only happen in a program that uses `binding`.
- A table says which fiber waits for the call with a given handle. Handles are small numbers.
- What must happen even if a task is cancelled, such as closing a scope, is a *guard*: a frame
  with a function to call at the end. The library is written with one internal function for
  that, `finally`.
- The `Task` that a program sees is an ordinary record of the library with an atom, which has
  the result or the fibers that wait for it. Joining a task of another export wakes a fiber in
  another root. The component model has no direct way to do that, so the root gets a future
  without a value, which is then written.

In a world derived from a program, the exports that may suspend are `async func`s.

A result is undefined until the call is done, so whatever follows references through
memory, such as the session's repair after a trap, must know that.

The prototypes add these rules for generated code:

- To cancel, first take the handle out of its waitable set, then cancel it.
- Arguments must stay in place until the call has started, and the space for its result
  until it is done.
- A cancelled call may already have returned, so its result must be dropped.
- Component streams can't be read and written by the same instance unless their
  elements are numbers. A stream whose two ends stay in one component is therefore
  implemented in Abel. It becomes a component stream only when an end leaves. If another
  component returns that very end to the one that writes, Wasmtime traps when it is read.

## 6. WIT and components

### 6.1 Type mapping

| WIT | Abel |
|---|---|
| Integers, floats, `bool`, `char`, `string` | Same names |
| `list<T>` | `(Array T)` |
| `option<T>`, `result<T, E>` | `(Option T)`, `(Result T E)`; nested options are preserved |
| `tuple<...>` | Tuple |
| `map<K, V>` | `(Map K V)`, converted at the boundary |
| `record`, `variant` | Record, variant |
| `enum` | Variant with no payloads |
| `flags` | A type of its own, stored as bits |
| `own<R>`, `borrow<R>` | Owned value, borrowed parameter; `(Shared R)` in lists and streams |
| `stream<T>`, `future<T>` | Owned read end |
| `async func` | Function that may suspend |

WIT's kebab-case names are already idiomatic in Lisp and are kept as they are. If a
case has the name of something else in its interface, it is written with its type, as in
`(http/error-code.timeout)`.

A resource's functions are written with its type, a dot and WIT's name, because several
resources often have a function of the same name. Its constructor has an arrow, like that of
a record:

```clojure
(let [headers (http/->fields)]
  (http/fields.append headers "accept" (bytes "text/html"))
  (http/fields.has headers "accept"))
```

The type is `http/fields`, also where WIT says `borrow<fields>`: what a function does with
its argument is inferred (section 4.3). An export whose parameter is a `borrow` can't give it
away.

In a list or stream, a resource is shared: `list<tuple<descriptor, string>>` is an
`(Array (Tuple (Shared descriptor) string))`. Values with one owner can't be in arrays, vectors
or maps, and what a program does with several resources is `map`, `doseq` and the like. Each
is dropped with the last reference to it, as usual. An array of them can also be given to
another component. After that the resources belong to that component, and using one of them
through what still refers to it is a trap. For a single resource, the compiler finds that
mistake.

Flags are made with the names of those that are there, and are otherwise used like a record of
booleans:

```clojure
(let [flags (fs/->open-flags :create :truncate)]
  (:create flags)                         ; true
  (assoc flags :exclusive (not again)))
```

They are written in the same way. A name that the type doesn't have is a compile error. In memory
they are the number that WIT defines, so they need no conversion. They can be compared with
`=`, but not matched.

What Abel can't pass between components yet is reported when it is used:

- `borrow` inside another type, such as `option<borrow<R>>`
- Streams and futures in lists, streams or futures
- Records and variants with resources in lists or streams, whose fields can't be both owned and
  shared. A tuple can be used instead.
- Lists with resources in streams or futures
- `error-context`, and lists of a fixed length
- Maps whose values have resources, streams or futures
- Resources that the program itself exports, in records, variants, streams or futures

An interface's types are the same Abel types wherever the interface is used, and values
cross the boundary in place: lists and strings that arrive are used where they are.

Maps are the exception. A WIT map is a list of entries, without an index, in which a key can occur
twice. It becomes a `Map` when it arrives and a list when it leaves, so programs have one type of map,
and `get` never searches through all entries:

- If a key occurs twice, its last value counts. That is the component model's rule, and what
  `assoc` does.
- The order of entries is lost, as in every `Map`. An interface that needs it has
  `list<tuple<K, V>>`.
- WIT's keys are integers, booleans, characters and strings. A program without a world that exports a
  map with other keys gets an error.
- A `Map` takes as many bytes as a list (section 4.6). Records, variants, lists and streams with maps in
  them therefore stay where they are, and only the maps are replaced.
- The items of a stream are still the program's while another component reads them. It reads
  lists that are made for this and dropped after it.
- A component that takes maps hashes their keys. So its world should import
  `wasi:random/insecure-seed`, as for other maps (section 3.5).

This was measured with calls from one component to another that pass 11 maps with short strings, ten of
them in a list of records, compared with the same as `list<tuple<string, string>>`:

| Entries in each map | Instructions with lists | With maps |
|---|---|---|
| 4 | 22,000 | 98,000 |
| 20 | 92,000 | 512,000 |
| 200 | 876,000 | 6,379,000 |

An entry costs 1,700 to 2,500 instructions for both components together, most of it for building the
map. Looking up a key in each map adds 13,000 to 42,000. A few small maps in a call are no
problem. If large ones that are only passed on turn out to be common, a `Map` can also hold the list
as it arrived until something looks at it. No program would have to change. `cargo test -p
abel-session --test components -- --ignored --nocapture maps_and_lists` repeats the measurement.

### 6.2 Imports and exports

```clojure
(ns hello.core
  (:require [shop.pricing :as p]
            ["wasi:http/types" :as http]))

(defn ^:export handle [request] ...)

(defn ^{:export "wasi:http/handler#handle"} serve [request] ...)
```

Imports share one list: a symbol names an Abel namespace and a string names a WIT
interface. An import becomes part of the component only if reachable code uses it.
Versions come from the project's WIT packages. Source gives one, as in
`"wasi:http/types@0.3.1"`, only when the project has more than one. Requiring a world by
its name gives access to the types and functions it has outside of interfaces. Anything
Abel doesn't support yet is reported only when it is used.

The WIT packages of WASI 0.3.0 come with Abel, so `"wasi:http/types"` needs no setup. A
project's own packages take priority. To compile against any other dependency, only its WIT is
needed. To run, something has to implement it: a component or the host.

The project names its WIT world, and exports are checked against it:

- `^:export` finds the function with the same name in the world. If several exported
  interfaces have one, the build fails and lists them.
- `^{:export "interface#function"}` chooses one, and allows a different Abel name.
- Exported functions get their types from WIT, so they need no annotations.

- `^:main` and `^:http-handler` export a function through one of Abel's libraries
  (section 6.4).

A program that names no world gets one from its exports and their inferred types.
Records and variants are included under kebab-case names, and a case that holds several
values holds a tuple in WIT.

A resource that a world exports is an ordinary record or variant with `^:export`. Its functions
have the names that they would have if they were imported:

```clojure
(defrecord ^:export Counter [^(Atom s64) value])     ; resource counter

(defn ^:export ->counter [start] (->Counter (atom start)))        ; constructor(start: s64)
(defn ^:export counter.get [self] @(:value self))                 ; get: func() -> s64
(defn ^:export counter.wait [self other]                          ; wait: async func(...)
  (swap! (:value self) + (await other)))
(defn ^:export counter.merge [a b]                                ; merge: static func(...)
  (->counter (+ (counter.get a) (counter.get b))))
```

- In Abel, a counter is a value like any other. It can be shared, stored and compared, and a session
  or a test calls these functions directly. Only state needs an atom.
- For other components, a handle holds one reference to the value. When they drop it, that
  reference is released, and the value goes away unless the program still has it. A value that is
  given out twice has two handles. A method borrows the value for its call, so it can suspend.
- The type can't have type variables or a single owner, because a handle and the program can have
  the same value. A field can hold something with one owner as a `Shared`.
- `^{:export "interface#counter"}` chooses the interface, as for functions.
- Only a named world can have such resources: WIT needs an interface for them, and nothing in a
  program says which one.

The compiler makes a second function for each export that has such a type. In it, the
type is a `Shared`, which is always one pointer; that is what the canonical ABI keeps for a handle.

### 6.3 Output

A build produces one core module, which `wit-component` wraps as a component. Output
is always validated. The core module uses only features Wasmtime enables by default:
multi-value, bulk memory and tail calls among them, but not GC, exceptions or threads.

### 6.4 Platform libraries

Every WASI interface can be used directly. On top of that, Abel has small libraries for what
most programs need. They are ordinary Abel code with names from Clojure and its popular
libraries, and only what a program uses becomes part of it. Others can be built on the same
interfaces.

#### Text: `abel.string`

It has the names of `clojure.string`, such as `split`, `join`, `trim`, `replace`,
`upper-case`, `lower-case`, `starts-with?`, `ends-with?`, `includes?` and `blank?`.

- Changing case follows Unicode, without rules for single languages. There are separate
  versions for ASCII, which are much smaller and are what protocols such as HTTP need.
  They are `upper-case-ascii` and `lower-case-ascii`. The tables come from Rust's, and only
  components that use them have them (about 8 kB for `upper-case`).
- `Σ` becomes `ς` at the end of a word, which here ends before any character without case.
  Unicode also looks past accents and apostrophes.
- Nothing uses positions of characters, because strings are UTF-8. `split-once` divides a
  string at the first match.
- There are no regular expressions. `split`, `replace` and the others take a string.
- Unlike in Clojure, `split` keeps empty parts at the end, so that `join` always undoes it.

#### Programs: `^:main` and `abel.cli`

```clojure
(defn ^:main greet [^(Array string) args]
  (println "Hello" (nth args 0)))
```

`^:main` exports the function as `wasi:cli/run`. The parameter can be left out. Returning
`unit` or an `ok` is success. An `err` is printed to standard error, and the exit status is
1. `abel.cli` has `exit`, for any other status, `arguments` and `env`: `(env "HOME")` is an
`Option`, and `(env)` a map. A function such as `exit`, whose result can have any type and
therefore never comes, fits wherever something else is expected, or nothing.

`print`, `println`, `prn`, `eprintln`, `flush` and `read-line` are in `abel.core`. WASI only
has asynchronous streams. **Printing doesn't suspend, and reading does**, because the host
takes output almost at once, but input can depend on a person.

- **Printing** offers its text to the host at once. What the host doesn't take yet is kept, and
  a task of its own hands it over. So printing can be used anywhere, also in `atomic` and in
  exports that aren't `async`, and other tasks go on.
- Printing waits only when more than 64 KB is left. The whole program then stops until less is.
  An export that isn't `async` can't wait in WASI. It loses such text, and the output says how
  many bytes were lost.
- `(flush)` waits until everything has been taken. A program marked `^:main` does that at its
  end, and `exit` does too. Text that is left when another export that isn't `async` returns
  comes with the next output.
- A program that traps can lose what the host hadn't taken yet. In `wasmtime run`, a terminal,
  a file and a pipe take everything at once.
- What different tasks print is never mixed within one call. If the output is closed, printing
  does nothing.
- **`read-line` suspends**, so other tasks go on, and an export that uses it must be `async`.
  It returns `none` at the end. What isn't UTF-8 becomes U+FFFD. A cancelled one loses nothing.
- Several values are separated by spaces, and written as `str` does. `prn` uses `pr-str`.
- The value of a `def` in a file and macros can't print or read, since both run where nothing
  can be imported.
- A project whose world is named must import `wasi:cli/stdout` and `wasi:cli/stderr` itself, or
  `wasi:cli/stdin`. Inferred worlds import what is used.
- In a session, printing uses the streams of `abel` directly, and nothing is ever left. While
  the prompt waits for a form, what is typed belongs to the prompt, and a task that reads goes
  on once a form runs. `abel.cli/exit` ends only the form.

Two alternatives were rejected. If printing suspended, it couldn't be used in `atomic`, in
exports that aren't `async`, or for cleaning up, and what was printed before a trap would be
lost more often. A separate function for debugging would need an import that only Abel's own
host has. Earlier, each function had a version that blocks and one that suspends; those had to
take over each other's operations, and blocking stopped all tasks for every slow write.

Waiting without suspending works by starting the operation and calling `waitable-set.wait`,
which Wasmtime 52 allows by default in async exports. The synchronous form of `stream.write`
needs a feature that is off by default.

#### Time and random values: `abel.time` and `abel.random`

```clojure
(defrecord Duration [^u64 nanoseconds])
(defrecord Instant [^s64 seconds ^u32 nanoseconds])

(time/sleep (time/ms 100))
(= (time/ms 1000) (time/seconds 1))       ; true
(time/plus (time/now) (time/minutes 5))   ; an Instant
```

- A `Duration` has WASI's precision, but a type of its own, so that `(time/sleep 100)` is an
  error and doesn't wait for 100 nanoseconds. It is a record and not a variant of units,
  because equal durations must be equal. It can't be negative.
- An `Instant` is wall-clock time, which can jump when the clock is set.
- A `Mark` is a reading of the clock that never goes back. `(time/since mark)` is the
  `Duration` since `(time/mark)`.
- `plus`, `minus`, `between`, `before?` and `after?` calculate and compare. `(between a b)` is
  `none` if `b` is before `a`.
- `(time/format instant)` gives text such as `2026-12-30T17:00:00Z`. Calendars and time zones
  are left to other libraries.
  A part of a second has 3, 6 or 9 digits.
- `ms`, `seconds` and `minutes` take a `u64`, so other numbers must be converted: `(u64 n)`
  fails for a negative one.
- A timeout is a `select` with a `sleep`.
- `abel.random` has `rand`, `rand-int`, `rand-nth` and `shuffle`, from WASI's secure source.
  Every result of `rand-int` has exactly the same probability.

#### Files: `abel.fs`

The names are those of `clojure.core` and `babashka.fs`:

```clojure
(fs/spit "data/greeting" "Hello")
(fs/slurp "data/greeting")                ; (ok "Hello")
(doseq [entry (? (fs/list-dir "data"))]
  (println (:name entry)))
```

- A program only sees the directories that it is given: `--dir data` in `abel run`, `repl`,
  `test` and `wasmtime run`. A path is looked up in the innermost of them, and one that leads
  out of it, also through a symbolic link, is an error value like any other.
- Everything that can fail returns a `Result`. Its `Error` has the path and WASI's `error-code`.
- Everything suspends, so other tasks go on. There are no blocking versions.
- `slurp`, `slurp-bytes`, `spit` and `append` read and write whole files. What `spit` and
  `append` write can be a string, bytes, a `(Reader u8)`, or any type that implements the
  protocol `Content`. A stream is written as it comes, without keeping all of it.
- `(fs/reader path)` is a stream with WASI's future, which tells whether the stream ended
  because the file did.
- `list-dir` returns WASI's entries ordered by name.
- `copy`, `move`, `delete`, `delete-tree`, `create-dir`, `create-dirs`, `stat`, `exists?`,
  `file?` and `directory?` do what they say. `delete-tree` doesn't follow symbolic links.
- Anything else, such as reading from a position, is in `wasi:filesystem/types`.

#### Network: `abel.net`

```clojure
(defn echo [^net/Connection client]
  (match (net/receive client)
    (ok (some bytes)) (do (net/send client bytes) (recur client))
    _ unit))

(net/serve (? (net/listen "127.0.0.1" 7000)) echo)
```

- A `Connection` is an ordinary value: one task can receive while another sends. It closes with
  its last reference. **Cancelling the task that has a connection therefore closes it.**
- `connect` takes a name or an address, and tries each address that the name has.
- `receive` returns `(ok (none))` once the other side has finished. `send` takes a string or
  bytes, and waits until the system has taken them, so a slow receiver slows the sender down.
  `finish` ends only the sending half.
- `serve` calls a function with each connection, in a task of its own, and calls `finish` when
  that returns. Cancelling `serve` closes the server and all of its connections. `accept` waits
  for one connection. With port 0 the system chooses a port, which `local-address` has.
- `open-udp`, `send-to` and `receive-from` exchange single messages.
- `lookup` finds the addresses of a name. Addresses are WASI's own types, and `address->string`
  shows them.
- Errors are WASI's `error-code`. That of a name lookup has another type, and is converted.
- The options of sockets, such as keep-alive, are in `wasi:sockets/types`: `(:socket connection)`
  is WASI's `tcp-socket`.
- There is no encryption, because WASI 0.3.0 has none for sockets. `abel.http` has it.

#### HTTP: `abel.http`

It follows Ring. A handler is a function from a request to a response, both of them records:

```clojure
(defn ^:http-handler app [^http/Request request]
  (match (:uri request)
    "/" (-> (http/response "Hello") (http/content-type "text/plain"))
    _ (http/not-found "No such page")))
```

- `^:http-handler` exports the function as `wasi:http/handler`, which `wasmtime serve` and
  other hosts call. It can also mark a `def` whose value is a function, such as the result of
  middleware. A handler can also return a `Result` whose error is WASI's `error-code`.
- Requests and responses are ordinary values, so a handler can be called at the REPL and in
  tests: `(app (http/->request :get "/users?id=1"))`. `->request` takes a URL or only a path,
  and is also how requests for the client are built.
- A request has `:request-method`, `:uri`, `:query-string`, `:headers`, `:scheme`,
  `:server-name`, `:server-port` and `:body`. WASI doesn't tell the client's address, so there
  is no `:remote-addr`. A response has `:status`, `:headers` and `:body`.
- `response`, `redirect`, `created`, `not-found`, `bad-request`, `status`, `header`,
  `content-type` and `get-header` are as in `ring.util.response`.
- Headers are a map from names in lower case to a `Vec` of values, so one can occur more than
  once.
- `Body` is a variant: nothing, text, bytes or a stream. The protocol `Content` decides what
  can become one: strings, `(Array u8)`, `(Reader u8)`, which streams, `unit`, and any type that
  implements it. Text and bytes set `content-length`. A body that came in can be passed on
  without reading it.
- `body-string` and `body-bytes` wait for a whole body, and `body-reader` takes it as a
  stream. The first two return a `Result`, because a connection can break in the middle.
  A stream can be read once.
- A task that a handler has spawned can go on writing to a stream after the response has been
  returned.
- Middleware is a function that takes a handler and returns one, named `wrap-…`.
- The client is like `clj-http`: `get`, `head`, `delete`, and `post`, `put` and `patch` with
  the content after the URL. `request` sends any request. There is no map of options as in
  Clojure, since a record has all of its fields: headers are added with `header`. Every status
  is `ok`, and an `err` is WASI's `error-code`. Requests made in several tasks run at the same
  time. A timeout is a `select` with a `sleep`.
- `abel run`, `abel repl` and `abel test` refuse outgoing requests without `--http`: those fail
  with `HTTP-request-denied`.
- `query-params` reads what follows the `?`, where the last one of a name counts. `url-encode` and
  `url-decode` are for parts of an address.
- Trailers are only in WASI's own interface. Forms, cookies and serving files are left to other
  libraries.

Interceptors, as in Pedestal, and routing can be libraries on either level.

#### JSON: `abel.json`

`read` makes a `Json` of a text, and `write` a text of anything that implements `ToJson`.

- A decoder is a function from `Json` to a `Result`. `as-vec`, `as-option` and `as-map` make one of
  another. A `Problem` has the place of what is wrong, such as `items[2].price`.
- `(defjson Item [^string name])` defines a record with both directions. The decoder has a name,
  `Item-from-json`, and isn't chosen by the type that is expected: a method of a protocol is found by
  its arguments, and here only the result tells.
- For a record that exists already, such as one from WIT, `defjson` makes two functions. Its fields
  must be written again, since a macro only sees code. The compiler checks them. `write` doesn't know
  such a record, because a protocol can only be implemented where it or the type is defined.
- Whole numbers that fit are an `s64`, and all others an `f64`. There is no conversion for `u64`, which
  other parsers of JSON would round. The names in a map are sorted, so that equal maps give equal text.
- It passes all cases of JSONTestSuite that are decided, and refuses more than 100 levels.

## 7. Compiler

```text
source → reader → macro expansion → name resolution → type and suspension inference
  → typed IR → specialization → lowering (known functions → borrowing → ownership
  → suspension) → Wasm → component
```

- **Typed IR** has a concrete type for every expression. A generic function is kept as
  resolved source with its inferred type. Specializing it infers it again and fills in
  the type variables, so later stages never see one. Inferring again is cheap: about 25 µs for
  each copy, and 5 ms of the 140 ms that it takes to build the HTTP "hello" with its 182
  copies. Keeping typed code with type variables in it would save less than that.
- **Specialization** creates a copy for each combination of types. Only reachable code is
  specialized, which also removes dead code. A copy that needs ever larger types is an
  error. In a finished component, functions with the same code become one, also if they call
  each other. Most of those are copies for types with the same layout. Functions that can
  fail in different places stay separate, so that failures can be explained.
- **Known functions** are followed from where they are made to where they are called, in components
  only. Calls of them are direct, a function that is given some is copied for them, and small code
  takes the place of a call, as does that of any size if there is only one call. Code usually gets
  smaller, because the copies replace the functions that they are made from, and function values
  with what they capture disappear. Copies stop when those for one definition, or for the whole
  program, reach a limit, and calls go through function values from there on. Functions that wait
  aren't copied. Failures in copies of the library's code are still explained with the
  program's own.
- **Lowering** starts from typed IR that knows nothing about memory, which is what a definition
  keeps. It happens when a module is made, for what that module needs, so its passes can
  look at the whole program. Ownership runs before suspension lowering, so saved frames have
  known owners.
- **Tail calls** use Wasm tail calls. `loop`/`recur` becomes a Wasm loop.
- **Wasm locals** are cheap to ask for: the code generator gives each value, and each step of an
  operation, locals of its own. In components, a last pass over each function removes copies and
  values that nothing reads, and lets locals share a number if they are never needed at the same
  time. As a value can consist of many locals, this matters: without it the HTTP "hello" is about
  a quarter larger. Sessions skip it, because compiling must be fast there.
- **Order.** Functions that are called from most places get the smallest numbers, which makes
  those calls shorter.

Every stage keeps source spans. Diagnostics are part of the product: errors about
types, ownership or suspension must name the user's expression and explain the cause,
such as the chain of calls that makes a function suspend.

### 7.1 Crates

| Crate | Contents |
|---|---|
| `abel-syntax` | Reader, spans, syntax values |
| `abel-compiler` | Expansion through Wasm emission; no Wasmtime dependency |
| `abel-wit` | WIT resolution, type mapping, component output |
| `abel-session` | Wasmtime host for the REPL, macros and tests |
| `abel-repl` | The engine that the prompt and editors share; no terminal or connections |
| `abel-tools` | The linter and the language server |
| `abel-cli` | The `abel` binary |

The compiler reaches macros through a trait that `abel-session` implements. Versions
start from those Suss has proven together: Wasmtime 52.0.1 and the 0.258 `wasm-tools`
crates, with WASI 0.3.0, the version of the WIT packages in Wasmtime 52.

The runtime itself (allocator, counts, task scheduler) is small. The standard library
is written in Abel, in the namespaces `abel.core` and `abel.syntax`. It is checked when Abel
is built, with the namespaces that must be required, and `abel` starts from the result
(section 8.1). Those namespaces stay hidden until something requires them.

## 8. REPL

### 8.1 Session

`abel repl` is a native program embedding Wasmtime. A session owns one linear memory
and one function table. Each form goes through the normal compiler and becomes a small
core module that imports them. Nothing is replayed, so state persists and effects
happen once.

A session has **several Wasmtime stores**: one for session code, and others for components (WASI,
dependencies and generated adapters, section 8.3). Wasmtime disables a store that contains
components after any trap, so with one store, an overflow at the prompt would end the session.

**The compiler gives a running session patches.** A patch is data: the module to add, which slots of
the table and which globals it fills, what to run, and what must be known about types that are new.
The part that runs the code (`runtime.rs` in `abel-session`) knows nothing else about the program. It
returns values without the names of their constructors, and says where a trap was. The other side
turns that into text. Builds with debug assertions, and so the tests, write each patch to bytes and
apply what they read from these.

The compiler is ahead while a patch is applied. If the patch fails, the compiler goes back to the
definitions before it, and the runtime puts back the functions that were in the table and the values
that were replaced. So old values are dropped last, when nothing can fail any more. Two things stay:
values of the library, because tasks that go on can use them, and the numbers of slots, globals and
types, which are never used for something else.

**An engine evaluates for everybody.** `Engine` in `abel-repl` has the only loop that reads forms and
evaluates them. The prompt and editors are its clients: they send requests, and get events that are
data, such as a value with its type, or a diagnostic with its places and the lines there. They decide
how that looks.

- The engine does one request at a time and lets tasks go on between them. Only an interrupt doesn't
  wait, and it stops nothing that another client started. Ctrl-C at the terminal does: whoever
  waits there may be waiting for an editor's code.
- Each client has its own namespace. `*1` is the same for all.
- A request says whether to go on with the next form after one fails. The prompt does, and editors don't.
- The terminal gets its events on the engine's thread. Others get them through a queue, and the session
  never waits for them. A client that is 64 MB behind is disconnected, and what it was evaluating is
  stopped.
- What programs and components write is an event too, for the request that led to it. What tasks write
  between requests belongs to none.
- Input is that of the client that started the session. Programs get a line at a time, so that what
  they don't use is there for the next. What others start sees the end of input, each time anew.
- `abel test` uses a session without the engine.

**What happens is in a log** (`log.rs` in `abel-repl`). Each event has a position, a time, and the client
and request that led to it. A form is there before it is compiled, and again before it runs. Questions,
such as for a type, change nothing and aren't in it.

- A client that subscribes gets the events of all clients. If it was disconnected, it gets those after
  the last position that it saw, or learns that some are gone: 64 MB stay in memory, and old output is
  dropped first.
- Each answer to a subscriber has the revision, which is the number of the last change of definitions.
  A request can name the one that it expects, and isn't done if there is a later one.
- `abel repl --log` also writes the events to `.abel/sessions`, a line for each, and the patches next to
  them. Only the user can read these files. They have all that is typed and printed, so nothing is
  written unless it is asked for. `abel log` shows them.
- If the process is killed, the log says what was running. That is never evaluated again by itself,
  because it may have had effects.

**A session can be replayed** (`journal.rs` in `abel-session`, `replay.rs` in `abel-repl`). With
`abel repl --log=effects`, the log also has what came from outside. `abel replay` compiles the forms and
files of the log again, and answers from it.

- All that the code of a session learns from outside are the results of the host's functions, what these
  write to its memory, and which of its calls ended. Each of these is an effect in the log, in order. A
  stream or resource is only a number there, so a replay needs no components.
- Blocks are allocated again, and not copied, so that the allocator has the same state.
- The host also decides something by what happened to components: which tasks lost what they waited for,
  and when it cleans up. Such a decision is an effect too.
- Code can be interrupted anywhere. After that, the log has all memory that isn't zero and all globals,
  and the replay starts there. So an interrupted form can make the log as large as the session.
- No code runs while a form is compiled. So an interrupt is looked for just before the code starts, and is an
  effect of its own.
- An effect has to be exactly what the session asks for. Otherwise the replay stops and says what each of
  them was. It never asks the real one instead. It also compares the code of patches, so another version
  of Abel can say that it isn't the same.
- Output isn't compared, since it follows from the rest.
- Images aren't in the log. A replay makes those again that an undo or fork needs.

**A shadow says what component the session would make** (`shadow.rs` and `draft.rs` in `abel-repl`). The
prompt allows more than a file, such as a `def` that calls an import. Without the shadow, that would only
be found out by `abel build`.

- A thread keeps the files that would have the session's definitions: those that were loaded, with what
  was typed in the place of what it replaces, or at the end. Each form that defined something goes there.
- After a change, it compiles these files from the start, with a compiler of its own and as `abel build`
  does. So there are no second rules, and it can't touch the session. That takes 20 ms for a small
  program. It starts when nothing has changed for 100 ms, so that it doesn't compete with forms that follow
  each other. If more changes came meanwhile, only the last one counts.
- At a terminal, a problem in a form that was typed is shown, once. The session shows itself which
  functions a change breaks, so these aren't shown again. `:repl/shadow off` stops all of that.
- `:repl/build` shows all problems or the size, and which definitions differ from the files. With a path, it
  writes the component. For the same definitions it has the same bytes as that of `abel build`, which
  a test checks with the corpus.

**An image is enough to go on from a position** (`image.rs` in `abel-session`). It has memory, all
globals, what the compiler knew, and which steps made the code. Restoring makes another store and
repeats the steps, without running code. That makes the same globals in the same order, and then they
get their values.

- Modules of sessions export all their globals, also those with the addresses of string literals.
  Otherwise a copy would make the literals again.
- A patch that failed is a step too, since tasks can use its functions. The step says which slots of the
  table got back what they had.
- Images share pages of memory that are the same, and compiled modules.
- The lists of definitions, globals and steps aren't shared. They are most of an image of a small session,
  about 200 KB, and grow by about 100 bytes with each form. So they count for the limit below.
- **An image has no tasks, streams or resources.** But values can have the numbers of tasks, such as what
  `spawn` returns. So the tasks of a copy are cancelled, which puts these values right. Meanwhile it is cut
  off: no import works, and output is dropped. So nothing outside notices that there is a copy.
- Revisions, and the numbers of streams and resources, never mean two things in one session.

**After an undo, the components go on as they are.** Otherwise, taking back a typo could cost an open
connection. An image notes the serial numbers of the streams and resources that there are. Those that
are still there stay valid, and newer ones are closed.

- What a component did stays done. So a stream goes on after what was read from it, and one that has
  ended stays at its end.
- The branch that was left loses what went along. If somebody goes back to it, its components start again,
  and the prompt says how many streams, resources and tasks are lost.
- The store of the host's functions has no state besides handles. If the restored values need none of them,
  and no component shares it, it stays with the old branch, so that tasks that wait for a timer go on
  after a switch back.
- A fork always starts its own components, since two sessions can't have the same handles.

**Branches** (`branches.rs` in `abel-repl`) each have a store of their own, and except after an undo
their own components. The session switches between them. The engine makes an image before each form if
memory has less than 16 MB. Above that, making them takes at most a twentieth of the time. All together
have at most about 256 MB, and there are at most 1000. The oldest go first.

- An undo starts a branch from the image before the last form. Undoing again without evaluating anything
  doesn't leave a branch behind.
- Between requests, only the tasks of the owner's branch go on.
- HTTP requests go to the branch that the session is in. One that a paused branch was answering waits.
- The shadow remembers the files that there would be at each revision.

An interrupt can come between any two steps of the library's code for printing. What was being written
then is given up, and the next text is printed as always.

The build script of `abel` compiles the library with the compiler itself and embeds three
things, so that starting involves no compilation:

- **The state of the compiler** after it has checked the library, with the typed form of all
  functions. It has 1.6 MB and is read in about 5 ms, while checking the library takes 45 ms and
  the namespaces that must be required up to 60 ms each.
- **Native code** for a baseline processor: a module for each namespace, those of the library's
  macros, and the adapters for the functions of WASI that the library uses. A session
  loads each when something first uses it. Its code calls the library through the table, as it
  calls everything.
- **The WebAssembly of all that**, by which native code is found. If there is none, or Wasmtime
  rejects it because of its version or the processor, the WebAssembly is compiled instead.

A session calls copies of generic functions for the types that it uses them with. For the most
common types these come compiled: vectors, maps, sets and tasks of numbers, strings and keywords,
and what is often done with them. `library/common.abel` lists these uses, which were chosen by
counting the copies that the programs in `tests/corpus` need. Copies for other types are compiled
when a form first needs them, which takes a few milliseconds.

Nothing depends on what is embedded. A program that uses the compiler as a library, such as most
tests, compiles Abel's library when it starts.

### 8.2 Redefinition

Every session function has a table slot, and calls go through it. A slot's
signature never changes, which keeps running code type-safe:

- **Same signature:** the slot is replaced. Existing callers and closures see the new
  definition.
- **New signature or suspension:** the function gets a new slot, and its dependents
  are rechecked and recompiled. Any that no longer type-check are listed, and calling
  one reports the error.
- **Redefined macro, or code that one uses:** functions that use the macro are expanded
  and compiled again. Definitions that a macro made stay as they are until the use of the
  macro is evaluated again.
- **Redefined type:** this creates a new type. Existing values keep the old one, and
  messages distinguish the two.

Session functions use one fixed ownership convention, so editing a body can't change
how its callers must pass arguments. Code replaced during a session is retained until
reset.

### 8.3 Calling WIT imports

Wasmtime applies the canonical ABI only at component boundaries, but session forms are core modules.
So the session makes small components, **adapters**, and calls imports through them. An adapter
imports what the session wants, and its own functions take and return only bytes and numbers:

1. The host copies the arguments from session memory to one list of bytes, with all that they refer
   to. It knows layouts, but not values: it copies blocks, and notes where there are pointers and
   handles.
2. The adapter adds the address at which the list arrived to each pointer, and calls the import.
   Wasmtime lifts and lowers, and checks strings, characters and cases as for any component.
3. The adapter returns the address of the result in its memory. The host reads it there, through a list
   that covers all of this memory and isn't copied, and writes it to session memory in the same way.
4. The next call says which blocks were read, so that the adapter can use their memory again.

The session's code sees the same core signatures that the compiler targets in components, so one
compiled form works in both.

An adapter also does what the host can't do through Wasmtime's API:

- **It calls functions of the host.** Only components can.
- **It cancels calls.** It waits for either the result or a signal from the host, and cancels the call
  in the second case. If that comes before the call starts, the host drops what the call was given.
- **It makes, reads and writes streams and futures of any type,** and has the session's ends of them.
  The host's API needs the type of their elements when the host is compiled. An operation is a call
  like any other.
- **It has the session's resources.** So a function that borrows one gets it from the adapter directly.

The session knows each end and resource by a number of its own. So a number never means something else
after a component was started again. The session drops a resource as a component does, straight after
its last use.

**Each group of components has its own store.** Components that import from each other are in one group,
and so are those that share resource types. Each group has an adapter, and both are joined into one
component. The functions that the host implements have adapters too, one for each set of connected
interfaces. A trap disables one store, so it ends only what that store has. Two things limit this:

- Streams, futures and the host's resources can't leave their store. Components whose functions have
  them in their types therefore share the store of the host's functions.
- Components that depend on each other fail together.

A store that failed is started again when something next needs it. If the session's values refer to
streams or resources that are lost, the prompt says so. An import that nothing implements, or that has
another type, ends nothing, because it never runs.

An interrupt ends the form and not the components, as long as these only wait. Code that is still
running 100 ms after the interrupt is stopped, and then its store is lost.

Adapters depend only on types, so they are simple to generate, and their code is made with
`wasm-encoder`, as the compiler's is. Those for the host's functions that the library uses are
precompiled. Others are made on first use and kept.

Small calls take about 14 µs, or 17 µs if they are async, most of them for the way into the store. One
that takes and returns 1000 records takes about 0.2 ms, and bytes in streams pass at 1.2 GB/s.

A test compares the host's layouts of random types with `wit-parser`'s, and other tests pass random
values through built components.

Each of these parts can go once Wasmtime has what it stands in for. This is how things are in
version 52, and a test fails when the version changes, so that somebody looks again:

| Missing in Wasmtime | What it would make unnecessary | State |
|---|---|---|
| Calling a host function without a component | Adapters for the host's functions | `get_func` doesn't return one that a component exports again |
| Cancelling a call that the host has started | Waiting for the signal | Only by dropping the store. Planned as issue 11833 |
| Reading and writing streams of any type | The adapters' operations for them | `StreamAny` can be passed on and closed. To read one, its type must be known when the host is compiled |
| Going on after a trap in a component | Separate stores | A trap still ends everything in its store |
| A promise that a list stays a view of memory | Nothing. It is used, but not documented | Results are read through such a list. A test checks it |

For now nothing can be removed.

The session alternates between two phases: running session code, and running the event loops of all
stores of components together until a suspended task can continue. Results are written
to session memory only when their event is delivered. Session code uses the same state
machines as a component (section 5.6), and the session implements the built-in functions
of the canonical ABI that they need. An async import never returns at once in a session.

Components that import from each other are joined into one, in which each calls the others directly.
The host can't pass calls between them itself, because a host function can't enter the event loop
again while another call waits.

This lets the REPL load any WIT dependency, including another component. Session code
still has to agree with the canonical ABI about layouts, so every test runs as a component too
(section 11).

### 8.4 Behavior

- **What is printed can be read.** A value prints as source for it, with nothing after it. What
  isn't a value is a comment: `; add : (Fn [a a] a), where a is a number` for a definition, and
  `; in shop` for a namespace. Where there is no source, as for `#<function>`, and where parts of a
  large value are left out, as in `[0 1 #<98 more>]`, the reader rejects the text. So it is never
  taken for another value.
- **`(type form)`** shows the type of a form without evaluating it, and for functions whether they
  suspend. It is a part of the prompt and not a function, because types don't exist when a program
  runs. `*1` stays what it was. A definition with the name `type` takes its place.
- Types aren't printed with values, because the reader would take `3 : s64` for three forms. A text
  can stand for values of several types, but whoever needs to know can ask. Definitions show them,
  since inference can find something other than what was meant.
- `*1` is the value of the last expression. It is kept until the next one, or as long as a
  function that was defined with it.
- **`?` works at the prompt** outside of a function too. A failure ends the form and is shown, and
  a `def` keeps its old value. In a file this is still an error, since the value of a `def` has no
  function to return from.
- Suspending calls work at the prompt. The session runs the event loop until the form
  completes; spawned tasks continue in a session-wide root scope.
- A trap ends only the task that it happens in, and the form only if that is its own code or a
  task that the form is just starting. If an imported component fails, that also ends the tasks that
  wait for something in its store (section 8.3).
- If the input isn't a terminal, the session ends once its tasks do.
- Spawned tasks also go on while the prompt is idle. If one fails, that is shown before the
  next prompt. Ctrl-C at an idle prompt leaves them alone, and `:repl/cancel` cancels them
  all. `abel test` cancels those that a test leaves behind.
- Ctrl-C interrupts the running form. If the form is waiting for a call, that is
  cancelled, and the form cleans up as a cancelled task does. A second Ctrl-C stops waiting for
  that, and the component's store is started again. If the interrupt
  hits a task or a component instead, that ends as well, but never without the form.
- A `def` can hold a stream or future, and later forms can read it. They can't give it away
  or close it, because the name still owns it (section 4.3). A new definition of the name
  drops it. The component at the other end goes on only while the session waits for
  something.
- A trap or interrupt returns to the prompt and keeps the session. The host then frees
  what the form had allocated, by following references from the top-level values, and
  closes the ends of streams that nothing refers to any more. A trap inside a component also
  closes the streams, calls and resources of its store, which is started again. Using
  such a stream afterwards is an error. An atom interrupted during `swap!` is marked invalid until
  `reset!`.
- What most programs need works without asking: arguments, the standard streams, exit, clocks
  and random values. The rest is granted with flags, as in Wasmtime: `--env` for environment
  variables, `--http` for outgoing requests, `--net` for sockets, `--dir` for directories and `--read-dir` for those
  that can't be changed. If something is denied, `abel` names the flag that allows it. For
  files, the error itself does. An environment variable that isn't granted is one that isn't
  set, which nobody is told.

### 8.5 Serving from a session

`abel repl --serve` answers HTTP requests with the session's handler: the last function that was
defined with `^:http-handler`. People who know Clojure develop services in this way.

- The host gives requests to the session through an interface of Abel's own, `abel:serve`. What answers
  them is a task like any other (`library/serve.abel`), so tasks and the prompt get along as usual.
  While a form is evaluated, requests go on only when it waits.
- Each request has a task of its own. If one traps, only that ends, its client gets 500, and the prompt
  shows why. So a session is better at this than a component, where a trap ends everything.
- A function that is defined again counts from the next request on, since functions are called by name.
  If another function becomes the handler, the task that asks for requests is started again, because
  code that runs keeps what it was compiled for.
- `:repl/cancel` ends all tasks, and then the server starts again.
- Without a handler, requests wait until there is one.

### 8.6 Editors

`abel lsp` is a language server. `docs/editors.md` says what it does and how editors start it.

- It is in `abel` and shares the compiler, the formatter and the linter, so that an editor never
  says anything else than the command line.
- It asks for the analysis of a whole project after each change. That takes a fraction of a second,
  so remembering parts of it isn't worth the mistakes that could cause.
- The compiler notes what each name stands for. Finding uses by their text was rejected: it can't
  tell a local name from a definition.
- A renaming is tried first. The project is checked with the new name, and every name in it must
  still stand for the same.
- If there are errors, the server also checks the code without the definitions that have them.
  A compiler that goes on inside a broken definition would know more, but each of its parts would
  have to deal with code that makes no sense.
- It doesn't use a session. What was evaluated at a prompt can differ from the files, and an editor
  should show what is in those.

`abel repl --listen` lets editors evaluate code in the session of the prompt, and ask it for
types, definitions and completions. `docs/editors.md` describes the protocol.

- The protocol is Abel's own: JSON objects, one per line. nREPL was rejected. Its clients expect
  Clojure's answers and evaluate Clojure code to find out more, so few would work, and it has
  no place for types, suspension or errors with several places. Any language can read lines of
  JSON.
- Only programs on the same computer can connect, unless another address is given. They need a
  token from a file that only the user can read, because other users of the computer and web
  pages in a browser can reach a local port too.
- Requests and the prompt take turns, because a session does one thing at a time. An editor can
  interrupt only what it started.
- What a program writes goes to the editor that evaluates it. Tasks that go on afterwards write
  to the prompt.
- An edited file can be loaded again. Only what changed is evaluated, together with what depends
  on it, so that atoms keep their values. Two definitions are the same if they read the same,
  wherever they are in the file. If the file has an error, the session stays as it was.
- A file's removed definitions stay, because forms at the prompt might use them.

Types are only written after `^`, but there they look like code. A grammar for Clojure can't tell
them apart, so Abel has its own for tree-sitter, in which they are different nodes. Changing the
syntax to suit existing grammars was rejected: it already is Clojure's, which their structural
editing handles, and only the highlighting would gain.

### 8.7 Agents

`abel mcp` lets agents use a session over MCP (`mcp.rs` in `abel-cli`). `docs/agents.md` describes it for
users.

- It translates tools to the protocol for editors, also for a session of its own, which it reaches through
  pipes. So there is one way to use a session from outside, and agents can do nothing that editors can't.
- **MCP has no sessions** since version 2026-07-28: one process can serve several conversations, and what
  lasts between calls must have an explicit name. Branches are these names. Each call says its branch, and
  an evaluation without one starts a branch and returns its number. So there is no tool to switch. The
  process only remembers the namespace of each branch, and which branches it must close.
- `switch` moves all clients of a branch, so an agent that used it would take the user along. Instead, a
  request can name its branch, and the client goes there alone.
- A session of its own has an owner that does nothing, because the first branch must stay as it was.
- Results are text, as the prompt would show it. Agents read that better than JSON, and errors have their
  excerpts. The middle of a long result is left out.
- It joins only a session on the same computer. `.abel-repl` can be in a repository that somebody else
  made, and could otherwise send an agent's code to them.
- MCP is small enough to write without a library. Answers are checked against its JSON schemas by hand when
  it gets a new version.

## 9. Command line

| Command | Purpose |
|---|---|
| `abel repl` | Start a session, loading the project if there is one. `--listen` lets editors use it, and `--serve` answers HTTP requests with its current handler |
| `abel mcp` | Let AI agents use the session of `abel repl --listen` in this project, or a new one, over standard input and output |
| `abel run <file or component>` | Build if needed, then run the function marked `^:main`, with the arguments after `--`. `--invoke 'add(1, 2)'` calls another function |
| `abel serve` | Answer HTTP requests with the function marked `^:http-handler`, or with any component that exports `wasi:http/handler`. `--addr` says where, and is `127.0.0.1:8080` otherwise |
| `abel build` | Produce a component. `--sizes` shows which namespaces and definitions its code comes from |
| `abel check` | Type-check only |
| `abel test` | Run the tests of a project or file in a session. `--filter` chooses them by name |
| `abel lsp` | Help an editor, as a language server over standard input and output |
| `abel lint` | Find likely mistakes and needless code. `--fix` changes what it can |
| `abel fmt` | Format a project, or the files and directories that are named. `--check` only says what would change, and `-` formats standard input |

`repl`, `run`, `serve` and `test` have the same flags for what programs can use:

| Flag | Allows |
|---|---|
| `--dir data` | Reading and changing everything in a directory. `--dir /srv/data::data` gives it another name |
| `--read-dir data` | Only reading it |
| `--env NAME=value` | Seeing an environment variable. With only the name, it has the value that `abel` sees |
| `--http` | Outgoing HTTP requests |
| `--net` | Connections to other computers, name lookup, and listening |

Without them, a program has its arguments, the standard streams, clocks and random values.

`abel serve` is for trying a service, and not for running one that others depend on:

- It is a command of its own, though a component says what it exports. `run` does something until it is
  done, and `serve` answers until it is stopped.
- All requests have one instance, so that they share the values of atoms, as they do at the prompt.
  Those that wait go on at the same time. Wasmtime's own server can start several instances, and each
  has atoms of its own.
- A trap ends the instance, with all requests that are open in it: the component model has no smaller
  unit. It is explained, those requests get 500, and the next one starts a new instance.
- After Ctrl-C, open requests have two seconds.

The author decides where lines end, and `abel fmt` decides the rest: indentation, the space between
forms, and that no more than one line in a row is empty. It has no options, so that all Abel looks
alike and nobody has to discuss it.

- It never changes what code means. It checks that each time, by comparing everything but space.
- Names such as `let` and `match` indent their contents by two. In other calls, arguments are below
  the first one. If a call hangs, with its next line indented by two, it stays so, because long
  arguments need the room.
- In forms with pairs, a value on a line of its own is indented two further than what it belongs
  to. Otherwise a long `match` or `cond` doesn't show which of its lines are cases.
- It doesn't break or join lines. Where a line should end depends on what matters in it, which a
  formatter can't know.
- Macros of programs are indented like functions, unless their names start with `def` or `with-`.
  To know more, it would have to compile the code, but it must work while that has errors.

The Emacs mode and the VS Code extension have the same rules for indentation. A test compares them.

`abel lint` finds code that compiles but is likely a mistake, or that has a simpler form.
`docs/lint.md` has its rules.

- A warning that is often wrong teaches people to ignore all of them. So each rule must find nothing
  in Abel's library and examples that isn't worth changing, and is silent if it can't be sure.
- The compiler notes what each name stands for while it checks the code, and the linter asks that. It
  knows what macros do with names, and never guesses from text. What a macro of the program contains
  is only looked at where the compiler knows that it is code.
- Nothing can be configured, except that a comment turns a rule off for a form. What counts as a
  mistake shouldn't depend on the project.
- `--fix` only changes what can't be the sign of another mistake. An unused name can be, so that
  one stays until somebody looks at it.
- The compiler itself doesn't report any of this. While code is being written, much is unused for a
  moment.

A project is a directory with an `abel.edn` file naming its source paths, WIT
world and dependencies:

```clojure
{:paths ["src"]             ; where namespaces are found, "src" by default
 :test-paths ["test"]       ; where those are that only tests use, "test" by default
 :deps ["../pricing"]       ; other projects whose namespaces it uses
 :wit ["wit"]               ; WIT packages, as files or directories
 :world "demo:math/math"    ; can be left out if there is only one
 :components ["shop.wasm"]} ; implement imports
```

The namespace `shop.pricing` is in `shop/pricing.abel`. A file can also be built or run
on its own; then its `^:export` functions become a world with inferred types.

A project can use three kinds of local dependencies:

- **Other projects**, by their directories in `:deps`. Their namespaces can be required, and
  are compiled as a part of the program, so generic functions and macros work as usual. Their
  WIT packages, components and own `:deps` count too. Their worlds, tests and exports don't:
  `^:export`, `^:main` and `^:http-handler` mean something only in the project that is built. An
  exported function that others use as well needs annotations where its types came from WIT.
- **WIT packages**, for what the host or another component will implement.
- **Components**, in any language. They contain their WIT. In `abel repl`, `abel run` and `abel
  test` they run beside the program. `abel build` includes those that the program needs, directly
  or for another component, so the result only imports what none of them has. With
  `--no-components` it imports what they implement, for composing it elsewhere.

Conflicts are errors, because no choice between them would be right for everyone:

- A namespace that two of the projects have.
- WIT packages with different versions in different projects, or with the same version and
  different contents. The project that is built can settle the first kind: if its own `:wit` has
  all of those versions, each `:require` names the one it means.
- An import whose interface a component has only in another version. The component model
  would take these for unrelated interfaces, and the import would just be missing.

If several components have the same interface, the first one is used, and those of the project
itself come before those of its dependencies. There are no version numbers for projects, and
nothing is downloaded: a package registry is out of scope.

## 10. Performance

### 10.1 Goals

| Measure | Goal |
|---|---|
| `abel repl` to prompt, warm | Under 100 ms |
| Evaluate a small form | Under 20 ms |
| Core module for a scalar-only component | Under 2 KB, with no allocator |
| HTTP "hello" core module | Under 50 KB |

### 10.2 Measured

On the author's Mac (M3 Pro), on 2026-12-31:

| Measure | Result | Goal met |
|---|---|---|
| `abel repl` to prompt, warm | 15 ms | Yes |
| Evaluate `(+ 1 2)` | 0.5 ms | Yes |
| First use of `map` on a new record type | 7 ms | Yes |
| Core module for three scalar functions | 145 bytes | Yes |
| HTTP "hello" core module | 49.9 KB | Yes |

The first run of a new binary takes about a second, because the system checks it. In the HTTP
"hello", `abel build --sizes` attributes 9.4 KB to the two functions of the library that let the
host read streams and futures, 7 KB to moving and dropping values, 4.4 KB to `serve` and 4 KB to
the runtime. Types, imports and other parts that aren't code take 5 KB.

For context, on the same computer `suss -e '(+ 1 2)'` took about 5 s warm and 33 s on its first
run, and the installed Wasmtime CLI ran an empty core module in about 17 ms.

### 10.3 Checks

- **What is the same on every computer** is compared with recorded values by an ordinary test:
  the sizes, and for the programs in `tests/performance` the instructions, allocations and
  changes of reference counts that they need. A difference of more than 3% fails, also if it is
  an improvement, so that the recorded values stay close. `UPDATE_EXPECTED=1` accepts it, and the
  change of `measured.txt` shows what a commit costs or gains.
- **Time** is compared only with the goals, by `cargo bench -p abel-cli`. It takes the fastest of
  many runs, and more of them if a goal is missed, because other programs can only make it
  slower.

## 11. Testing

### 11.1 Tests of Abel programs

The namespace `abel.test` has what `clojure.test` has for the usual cases. It is compiled
only when something requires it.

```clojure
(ns shop.core-test
  (:require [abel.test :refer [deftest is testing]]
            [shop.core :as shop]
            ["demo:shop/clock" :as clock]))

(deftest ages
  (with-redefs [clock/now (fn [] 42)]
    (is (= 2 (shop/age 40)))
    (testing "in the future"
      (is (> (shop/age 41) 0) "still counts"))))
```

- `(deftest name body...)` defines a function without parameters and marks it with
  `^:test`. Tests can be in any namespace. `abel test` loads the source paths and the test
  paths; `abel build`, `run` and `check` never load the test paths, and the REPL does so
  only for a namespace that is required.
- `(is condition)` records a failure and goes on, with an optional message. It returns
  whether the condition holds. The arguments of `=`, `not=`, `<`, `>`, `<=` and `>=` are
  evaluated once and shown as `pr-str` writes them. For `=` the first is the expected one.
- `(testing "context" body...)` adds its string to the failures inside.
- A trap ends the test but not the run. After each test, memory must hold only what
  top-level values refer to, so a cycle that a program leaves behind is a failure.
- All tests share one session, so top-level atoms keep their values between tests.
- `abel test` exits with 1 if a test fails, if anything doesn't compile, or if `--filter`
  matches no test. At the REPL, failures are shown after the evaluation that caused them.

`(with-redefs [import function ...] body...)` replaces WIT imports, such as a clock or an
HTTP client, while its body runs. The functions are evaluated first and can be closures.
What was there before comes back after the body, or after a trap. Unlike in Clojure, only
imports can be replaced: other functions are called directly or specialized for their types.
It works in components too, where only the imports that the program replaces somewhere pay
for the check. Async imports can be replaced too, by functions that suspend or don't, and the
body can wait. Other tasks of the same component see the replacement meanwhile. It ends with
the body even if `?` leaves that for the enclosing function, or if the task is cancelled there.

That isn't enough for an HTTP client. A component can't read a future that it wrote itself unless it
holds only numbers, so an answer that the program makes for WASI's `send` can't be read by the same program.
`abel.http` therefore sends all requests with the dynamic `http/*send*`, and a test binds that to a
function from a `Request` to a `(Result Response error-code)`. Nothing of WASI runs then. It costs programs
that send requests about 200 bytes, and others nothing.

Failures are kept in an atom of `abel.test`, which the host reads after each test, so
checks need no import and work in any code.

### 11.2 Tests of Abel itself

- **Two paths, one corpus.** Each language test runs both in a session and as a built
  component, and the results must match. This is the main defense against errors
  in how a session calls imports.
- **Leak checks.** Every test that finishes normally must end with no live
  allocations or handles beyond those reachable from top-level values. In a session,
  every count must equal the number of references to the block. Random programs are
  checked in the same way, and compilers that are told to forget or repeat a drop must
  be caught.
- **Ownership comparison.** The corpus runs with naive and optimized reference
  counting, plus a debug mode that fills freed memory with a marker.
- **WIT round trips.** Generated types and values pass through Abel and a Rust
  component and must return unchanged.
- **Async.** Tests cover cancellation at each suspension point, early return from
  `par`, and work that continues after an export returns.
- **Diagnostics.** Error messages have expected-output tests.
- **The guide.** All examples in `docs/guide.md` are run, and what it says they print must be
  what they print.

## 12. Risks

| Risk | Response |
|---|---|
| Adapters depend on details of Wasmtime's component support | Pin the version; keep the M0 tests that record those details |
| Sessions and components behave differently | Run the whole corpus through both |
| Specialization makes components large | Share identical layouts; track size in CI |
| Compiled values don't survive suspension or cancellation correctly | Compile one small case at the start of M3 |
| Automatic conversion hides a rounded or widened number | Only 64-bit integers round; narrowing is always written; `(type form)` shows the result |
| Hidden suspension causes surprising races | `atomic`, types that show suspension, tooling |
| Inference errors are hard to understand | Annotated boundaries, nominal types, tested diagnostics |
| Cycles leak in long-lived services | Compiler warning, `Weak`, live-allocation reports |
| WASI 0.3 and Wasmtime change | Pin versions; upgrade deliberately |

## 13. Deferred

- Cleanup that waits, such as flushing a stream when a task is cancelled, and cleanup that
  belongs to a value and runs when that is dropped.
- Named scopes, for starting a task in an outer scope.
- Packages that are downloaded. `:deps` has directories only.

These were considered and rejected, after the service in `examples/shop` was written without them:

- **Anonymous records.** Only two of its records had a name just because they needed one, at a line
  or two each. Exact structural types or row polymorphism would reach into inference, printing,
  memory layout and WIT for that.
- **Functions with several arities in programs.** Nothing there needed one. It isn't clear what such
  a name means as a function value. The library has some, which the compiler resolves.
- **Choosing an implementation by the type that is expected**, as in Rust's `Default` or Haskell's
  `Read`. A macro that sees the types of a record's fields derives a decoder, as `defjson` does.
  What remains is that the decoder must be named.
