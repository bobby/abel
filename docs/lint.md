# The linter

`abel lint` finds code that compiles but is likely a mistake, or that has a simpler form. It checks
the project around the current directory with its tests, or the file that is named. It says nothing
if it finds nothing, and fails otherwise, so that it can be a part of a build.

`abel lint --fix` changes what it can without changing what the code does. Whatever could be the
sign of another mistake stays, for you to look at.

A comment turns rules off. In front of a form it counts for that form with everything in it, and
after code for what starts on its line:

```clojure
; lint: allow unused-local
(defn handler [^Request request]
  (http/response "always the same"))

(defn add [a b]
  (let [c (+ a b)] ; lint: allow unused-local
    (+ a b)))
```

Nothing else can be configured.

## Rules

### `unused-local`

Nothing uses a parameter or another local name. That is often a typo, or what an earlier version
of the code left behind. If it is meant to be, start the name with `_`.

```clojure
(defn total [price quantity]
  (* price price))    ; nothing uses `quantity`
```

Parameters of methods and of functions that are exported can have any names, because something
else decides how many there are.

### `unused-private`

Nothing uses a definition that is marked `^:private`, except perhaps itself.

### `unused-require`

Nothing in the file uses a namespace that it requires. This can be fixed automatically.

### `unused-refer`

The same for a name in `:refer`. This can be fixed automatically.

### `unused-value`

An expression that does nothing isn't the last one, so its value is lost. In a function, this is
often documentation at the wrong place, and in a test a comparison without `is`.

```clojure
(defn twice [n]
  "Two times as much."    ; belongs before the parameters
  (* 2 n))
```

### `constant-condition`

A condition is written as `true` or `false`, so one of the branches is never used. `while` may
have it: `(while true ...)` is how a program goes on forever.

### `same-branches`

Both branches of an `if` are the same. One of them was probably meant to be different.

### `repeated-condition`

An earlier condition of the same `cond` is equal, so what follows this one is never reached. Calls
of functions are left out, because they can return something else the next time.

### `simpler-if`

| Instead of | Write |
|---|---|
| `(if a b unit)` | `(when a b)` |
| `(if a unit b)` | `(when-not a b)` |
| `(if a true false)` | `a` |
| `(if a false true)` | `(not a)` |

This can be fixed automatically.

### `simpler-comparison`

| Instead of | Write |
|---|---|
| `(not (= a b))` | `(not= a b)` |
| `(not (not= a b))` | `(= a b)` |
| `(not (not a))` | `a` |

`(not (< a b))` isn't the same as `(>= a b)`, because neither `<` nor `>=` is true if one of the
numbers is NaN. This can be fixed automatically.

### `needless-do`

A `do` has only one form, or is where several forms can be anyway, such as in `let` or `when`.
This can be fixed automatically.

### `needless-let`

A `let` has no names. This can be fixed automatically.

### `needless-allow`

A `lint: allow` comment names a rule that finds nothing there, or that doesn't exist.
