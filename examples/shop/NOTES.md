# What got in the way

Written while building this service, in December 2026. Each part has the code that was wanted and
the code that was needed. The worst come first. What has been fixed since is at the end.

## The language

### A type that has to be written inside functions that return functions

```clojure
;; wanted
(fn [request] (match (handler request) (err failure) (answer (:status failure) …)))
(defn as-option [decode] (fn [json] … (? (decode json))))

;; needed
(err ^Failure failure)
(defn as-option [^(Fn [Json] (Result a Problem)) decode] …)
```

`(:field x)` and `?` need the type at once, and it isn't known yet. The messages say what to write.

### Smaller things

- **Leaving early.** There is no `(when-not ok? (return …))`. Needed:
  `_ (? (if (= (:status response) 200) (ok unit) (err (unavailable unit))))`.
- **A local function has one type.** `unavailable` takes two types of errors, so it had to become a
  `defn`.
- **Two types of errors.** `?` with a function converts them, and read well each time.
- **`:id` isn't a function.** `(sort-by :id entries)` became
  `(sort-by (fn [^Entry entry] (:id entry)) entries)`.
- **Changing a field.** `update` is only for maps. `(swap! stock update :items dissoc id)` became
  `(swap! stock (fn [^Stock stock] (assoc stock :items (dissoc (:items stock) id))))`.
- **Numbers that start as a literal.** `(loop [value 0] … (ok value))` isn't a `(Result u32 _)`. It
  needs `^u32 value`. Without `ok`, the message says "this starts as a literal". With it, it doesn't.
- **`spawn` may suspend**, so a handler that only starts a stream needs `(~> …)`.
- **`?` in `deftest`** is an error, since a test returns nothing.
- **Names hide each other.** A case `text` and the alias `text` for `abel.string` can't both be used.

## Questions of the milestone

### `from-json` (`7d46a9e`)

```clojure
;; wanted
(defprotocol FromJson (from-json ^(Result Self Problem) [^Json json]))
(let [^(Result Item Problem) item (from-json json)] …)

;; needed: a decoder is a value, and is passed
(defn as-item ^(Result Item Problem) [^Json json]
  (ok (->Item (? (json/field json "name" json/as-string))
              (? (json/field json "price" as-price))
              (? (json/field json "tags" (json/as-vec json/as-string)))
              (? (json/field json "note" (json/as-option json/as-string))))))
```

With `to-json`, `Item` and `Price` took 16 lines. But a macro can write all of them, because it sees
the types of the fields. `json/defjson` is 42 lines of Abel, and this is now the whole file:

```clojure
(json/defjson Price [^s64 cents ^string currency])
(json/defjson Item [^string name ^Price price ^(Vec string) tags ^(Option string) note])
```

Nested records, vectors and options work, and mistakes have a path such as `price.cents`. The
component has the same size as with the code above. What a macro can't do: see the fields of a record
that is defined elsewhere, such as one from WIT, and choose a decoder by the expected type, so the
name `Item-from-json` must be written.

### Anonymous records (`5a7b486`)

```clojure
;; wanted
{:id id :item item}                 ; an answer
{:request request :params params}   ; what a handler gets

;; needed
(json/defjson Entry [^s64 id ^item/Item item])
(defrecord Call [^http/Request request ^(Map string string) params])
```

These two are the only records here that got a name just because they needed one, and each took a
line or two. The other ones, such as `Item`, `Stock` and `Failure`, would have had one anyway.
Objects that are only written, such as `{"error": …}`, need no record: `(json/fields "error" message)`.

### Several arities (`fa2715d`)

No function here needed them. `(answer value)` for `(answer 200 value)` would have been nice, and is
used four times. In the library, `(subs text 1)` was missed once.

### Who Abel is for (`b133970`)

Everything was written with a text editor, `abel check` and `abel test`. The messages nearly always
said what to write, and all errors of a file come at once. A language server wasn't missed. Another
project of the same person can use `json.abel` with `:deps`. Somebody else would have to copy it.

## The library (`3b65adc`)

What needed nothing: `select` for the timeout, `spawn` for the stream, atoms, middleware
as functions, and calling the handler in tests.

## Size

`abel build --sizes`, which counts code as the goal of 50 KB for "hello" does:

| | bytes of code |
|---|---|
| "Hello" with `abel.http` (`tests/performance/http.abel`) | 49,871 |
| This service | 168,785 |
| Without `read-string` | 17,700 less |
| With a second kind of thing: two records and five routes | 39,600 more |

38% is `abel.core`, 19% `shop.core`, and 18% what the compiler makes, half of which moves and drops
values. The whole component is 186 KB, or 68 KB with gzip. The third and fourth rows were
measured on a version that was 2 KB larger.

**Proposed budget:** 175 KB of code for this service, and 40 KB for each further kind of thing with
its five routes. "Hello" keeps its 50 KB. The second number matters more, because services grow by it.

## Fixed since

- **Tests couldn't answer a request to another server** (`c453b4f`): `with-redefs` of `client/send` with
  `http/serve` fails with "cannot read from and write to intra-component future/stream with
  non-numeric payload". So the service sent its requests with a definition that only tests bound. Now
  tests bind `http/*send*`, and the service calls `http/get`.
- **A `def` couldn't refer to a function that uses an import** (`4f85a06`), so the routes and the
  middleware were made again for each request, and `*send*` was an `Option`. Now they are what was
  wanted:

  ```clojure
  (def routes [(route :get "/items" list-items) …])
  (def ^:http-handler app (-> dispatch wrap-failures wrap-log))
  ```
- **Nothing could be taken apart in `let` or a parameter** (`32c73ea`), so each tuple needed a `match`
  and another level. Now this works:

  ```clojure
  (let [(tuple writer reader) (stream)] …)
  (map (fn [(tuple id item)] (->Entry id item)) items)
  ```

  The JSON reader still has its position in an atom.
- **Only `read-string` made a number of a text** (`bb8754e`). It took ` 5 ` and `0x10` for an `s64`. Now
  `parse-long` and `parse-double` do that, and a `Result` works with `or-else`. The service has 153,969
  bytes of code without `read-string`, 9% less.
- **JSON, percent-decoding and the parameters of a query** were 359 and 50 lines here. Now they are
  `abel.json` and a part of `abel.http` (`93fe966`). The service has 148,749 bytes of code. `defjson`
  also makes the conversions for a record from WIT, but its fields must be written again, because a
  macro doesn't see them.
- **Only Wasmtime could serve** (`a7b31bf`), with two flags that nobody can guess. Now `abel serve` does.
