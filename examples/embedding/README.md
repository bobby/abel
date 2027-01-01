# Many instances that share a store

A service that keeps nothing in itself can have any number of instances. This example is such a
service, with what runs it: a host of 170 lines in Rust that uses
[Wasmtime](https://docs.rs/wasmtime) as a library.

```text
 requests        src/lib.rs, the host
                ┌──────────────────────────────────────────────┐
 POST /tea ────▶│ handler 1 ──┐                                │
 GET /     ────▶│ handler 2 ──┼─▶ one call at a time ──▶ store │
 POST /tea ────▶│ handler 3 ──┘                                │
                └──────────────────────────────────────────────┘
                  one instance                       one instance
                  for each request                   for all of them
```

- **The handler** ([handler](handler)) is written in Abel. It has no atoms, and asks the store for
  everything.
- **The store** ([store](store)) is a component in Rust that stands in for a database. Its items are in its
  memory, so they are gone when the host stops.
- **The host** ([src/lib.rs](src/lib.rs)) starts the store once, and an instance of the handler for each
  request. It makes functions for whatever the store exports, and gives them to the handlers as imports.
  It depends on nothing of Abel and doesn't know what the components do, so either of them can be
  replaced by one in another language.

[wit/items.wit](wit/items.wit) is all that the handler and the store know of each other.

## Try it

```console
$ rustup target add wasm32-wasip2
$ (cd store && cargo build --release --target wasm32-wasip2)
$ (cd handler && abel build)
$ cargo run --release -p embedding -- store/target/wasm32-wasip2/release/store.wasm handler/target/handler.wasm
Listening on http://localhost:8080
```

`POST` adds a number to what is there:

```console
$ curl -i localhost:8080/tea -d 5
HTTP/1.1 200 OK
etag: "1"
x-instance: 1

5
$ curl localhost:8080/tea -d -2
3
$ curl localhost:8080/
tea 3
```

The host adds `x-instance`, which is different each time. Something too large is a mistake that the
handler doesn't expect. That ends its instance, and no other request notices:

```console
$ curl localhost:8080/tea -d 9223372036854775807
Something went wrong.
```

`abel test` in `handler` needs neither the host nor the store: the tests put functions in the place of the
store's with `with-redefs`.

## Two changes at the same time

Two handlers can both read that there are 5, and both want to write 4. So each item has a version, and
`put` says which version it replaces. The store refuses the second one, and that handler starts again with
what is there now. A version never comes back, even if an item is deleted and added again.

## What a real one would do

- **A database keeps its data on disks**, often on several computers, and a host on each computer could use
  the same one. Here another host has another store. To use a database, write a component that exports
  `demo:store/items` and talks to it, and give it to the host in the place of `store.wasm`. Compare and
  replace is what many of them offer, such as with a condition on a version.
- **It answers many at the same time.** Here one call follows the other, and one that waits keeps all others
  waiting.
- **It goes on after a mistake.** If the store traps, all later requests fail until the host starts again.
- **A host needs limits**: how long a request can take, how much memory it can use, and how many there can be
  at the same time. This one has none. Wasmtime's `Store::limiter`, `Config::epoch_interruption` and
  `wasmtime_wasi_http::handler::ProxyHandler` are for that. The last also uses an instance for several
  requests.

`wasmtime serve` can run the handler once the store is composed with it, as `:components` in `abel.edn`
does. But then each instance has a store of its own.
