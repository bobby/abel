# A shop as an HTTP service

| Request | Answer |
|---|---|
| `GET /items`, `GET /items?tag=hot` | all items, or those with a tag |
| `POST /items` | adds an item |
| `GET`, `PUT`, `DELETE /items/:id` | shows, replaces or removes one |
| `GET /items/:id/price/:currency` | its price, with a rate from another service |
| `GET /export` | all items as a stream, one in each line |

`src/shop/json.abel` and `src/shop/route.abel` are libraries for JSON and routes, without help from
the compiler. `src/shop/item.abel` says what an item is, and `src/shop/core.abel` is the service.
[NOTES.md](NOTES.md) lists where the language and the library got in the way, and the service's size.

```console
$ abel test
$ abel run -- post /items '{"name":"tea","price":{"cents":450,"currency":"EUR"},"tags":["hot"]}'
$ abel build
$ wasmtime serve -S cli --env RATES=http://localhost:8081 target/shop.wasm
```

`abel run` answers one request and ends. With `wasmtime serve`, the items are in the memory of an
instance, which Wasmtime replaces after 128 requests, or when it is idle. It can also start several.
`--max-instance-reuse-count` changes the first. A real shop would keep its items in a database.

`RATES` is a server that answers `GET /EUR/NOK` with `{"rate": 11.7}`.
