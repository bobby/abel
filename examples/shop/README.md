# A shop as an HTTP service

| Request | Answer |
|---|---|
| `GET /items`, `GET /items?tag=hot` | all items, or those with a tag |
| `POST /items` | adds an item |
| `GET`, `PUT`, `DELETE /items/:id` | shows, replaces or removes one |
| `GET /items/:id/price/:currency` | its price, with a rate from another service |
| `GET /export` | all items as a stream, one in each line |

`src/shop/route.abel` is a library for routes, without help from the compiler. `src/shop/item.abel` says what an item is, and `src/shop/core.abel` is the service.
[NOTES.md](NOTES.md) lists where the language and the library got in the way, and the service's size.

```console
$ abel test
$ abel serve --http --env RATES=http://localhost:8081
$ curl localhost:8080/items -d '{"name":"tea","price":{"cents":450,"currency":"EUR"},"tags":["hot"]}'
```

The items are in the memory of one instance, and are gone when it stops. A real shop would keep them in
a database. `abel run -- get /items` answers one request and ends.

`abel build` makes `target/shop.wasm`, which other servers can run. Wasmtime's replaces an instance
after 128 requests, or when it is idle, and can start several.

`RATES` is a server that answers `GET /EUR/NOK` with `{"rate": 11.7}`.
