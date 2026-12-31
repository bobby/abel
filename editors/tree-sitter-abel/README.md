# tree-sitter-abel

A grammar for Abel. [docs/editors.md](../../docs/editors.md) says how to use it.

`src/` is made from `grammar.js`. After a change, run these with tree-sitter's command:

```sh
tree-sitter generate --abi 14
tree-sitter test
```

`cargo test -p abel-cli --test editors` also reads every file of the library and the examples.
