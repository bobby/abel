# Editors

Abel helps editors in two ways:

- `abel lsp` is a language server. It knows the code of a project without running it: problems while
  you type, also those that `abel lint` finds, types, definitions, uses, renaming, completion,
  parameters, symbols, formatting and fixes. Any editor that speaks the Language Server Protocol can use it.
- `abel repl --listen` is a session in which an editor can evaluate code. See [the
  protocol](#the-protocol).

AI agents can use a session too, as [agents.md](agents.md) describes.

`editors/` has what editors need for Abel:

| Directory | For | Has |
|---|---|---|
| `editors/emacs` | Emacs 29 or later | highlighting, indentation, lists, the language server, and a client for sessions |
| `editors/vscode` | VS Code | the same |
| `editors/zed` | Zed | highlighting and the language server |
| `editors/tree-sitter-abel` | Neovim, Helix, Zed and others | a grammar, with queries for highlighting, folding and definitions |

`abel` must be in the `PATH` that the editor sees.

## The language server

It checks the whole project that a file belongs to, with its tests, shortly after each change and
with what isn't saved yet. A file outside of a project is checked with those that it needs.

- In a file with errors, names are found in what is left without the definitions that have them, or
  in what was known before.
- A renaming changes every use in the project, or nothing. It is refused if a use can't be changed,
  such as one that a macro makes, if the new name would make any code mean something else, if the
  name is exported, and while there are errors. Namespaces, aliases and fields can't be renamed yet.
- To open a definition in Abel's library, the server writes that file to the user's cache
  directory. Changing it has no effect.
- Checking code runs the macros of a project. They can't reach anything outside, and one that runs
  for too long is stopped.

There is nothing to configure.

## Emacs

```elisp
(add-to-list 'load-path "/path/to/abel/editors/emacs")
(require 'abel-mode)
```

Emacs' commands for lists, such as `C-M-f` and `C-M-u`, and packages such as Paredit work in
`abel-mode`. `M-x eglot` starts the language server. To always have it:

```elisp
(add-hook 'abel-mode-hook #'eglot-ensure)
```

`M-x abel-start` starts a session for the project, and `M-x abel-connect` uses one that
already runs. `C-x C-e` then evaluates the form before point, `C-c C-k` loads the file, `C-c C-t`
shows a type, and `M-.` goes to a definition. The start of `abel-mode.el` lists all keys.

## VS Code

The extension isn't in the marketplace. This makes a package of it and installs that:

```sh
cd editors/vscode
npm install
npx @vscode/vsce package --skip-license --out /tmp/abel.vsix
code --install-extension /tmp/abel.vsix
```

It starts the language server in folders that are trusted. If `abel` isn't in the `PATH`, the setting
`abel.program` says where it is.

“Abel: Start a Session” starts one in a terminal. `ctrl+enter` evaluates the form before the cursor,
`alt+enter` the definition around it, and `ctrl+alt+enter` loads the file. Expanding the selection
selects forms, and `ctrl+alt+.` and `ctrl+alt+,` move the end of a list past the next or last form.

## Zed

Zed compiles the extension, for which it needs Rust from `rustup`. Use the command “zed: install dev
extension” and choose `editors/zed`. It gets the grammar from Abel's repository.

## Neovim, Helix and others

The language server works without more. Highlighting needs the grammar in `editors/tree-sitter-abel`. Its parser is included, so that a C compiler
is all that is needed. For Neovim:

```sh
cd editors/tree-sitter-abel
mkdir -p ~/.config/nvim/parser ~/.config/nvim/queries/abel
cc -shared -fPIC -O2 -I src -o ~/.config/nvim/parser/abel.so src/parser.c
cp queries/*.scm ~/.config/nvim/queries/abel/
```

```lua
vim.filetype.add({ extension = { abel = "abel" } })
vim.api.nvim_create_autocmd("FileType", {
  pattern = "abel",
  callback = function()
    vim.treesitter.start()
    vim.bo.commentstring = "; %s"
    vim.bo.lisp = true
  end,
})

-- Neovim 0.11 or later.
vim.lsp.config("abel", { cmd = { "abel", "lsp" }, filetypes = { "abel" }, root_markers = { "abel.edn" } })
vim.lsp.enable("abel")
```

For Helix, in `languages.toml`:

```toml
[language-server.abel]
command = "abel"
args = ["lsp"]

[[language]]
name = "abel"
language-servers = ["abel"]
roots = ["abel.edn"]
scope = "source.abel"
file-types = ["abel"]
comment-token = ";"
indent = { tab-width = 2, unit = "  " }

[[grammar]]
name = "abel"
source = { path = "/path/to/abel/editors/tree-sitter-abel" }
```

Then run `hx --grammar build`, and copy the queries to `runtime/queries/abel`.

Clojure's grammars can't take the place of this one. They read `^s64 x` as metadata of any kind,
so they can't tell types from code. In this grammar `type` and `property` are different nodes, and
what is in a type is a `type_name` or `type_list`.

## The protocol

`abel repl --listen` lets editors use the session of a prompt. It listens on a free port of
`127.0.0.1`, or on the address that follows, such as `--listen 127.0.0.1:7000`.

Whoever can send requests can run any code with the user's rights. So the session writes a file
`.abel-repl` that only the user can read, in the directory of the project's `abel.edn` or else in the
current one, and removes it at the end:

```json
{"address": "127.0.0.1:53647", "token": "8f1c…"}
```

Don't add it to version control. A connection must start with the token. One that starts with
anything but JSON is closed, so web pages can't use a session through a browser. Nothing is
encrypted: to use a session on another computer, forward the port with SSH.

Each message is a JSON object on a line of its own, in UTF-8. A request has an `op` and an `id`
that the client chooses. Everything that answers it has the same `id`, and the last answer has
`"done": true`. If a request can't be done at all, that one has a `problem`. Requests of all
clients and the prompt are done one after the other. A client that is more than 64 MB behind with
reading is disconnected, and what it was evaluating is stopped. Clients must ignore fields that they don't
know. `protocol` changes when they can't go on as before.

```json
→ {"id": 1, "op": "hello", "token": "8f1c…"}
← {"id": 1, "done": true, "abel": "0.1.0", "protocol": 1}
→ {"id": 2, "op": "eval", "text": "(defn twice [^s64 n] (* n 2)) (twice 21)"}
← {"id": 2, "defined": "twice", "type": "(Fn [s64] s64)", "suspends": "never"}
← {"id": 2, "value": "42", "type": "s64"}
← {"id": 2, "done": true, "ok": true, "namespace": "user", "revision": 1}
```

| `op` | Fields | Purpose |
|---|---|---|
| `hello` | `token` | Must be first |
| `eval` | `text`, and maybe `file`, `line`, `column` | Evaluates forms, until one fails |
| `load` | `file`, `text` | Loads a file, also again |
| `type` | `text`, and maybe `file`, `line`, `column` | The `type` of an expression, which isn't evaluated |
| `describe` | `name` | What a name is, as `found` |
| `complete` | `prefix` | The names that start so, as `all`; each has a `text` to insert |
| `source` | `file` | The `text` of a file of Abel's library |
| `memory` | | What is in memory: `values`, `handles`, `circles` and what is `lost` |
| `cancel` | | Cancels the session's tasks |
| `build` | maybe `path` | Says what component the session's definitions make, and writes it if there is a `path`. See [below](#building) |
| `undo` | maybe `nearest` | Goes back to before the last form. See [below](#branches) |
| `fork`, `switch`, `close`, `branches` | `branch` for `switch` and `close`, maybe `at` for `fork` | See [below](#branches) |
| `interrupt` | | Stops what this client is evaluating. It isn't answered |
| `subscribe` | maybe `after` | Brings what all clients do. See [below](#following-a-session) |

All but `switch` and `close` can have a `branch`, in which they are done. The client goes there alone, and
stays. All of them can have a `namespace`. Without it, a client stays in the one it was in, which starts as
the prompt's and which `ns` and `load` change. The namespace must be loaded, unless the code
starts with its `ns`.

`line` and `column` say where the text starts in its file, so that errors have the right places.
Both start at 1, and columns count characters.

While something is evaluated, these come before the last answer:

| Fields | Meaning |
|---|---|
| `value`, `type` | An expression's value, as the prompt shows it, and its type. For `(type form)` there is only a `value` |
| `defined`, `type`, `suspends` | A definition |
| `namespace` | `ns` was evaluated |
| `out` or `err` | The program wrote this |
| `diagnostic` | An error or a warning |
| `denied`, `hint` | The program used `http` or `net`, which the session doesn't have. The hint names the flag |
| `restarted`, `streams`, `futures`, `resources`, `tasks`, `note` | Components were started again, because an import failed or because they went to another branch with an `undo`. `restarted` is the import's module or `null`. The numbers say how much is lost that the session's values refer to. `note` says all of this in words |
| `broken` | A definition that a change has broken. Diagnostics say why |

`suspends` is `never`, `may`, or `depends` if it is up to the functions that are passed. It is only
there for functions.

### Building

`build` compiles the session's definitions as if they were in files. Others can go on meanwhile. Its
answer has:

| Field | Meaning |
|---|---|
| `ok` | Whether there are no problems |
| `problems` | Why it makes no component, as for `diagnostic` |
| `size` | The size of the component in bytes, or `null` if there is a problem or nothing is exported |
| `only-here`, `changed`, `only-in-files` | Definitions that no file has, that are different in a file, and that the session doesn't have |
| `file` | Where it was written to |

### Branches

A session can have branches, which share nothing. Each has definitions, values and tasks of its own. At
first, there is only branch 1.

- `undo` goes back to before the last form that was evaluated or file that was loaded, by any client: to
  the definitions and values of then. Files, requests and output stay as they are. So do components with
  what they did, and the streams and resources that the values of then refer to. Newer ones are closed.
  What was undone is still in the old branch, but without these components. If memory is large, there
  isn't an image from before each form. Then the answer has a `problem`, and `"nearest": true` allows to
  undo more.
- `fork` starts a branch from how things are now. With the position of an event as `at`, it starts before
  the last form up to there.
- `switch` goes on in another branch, and `close` forgets one that no client uses.
- `branches` lists them: `branch`, `revision`, how many `forms`, the `last` one, how many `clients`,
  whether it has `tasks`, whether it is the `current` one of the client, and
  whether it is `home`, which is that of the terminal.

A `fork` moves only the client who asks. `undo` and `switch` move all clients of the branch. The answer to
these has:

| Field | Meaning |
|---|---|
| `branch`, `revision`, `namespace` | Where the client is now |
| `undone` | The forms that were undone |
| `back` | The branch that still has them |
| `lost` | How many `tasks`, and `handles` of streams and resources, the new branch doesn't have. A fork leaves out all that are open. After `undo`, `handles` counts only those that were used or closed since |

Tasks go on in the branch of the terminal, and in others while a request uses them. Otherwise they are
paused. Of the branches that were left with `undo`, the last eight are kept.

### Following a session

A client that sends `subscribe` hears what the prompt and all other clients do, and what tasks write
between requests. It doesn't wait for its turn.

```json
→ {"id": 3, "op": "subscribe", "after": 12}
← {"id": 3, "done": true, "client": 4, "revision": 2, "last": 15, "complete": true}
← {"client": 1, "submitted": "(def x 1)", "namespace": "user", "file": "…", "line": 1, "column": 1, "load": false, "position": 13}
← {"client": 1, "defined": "x", "type": "s64", "position": 14}
← {"client": 1, "done": true, "ok": true, "namespace": "user", "revision": 2, "position": 15}
```

- `position` counts what happens in the session. Messages with one come in that order, each once. Not
  every position has a message. After a new connection, `after` is the last one that the client saw. With
  0, it gets everything from the start, and without `after` only what is new. If `complete` is false,
  the session no longer has all of it.
- `client` is who did it, if it wasn't this client, whose messages have the `id` as always. Its own number
  is in the answer. What nobody asked for has neither.
- `submitted` is a form that is evaluated next, or with `load` the text of a file.

A message with `unbuildable` has a diagnostic for something that works in the session, but not in a file.
It comes once for each such problem, if the session is at a terminal and `:repl/shadow off` wasn't used.

Messages with `branch` and `from` say that another client has moved this one, or started a branch if they have
`forked`. `undone` has the forms if it was an undo. `closed` has the number of a branch that is gone.

`revision` is the number of the last change of definitions. `eval`, `load` and every other request can
have an `expected` revision. If definitions have changed since, nothing is done, and the answer has
`"ok": false`, a `problem` and the `revision` of now. So a client doesn't overwrite what somebody else
changed.

A `diagnostic` has a `severity`, which is `error` or `warning`, a `message`, `notes`, the text that
the prompt would show as `rendered`, and `places`, with the most important one first. A place has
`file`, `line`, `column`, `end-line`, `end-column`, and a `text` if there is something to say about
it. If a task fails that no request waits for, all clients get its diagnostic, without an `id`. The same is
true of `restarted`.

What `describe` finds has a `name`, `namespace` and `kind`, and if they are known a `type`,
`suspends`, `docs` and `place`. The library's files, such as `abel/core.abel`, aren't on disk;
`source` returns them.

`load` replaces what is different from the last time. What stayed the same isn't evaluated again,
so atoms keep their values. What was removed from the file stays until the session ends. If there
is any error, nothing changes.
