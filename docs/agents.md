# Agents

`abel mcp` lets AI agents use a session of Abel over MCP, the Model Context Protocol. An agent can
evaluate code, look up types and documentation, load files, and undo what it tried.

An agent's program starts it in the directory of the project. For Claude Code:

```sh
claude mcp add abel -- abel mcp
```

Many others read a file such as this one:

```json
{"mcpServers": {"abel": {"command": "abel", "args": ["mcp"]}}}
```

## Which session it is

- If `abel repl --listen` runs in the project, agents use **that session**. They see the definitions
  and values that are there, and you can see what they did.
- Otherwise `abel mcp` starts a session of its own, which ends with it.

It looks for a session at the first use, and again if its session has ended.

## Branches

An agent works in a [branch](editors.md#branches) of its own, so it can't change your definitions or
values. It starts from how things are in yours at that time. Its results say the number of the branch. To
look at what it did, go there:

```
user=> :repl/switch 3
```

`:repl/switch 1` goes back. An agent can also work in your branch, if you tell it to. When it leaves,
its branches are closed, unless you are in one.

A session does one thing at a time. While an agent evaluates something, yours waits, and the other way
round. What an agent evaluates is stopped after 60 seconds, unless it asks for another limit.

## What its code can do

**An agent can run any code that the session can.** Branches separate what is in memory. They don't
protect files, other computers or what else a program can reach.

The session has what its flags give: `--dir`, `--read-dir`, `--env`, `--http` and `--net`, for `abel repl`
or for `abel mcp` if it starts the session. An agent can't get more. If something is denied, it hears which flag
would allow it. But `load` reads and `build` writes files with your rights, as an editor does.

`abel mcp` joins only a session on the same computer.

## Tools

| Tool | Arguments | Purpose |
|---|---|---|
| `eval` | `code`, maybe `branch`, `namespace`, `timeout`, `expected_revision` | Evaluates forms, until one fails |
| `load` | `path`, maybe `branch`, `timeout`, `expected_revision` | Loads a file, also again |
| `type` | `code`, maybe `branch`, `namespace` | The type of an expression, which isn't evaluated |
| `describe` | `name`, maybe `branch`, `namespace` | The type, documentation and place of a name |
| `complete` | `prefix`, maybe `branch`, `namespace` | The names that start so |
| `build` | maybe `branch`, `path` | What component the definitions make, and what no file has |
| `fork` | maybe `branch` | Starts a branch from another one |
| `undo` | `branch`, maybe `nearest` | Goes back to before the last form, in a new branch |
| `branches` | | Lists the branches |
| `close` | `branch` | Forgets a branch |

Without a `branch`, `eval` and `load` start one from yours, and say its number. The others look at yours.
Each branch goes on in the namespace that it was in. Of a long result, the first 20,000 and the last
10,000 bytes are kept.

It speaks version 2026-07-28 of MCP, and those back to 2024-11-05 with `initialize`.
