// Tests of what doesn't need VS Code. `crates/abel-cli/tests/editors.rs` runs them, in a project
// with a session.

"use strict";

const assert = require("node:assert/strict");
const fs = require("node:fs");
const forms = require("./forms");
const { Session, project, summary } = require("./session");

const files = process.argv.slice(2);

/** Indents every line, like the extension. */
function indent(text) {
  let start = 0;
  for (const line of text.split("\n")) {
    const old = /^[ \t]*/.exec(line)[0].length;
    const next = line.trim() === "" ? 0 : (forms.indentation(text, start) ?? old);
    text = text.slice(0, start) + " ".repeat(next) + text.slice(start + old);
    start += line.length - old + next + 1;
  }
  return text;
}

function reading() {
  for (const file of files) {
    const text = fs.readFileSync(file, "utf8");
    const check = (form) => {
      assert(form.closed ?? true, `${file} has a form at ${form.start} without an end`);
      (form.types ?? []).concat(form.items ?? []).forEach(check);
    };
    check(forms.read(text));
  }
  const at = (text) => [text.replace("|", ""), text.indexOf("|")];
  const pick = (choose, marked) => {
    const [text, offset] = at(marked);
    const form = choose(forms.read(text), offset);
    return text.slice(form.start, form.end);
  };
  assert.equal(pick(forms.before, "(a x' ^(Vec b) ^:c [d e]|)"), "^(Vec b) ^:c [d e]");
  assert.equal(pick(forms.before, "(a) @b| c"), "@b");
  assert.equal(pick(forms.before, "(a \\( \"(\" (b)|)"), "(b)");
  assert.equal(pick(forms.top, "(a)\n(b (c|))\n(d)"), "(b (c))");

  const change = (choose, marked) => {
    const [text, offset] = at(marked);
    const move = choose(text, offset);
    if (!move) return text;
    const all = [...text];
    const [bracket] = all.splice(move.from, 1);
    all.splice(move.to - (move.to > move.from ? 1 : 0), 0, bracket);
    return all.join("");
  };
  assert.equal(change(forms.slurp, "(a (b|) ^s64 c d)"), "(a (b ^s64 c) d)");
  assert.equal(change(forms.slurp, "((a|)) b"), "((a) b)");
  assert.equal(change(forms.barf, "(a (b| c) d)"), "(a (b) c d)");
  assert.equal(change(forms.slurp, "a| b"), "a b");
}

async function session() {
  const failures = [];
  const one = await Session.connect(project(process.cwd()), (message) => failures.push(message));
  assert.equal(one.welcome.protocol, 1);
  const ask = async (request) => {
    const messages = [];
    const done = await one.ask(request, (message) => messages.push(message));
    return [done, ...messages];
  };
  const text = fs.readFileSync("main.abel", "utf8");
  assert.equal((await ask({ op: "load", file: "main.abel", text }))[0].ok, true);
  const [, value] = await ask({ op: "eval", text: "(twice 21)", namespace: "main" });
  assert.deepEqual([value.value, value.type], ["42", "s64"]);
  const { found } = (await ask({ op: "describe", name: "twice", namespace: "main" }))[0];
  assert.equal(summary(found), "main/twice : (Fn [s64] s64)");
  assert.equal(found.place.line, 3);
  // Requests can wait for each other.
  const loop = one.ask({ op: "eval", text: "(loop [] (recur))" });
  const next = one.ask({ op: "type", text: "[1]" });
  // It might not have started.
  const again = setInterval(() => one.interrupt(), 100);
  assert.equal((await loop).ok, false);
  clearInterval(again);
  assert.equal((await next).type, "(Vec s64)");
  assert.deepEqual(failures, []);
  one.close();
}

if (files[0] === "--indentation") {
  process.stdout.write(files.slice(1).map((file) => indent(fs.readFileSync(file, "utf8"))).join(""));
} else {
  reading();
  session();
}
