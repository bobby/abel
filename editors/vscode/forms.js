// Where forms start and end, which moving, indenting and evaluating need. This reads code that
// is being written, so brackets that don't match are no error.

"use strict";

const PART = /[^\s,()[\]{}";@^`~\\]/;
const CLOSING = { "(": ")", "[": "]", "{": "}" };

// How `abel fmt` indents, which `crates/abel-syntax/src/format.rs` explains. The Emacs mode has the
// same rules.
const BODIES = new Set(
  "as-> assert atomic binding case comment cond-> cond->> condp defer doseq dotimes doto extend finally fn for if if-let if-not let loop match ns par spawn testing when when-let when-not while".split(" "),
);
const ALIGNED = new Set("and cond do or select".split(" "));
const BINDING = new Set("binding doseq dotimes for if-let let loop par when-let with-redefs".split(" "));
// Where pairs start in a form that has them.
const PAIRS = { cond: 1, select: 1, match: 2, case: 2, "cond->": 2, "cond->>": 2, condp: 3 };

/**
 * Reads code. A form has its `start`, with everything that is written in front of it, and its
 * `end`, and `isLeftOut` after `#_`. One with brackets has `open`, where the bracket is, `items`, and `closed`. The types
 * and properties in front of a form are its `types`.
 */
function read(text) {
  const root = { start: 0, end: text.length, open: -1, items: [], closed: true };
  const stack = [root];
  // Where what is in front of the next form starts, and how many forms it needs: `^a b` has two.
  let prefixes = [];
  let at = 0;

  const add = (form) => {
    // `^type` isn't a form of its own.
    while (prefixes.length > 0) {
      const last = prefixes[prefixes.length - 1];
      if (last.needs > 1) {
        last.needs -= 1;
        last.type = form;
        return;
      }
      prefixes.pop();
      form.start = last.start;
      if (last.leavesOut) {
        form.isLeftOut = true;
        break;
      }
      if (last.type) (form.types ??= []).unshift(last.type);
    }
    stack[stack.length - 1].items.push(form);
  };
  const atom = (end) => {
    add({ start: at, from: at, end });
    at = end;
  };

  while (at < text.length) {
    const c = text[at];
    if (/[\s,]/.test(c)) {
      at += 1;
    } else if (c === ";") {
      const end = text.indexOf("\n", at);
      at = end < 0 ? text.length : end;
    } else if (c === '"') {
      let end = at + 1;
      while (end < text.length && text[end] !== '"') end += text[end] === "\\" ? 2 : 1;
      root.endsInString = end >= text.length;
      atom(Math.min(end + 1, text.length));
    } else if (c === "\\") {
      let end = at + 2;
      if (PART.test(text[at + 1] ?? " ")) while (end < text.length && PART.test(text[end])) end += 1;
      atom(Math.min(end, text.length));
    } else if (c === "^" || text.startsWith("#_", at)) {
      prefixes.push({ start: at, needs: c === "^" ? 2 : 1, leavesOut: c === "#" });
      at += c === "^" ? 1 : 2;
    } else if (c === "'" || c === "`" || c === "@" || (c === "~" && text[at + 1] !== ">")) {
      prefixes.push({ start: at, needs: 1 });
      at += text.startsWith("~@", at) ? 2 : 1;
    } else if (text.startsWith("#(", at)) {
      prefixes.push({ start: at, needs: 1 });
      at += 1;
    } else if (c in CLOSING || text.startsWith("#{", at)) {
      const open = c === "#" ? at + 1 : at;
      stack.push({ start: at, end: text.length, open, items: [], closed: false, prefixes });
      prefixes = [];
      at = open + 1;
    } else if (c === ")" || c === "]" || c === "}") {
      at += 1;
      const form = stack[stack.length - 1];
      if (form !== root && CLOSING[text[form.open]] === c) {
        stack.pop();
        prefixes = form.prefixes;
        delete form.prefixes;
        Object.assign(form, { end: at, closed: true });
        add(form);
      }
    } else {
      let end = at + (c === "~" ? 2 : 1);
      while (end < text.length && PART.test(text[end])) end += 1;
      atom(end);
    }
  }
  root.pending = prefixes[0]?.start;
  // Nothing closes these.
  while (stack.length > 1) {
    const form = stack.pop();
    prefixes = form.prefixes;
    delete form.prefixes;
    add(form);
  }
  return root;
}

/** The forms around a place, from the outermost. The last one has brackets around the place. */
function around(root, offset) {
  const path = [root];
  for (;;) {
    const all = path[path.length - 1].items.flatMap((form) => [...(form.types ?? []), form]);
    const inner = all.find(
      (form) => form.items && form.open < offset && (offset < form.end || !form.closed),
    );
    if (!inner) return path;
    path.push(inner);
  }
}

/** The form that ends before a place, or the one that the place is in. */
function before(root, offset) {
  const items = around(root, offset).pop().items;
  return items.filter((form) => form.start < offset).pop();
}

/** The definition at a place, or the one before it. */
function top(root, offset) {
  return root.items.filter((form) => form.start <= offset).pop() ?? root.items[0];
}

/** How far to indent the line that starts at a place, or nothing in a string. */
function indentation(text, line) {
  const root = read(text.slice(0, line));
  if (root.endsInString) return null;
  const path = around(root, line);
  const form = path.pop();
  if (form.open < 0) return 0;
  const outer = path.pop();
  const column = (offset) => offset - (text.lastIndexOf("\n", offset - 1) + 1);
  const headOf = (list) =>
    text[list.open] === "(" ? /^[^\s,()[\]{}";@^`~\\]+/.exec(text.slice(list.open + 1, line))?.[0] : undefined;
  const complete = (list) => list.items.filter((item) => !item.isLeftOut);
  const inside = column(form.open) + 1;
  const count = complete(form).length;
  const value = (from) => (count >= from && (count - from) % 2 === 1 ? 2 : 0);

  const outerHead = outer && outer.open >= 0 ? headOf(outer) : undefined;
  const isBinding = text[form.open] === "[" && BINDING.has(outerHead) && complete(outer).indexOf(form) === 1;
  if (isBinding || (text[form.open] === "{" && text[form.open - 1] !== "#")) return inside + value(0);
  const head = headOf(form);
  if (!head) return inside;
  const extra = head in PAIRS ? value(PAIRS[head]) : 0;
  const isBody =
    BODIES.has(head) ||
    /^(?:def|with-)/.test(head) ||
    ["extend", "defprotocol", "defrecord", "defvariant"].includes(outerHead);
  const second = form.items[1]?.start ?? (form.items.length === 1 ? root.pending : undefined);
  if (isBody || second === undefined || text.slice(form.open, second).includes("\n")) return inside + 1 + extra;
  // The first line after that of the second form can be indented by two, and then all are.
  const isHanging = () => {
    const parts = form.items.flatMap((item) => [...(item.types ?? []), item]);
    for (let at = text.indexOf("\n", second) + 1; at > 0 && at <= line; at = text.indexOf("\n", at) + 1) {
      const first = /^[ \t,]*([^\s,])/.exec(text.slice(at));
      const isIn = parts.some((part) => (part.items ? part.open : part.from) < at && at < part.end);
      if (first && !isIn && !")]}".includes(first[1])) return first[0].length - 1 === inside + 1;
    }
    return false;
  };
  return !ALIGNED.has(head) && isHanging() ? inside + 1 : column(second) + extra;
}

/** The change that takes the next form into the one around a place. */
function slurp(text, offset) {
  const path = around(read(text), offset);
  while (path.length > 1) {
    const form = path.pop();
    const next = path[path.length - 1].items.find((other) => other.start >= form.end);
    if (next && form.closed) return { from: form.end - 1, to: next.end };
  }
}

/** The change that puts the last form out of the one around a place. */
function barf(text, offset) {
  const form = around(read(text), offset).pop();
  if (form.open < 0 || !form.closed || form.items.length < 2) return;
  return { from: form.end - 1, to: form.items[form.items.length - 2].end };
}

module.exports = { read, around, before, top, indentation, slurp, barf };
