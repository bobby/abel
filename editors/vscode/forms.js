// Where forms start and end, which moving, indenting and evaluating need. This reads code that
// is being written, so brackets that don't match are no error.

"use strict";

const PART = /[^\s,()[\]{}";@^`~\\]/;
const CLOSING = { "(": ")", "[": "]", "{": "}" };

// Forms whose contents are indented by two, however many are on the first line. The Emacs mode
// has the same rules.
const BODIES = new Set(
  "as-> assert binding case comment cond cond-> cond->> condp def deflazy defer defmacro defn defprotocol defrecord deftest defvariant do doseq dotimes doto extend fn for if if-let if-not let loop match ns par select spawn testing when when-let when-not while with-redefs with-scope finally".split(" "),
);

/**
 * Reads code. A form has its `start`, with everything that is written in front of it, and its
 * `end`. One with brackets has `open`, where the bracket is, `items`, and `closed`. The types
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
      if (last.type) (form.types ??= []).unshift(last.type);
    }
    stack[stack.length - 1].items.push(form);
  };
  const atom = (end) => {
    add({ start: at, end });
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
      prefixes.push({ start: at, needs: c === "^" ? 2 : 1 });
      at += c === "^" ? 1 : 2;
    } else if (c === "'" || c === "`" || c === "@" || (c === "~" && text[at + 1] !== ">")) {
      prefixes.push({ start: at, needs: 1 });
      at += text.startsWith("~@", at) ? 2 : 1;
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
  const last = around(root, line);
  const form = last.pop();
  if (form.open < 0) return 0;
  const column = (offset) => offset - (text.lastIndexOf("\n", offset - 1) + 1);
  const inside = column(form.open) + 1;
  const head = text[form.open] === "(" ? /^[^\s,()[\]{}";@^`~\\]+/.exec(text.slice(form.open + 1)) : null;
  if (!head) return inside;
  const outer = last.pop();
  const isMethod =
    outer && outer.open >= 0 && /^\((?:extend|def(?:protocol|record|variant))(?![^\s()])/.test(text.slice(outer.open, outer.open + 14));
  if (BODIES.has(head[0]) || isMethod) return inside + 1;
  const rest = /^[ \t,]*/.exec(text.slice(form.open + 1 + head[0].length))[0].length;
  const first = form.open + 1 + head[0].length + rest;
  return first >= line || text[first] === "\n" || text[first] === ";" ? inside : column(first);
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
