// Abel in VS Code.

"use strict";

const fs = require("node:fs");
const path = require("node:path");
const vscode = require("vscode");
const forms = require("./forms");
const { FILE, Session, project, summary, suspends } = require("./session");

const NAME = /[^\s,()[\]{}";@^`~\\]+/;
const LIBRARY = "abel-library";

/** The session that is used, if there is one. */
let session;
let output;
let problems;
let status;

function activate(context) {
  output = vscode.window.createOutputChannel("Abel");
  problems = vscode.languages.createDiagnosticCollection("abel");
  status = vscode.window.createStatusBarItem(vscode.StatusBarAlignment.Left);
  const command = (name, action) =>
    vscode.commands.registerCommand(`abel.${name}`, async () => {
      try {
        await action(vscode.window.activeTextEditor);
      } catch (error) {
        vscode.window.showErrorMessage(`Abel: ${error.message}`);
      }
    });
  const { languages } = vscode;
  context.subscriptions.push(
    output,
    problems,
    status,
    command("connect", connect),
    command("start", start),
    command("evalForm", (editor) => evaluate(editor, forms.before)),
    command("evalTop", (editor) => evaluate(editor, forms.top)),
    command("load", load),
    command("type", showType),
    command("interrupt", () => session?.interrupt()),
    command("slurp", (editor) => moveBracket(editor, forms.slurp)),
    command("barf", (editor) => moveBracket(editor, forms.barf)),
    languages.registerHoverProvider("abel", { provideHover }),
    languages.registerDefinitionProvider("abel", { provideDefinition }),
    languages.registerCompletionItemProvider("abel", { provideCompletionItems }, "/"),
    languages.registerSelectionRangeProvider("abel", { provideSelectionRanges }),
    languages.registerOnTypeFormattingEditProvider("abel", { provideOnTypeFormattingEdits }, "\n"),
    languages.registerDocumentRangeFormattingEditProvider("abel", {
      provideDocumentRangeFormattingEdits: (document, range) =>
        indent(document, range.start.line, range.end.line),
    }),
    vscode.workspace.registerTextDocumentContentProvider(LIBRARY, {
      provideTextDocumentContent: async (uri) =>
        (await session?.ask({ op: "source", file: uri.path.slice(1) }))?.text ?? "",
    }),
    { dispose: () => session?.close() },
  );
}

// Sessions

function directory(editor = vscode.window.activeTextEditor) {
  if (editor?.document.uri.scheme === "file") return project(path.dirname(editor.document.fileName));
  const folder = vscode.workspace.workspaceFolders?.[0];
  if (!folder) throw new Error("open a file or a folder first");
  return project(folder.uri.fsPath);
}

async function connect() {
  const root = directory();
  if (!fs.existsSync(path.join(root, FILE))) {
    throw new Error("there is no session here; use the command “Abel: Start a Session”");
  }
  session?.close();
  const next = await Session.connect(root, show, () => {
    if (session === next) {
      session = undefined;
      status.hide();
    }
  });
  session = next;
  status.text = "Abel";
  status.tooltip = `Connected to the session in ${root}`;
  status.show();
}

async function start() {
  if (!vscode.workspace.isTrusted) throw new Error("this folder isn't trusted");
  const root = directory();
  const file = path.join(root, FILE);
  const time = () => fs.statSync(file, { throwIfNoEntry: false })?.mtimeMs;
  const before = time();
  const program = vscode.workspace.getConfiguration("abel").get("program");
  const terminal = vscode.window.createTerminal({
    name: "Abel",
    cwd: root,
    shellPath: program,
    shellArgs: ["repl", "--listen"],
  });
  terminal.show(true);
  for (let tries = 0; time() === undefined || time() === before; tries++) {
    if (tries === 100 || terminal.exitStatus) throw new Error(`\`${program}\` didn't start a session`);
    await new Promise((resolve) => setTimeout(resolve, 100));
  }
  await connect();
}

function current() {
  if (!session) throw new Error("no session; use “Abel: Start a Session” or “Abel: Connect”");
  return session;
}

// Evaluation

function namespace(document) {
  return /^\(ns\s+([^\s,()[\]{}";@^`~\\]+)/m.exec(document.getText())?.[1] ?? "user";
}

/** The fields of a request that say where its code is. */
function place(document, offset) {
  const { line, character } = document.positionAt(offset);
  const file = document.uri.scheme === "file" ? document.fileName : document.uri.toString();
  return { namespace: namespace(document), file, line: line + 1, column: character + 1 };
}

function chosen(editor, choose) {
  const { document, selection } = editor;
  if (!selection.isEmpty) return [document.offsetAt(selection.start), document.offsetAt(selection.end)];
  const form = choose(forms.read(document.getText()), document.offsetAt(selection.active));
  if (!form) throw new Error("there is no form here");
  return [form.start, form.end];
}

async function evaluate(editor, choose) {
  const [from, to] = chosen(editor, choose);
  const text = editor.document.getText().slice(from, to);
  await run({ op: "eval", text, ...place(editor.document, from) });
}

async function load(editor) {
  const { document } = editor;
  const done = await run({ op: "load", file: document.fileName, text: document.getText() });
  if (done.ok) vscode.window.setStatusBarMessage(`Loaded ${path.basename(document.fileName)}`, 5000);
}

async function run(request) {
  problems.clear();
  found.clear();
  const done = await current().ask(request, show);
  if (done.problem) throw new Error(done.problem);
  return done;
}

async function showType(editor) {
  const [from, to] = chosen(editor, forms.before);
  const text = editor.document.getText().slice(from, to);
  const { type } = await run({ op: "type", text, ...place(editor.document, from) });
  if (type) vscode.window.showInformationMessage(type);
}

/** The problems since the last evaluation, by file. */
const found = new Map();

function show(message) {
  const line = (text) => {
    output.appendLine(text);
    vscode.window.setStatusBarMessage(text.slice(0, 200), 10000);
  };
  if (message.diagnostic) {
    output.appendLine(message.diagnostic.rendered);
    output.show(true);
    mark(message.diagnostic);
  } else if (message.out !== undefined || message.err !== undefined) {
    output.append(message.out ?? message.err);
    output.show(true);
  } else if (message.value !== undefined) {
    line(`${message.value} : ${message.type}`);
  } else if (message.defined) {
    line(`${message.defined} : ${message.type}${suspends(message)}`);
  } else if (message.broken) {
    output.appendLine(`This breaks \`${message.broken}\`.`);
  }
}

function mark(diagnostic) {
  const [first, ...others] = diagnostic.places;
  if (!first) return;
  const uri = locate(first.file);
  const text = [diagnostic.message, first.text, ...diagnostic.notes].filter(Boolean).join("\n");
  const severity = vscode.DiagnosticSeverity[diagnostic.severity === "warning" ? "Warning" : "Error"];
  const problem = new vscode.Diagnostic(range(first), text, severity);
  problem.relatedInformation = others.map(
    (other) =>
      new vscode.DiagnosticRelatedInformation(new vscode.Location(locate(other.file), range(other)), other.text),
  );
  const all = [...(found.get(uri.toString()) ?? []), problem];
  found.set(uri.toString(), all);
  problems.set(uri, all);
}

function range(place) {
  return new vscode.Range(place.line - 1, place.column - 1, place["end-line"] - 1, place["end-column"] - 1);
}

/** Where a file is. Those of the library are in Abel. */
function locate(file) {
  const full = path.resolve(session.directory, file);
  return fs.existsSync(full) ? vscode.Uri.file(full) : vscode.Uri.from({ scheme: LIBRARY, path: `/${file}` });
}

// Names

async function describe(document, position) {
  const word = document.getWordRangeAtPosition(position, NAME);
  if (!word || !session) return;
  const name = document.getText(word);
  return (await session.ask({ op: "describe", name, namespace: namespace(document) })).found;
}

async function provideHover(document, position) {
  const found = await describe(document, position);
  if (!found) return;
  const text = new vscode.MarkdownString().appendCodeblock(summary(found), "abel");
  if (found.docs) text.appendMarkdown("\n").appendText(found.docs);
  return new vscode.Hover(text);
}

async function provideDefinition(document, position) {
  const place = (await describe(document, position))?.place;
  return place && new vscode.Location(locate(place.file), range(place));
}

async function provideCompletionItems(document, position) {
  const word = document.getWordRangeAtPosition(position, NAME);
  if (!word || !session) return;
  const prefix = document.getText(word.with({ end: position }));
  const { all } = await session.ask({ op: "complete", prefix, namespace: namespace(document) });
  const kinds = vscode.CompletionItemKind;
  const kind = { type: kinds.Class, case: kinds.EnumMember, namespace: kinds.Module, protocol: kinds.Interface };
  return (all ?? []).map((one) => {
    const item = new vscode.CompletionItem(one.text, kind[one.kind] ?? kinds.Function);
    return Object.assign(item, { detail: one.type ?? one.kind, documentation: one.docs, range: word });
  });
}

// Forms

function provideSelectionRanges(document, positions) {
  const root = forms.read(document.getText());
  const at = (from, to) => new vscode.Range(document.positionAt(from), document.positionAt(to));
  return positions.map((position) => {
    const offset = document.offsetAt(position);
    let all = new vscode.SelectionRange(at(0, root.end));
    const path = forms.around(root, offset);
    for (const form of path.slice(1)) {
      all = new vscode.SelectionRange(at(form.start, form.end), all);
      all = new vscode.SelectionRange(at(form.open + 1, form.end - (form.closed ? 1 : 0)), all);
    }
    const inner = path.pop().items.find((form) => form.start <= offset && offset <= form.end);
    return inner ? new vscode.SelectionRange(at(inner.start, inner.end), all) : all;
  });
}

function provideOnTypeFormattingEdits(document, position) {
  return indent(document, position.line, position.line);
}

function indent(document, from, to) {
  let text = document.getText();
  const edits = [];
  for (let number = from; number <= to; number++) {
    // What was indented before decides about what follows.
    const start = text.split("\n", number).reduce((sum, line) => sum + line.length + 1, 0);
    const column = forms.indentation(text, start);
    const old = /^[ \t]*/.exec(text.slice(start))[0].length;
    const isEmpty = /^[ \t]*\r?(\n|$)/.test(text.slice(start)) && from !== to;
    const next = isEmpty ? 0 : column;
    if (next === null || next === old) continue;
    edits.push(vscode.TextEdit.replace(new vscode.Range(number, 0, number, old), " ".repeat(next)));
    text = text.slice(0, start) + " ".repeat(next) + text.slice(start + old);
  }
  return edits;
}

async function moveBracket(editor, change) {
  const { document, selection } = editor;
  const text = document.getText();
  const move = change(text, document.offsetAt(selection.active));
  if (!move) return;
  const at = (offset) => document.positionAt(offset);
  await editor.edit((edit) => {
    edit.delete(new vscode.Range(at(move.from), at(move.from + 1)));
    edit.insert(at(move.to), text[move.from]);
  });
}

module.exports = { activate, deactivate: () => session?.close() };
