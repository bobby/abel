// The connection to `abel repl --listen`. `docs/editors.md` describes the messages.

"use strict";

const fs = require("node:fs");
const net = require("node:net");
const path = require("node:path");

const FILE = ".abel-repl";

/** The closest directory with a session, or with a project, from a directory up. */
function project(directory) {
  for (const name of [FILE, "abel.edn"]) {
    for (let at = directory; ; at = path.dirname(at)) {
      if (fs.existsSync(path.join(at, name))) return at;
      if (path.dirname(at) === at) break;
    }
  }
  return directory;
}

class Session {
  /** Connects to the session of a project. */
  static async connect(directory, onMessage = () => {}, onEnd = () => {}) {
    const { address, token } = JSON.parse(fs.readFileSync(path.join(directory, FILE), "utf8"));
    const colon = address.lastIndexOf(":");
    const host = address.slice(0, colon).replace(/^\[|\]$/g, "");
    const session = new Session(directory, onMessage);
    await new Promise((resolve, reject) => {
      session.socket = net.connect(Number(address.slice(colon + 1)), host, resolve);
      session.socket.on("error", reject);
    });
    session.socket.setEncoding("utf8");
    session.socket.on("data", (text) => session.receive(text));
    session.socket.on("close", () => {
      session.waiting.forEach((one) => one.reject(new Error("the session ended")));
      session.waiting.clear();
      onEnd();
    });
    session.welcome = await session.ask({ op: "hello", token });
    if (session.welcome.problem) throw new Error(session.welcome.problem);
    return session;
  }

  constructor(directory, onMessage) {
    Object.assign(this, { directory, onMessage, count: 0, rest: "", waiting: new Map() });
  }

  receive(text) {
    const lines = (this.rest + text).split("\n");
    this.rest = lines.pop();
    for (const line of lines) {
      const message = JSON.parse(line);
      const waiting = this.waiting.get(message.id);
      if (!waiting) {
        // A task failed.
        this.onMessage(message);
      } else if (message.done) {
        this.waiting.delete(message.id);
        waiting.resolve(message);
      } else {
        waiting.onMessage(message);
      }
    }
  }

  /** Sends a request. Returns the last message of the answer. */
  ask(request, onMessage = () => {}) {
    const id = ++this.count;
    return new Promise((resolve, reject) => {
      this.waiting.set(id, { resolve, reject, onMessage });
      this.socket.write(`${JSON.stringify({ id, ...request })}\n`);
    });
  }

  /** Stops what this editor is evaluating. */
  interrupt() {
    this.socket.write(`${JSON.stringify({ id: ++this.count, op: "interrupt" })}\n`);
  }

  close() {
    this.socket.end();
  }
}

/** Whether a function can suspend, unless it never does. */
function suspends(found) {
  return { may: ", may suspend", depends: ", suspends if its arguments do" }[found.suspends] ?? "";
}

/** One line about a name. */
function summary(found) {
  return `${found.namespace}/${found.name} : ${found.type ?? found.kind}${suspends(found)}`;
}

module.exports = { FILE, Session, project, summary, suspends };
