//! The language server: JSON-RPC over two streams, as editors speak it.
//!
//! One thread reads messages and another answers them in order. A project is checked as a whole,
//! shortly after the last change or when an answer needs it.

use crate::query::{self, Completion, Name};
use crate::text::{self, Encoding, Node, Position};
use crate::{Analysis, lint};
use abel_compiler::Target;
use abel_session::{FILE, Project, Unsaved};
use abel_syntax::{Diagnostic, FileId, Span, Token, tokens};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::io::{BufRead, Read, Write};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::mpsc::{Receiver, RecvTimeoutError, channel};
use std::time::Duration;

/// How long nothing must change before the code is checked.
const PAUSE: Duration = Duration::from_millis(150);

/// Codes of the protocol.
const INVALID_REQUEST: i64 = -32600;
const UNKNOWN_METHOD: i64 = -32601;
const INTERNAL_ERROR: i64 = -32603;
const NOT_INITIALIZED: i64 = -32002;
const REQUEST_FAILED: i64 = -32803;

struct Failure {
    code: i64,
    message: String,
}

impl From<String> for Failure {
    fn from(message: String) -> Self {
        Self { code: REQUEST_FAILED, message }
    }
}

type Answer = Result<Value, Failure>;

/// Serves one editor until it leaves. Returns whether it said so before.
pub fn serve(
    input: impl BufRead + Send + 'static,
    output: impl Write + 'static,
    version: &str,
) -> std::io::Result<bool> {
    let (sender, messages) = channel();
    std::thread::spawn(move || {
        let mut input = input;
        while let Some(message) = read(&mut input) {
            if sender.send(message).is_err() {
                break;
            }
        }
    });
    let mut server = Server {
        output: Box::new(output),
        version: version.to_owned(),
        phase: Phase::New,
        encoding: Encoding::Utf16,
        watches: false,
        requests: 0,
        documents: BTreeMap::new(),
        roots: BTreeMap::new(),
    };
    server.run(&messages)
}

/// Reads a message. There is none at the end, or if the stream makes no sense any more.
fn read(input: &mut impl BufRead) -> Option<Value> {
    let mut length = None;
    loop {
        let mut line = String::new();
        if input.read_line(&mut line).ok()? == 0 {
            return None;
        }
        let line = line.trim_end();
        if line.is_empty() {
            break;
        }
        if let Some((name, value)) = line.split_once(':')
            && name.eq_ignore_ascii_case("content-length")
        {
            length = value.trim().parse::<usize>().ok();
        }
    }
    let mut bytes = Vec::new();
    std::io::Read::take(input, length? as u64).read_to_end(&mut bytes).ok()?;
    Some(serde_json::from_slice(&bytes).unwrap_or(Value::Null))
}

#[derive(Clone, Copy, PartialEq)]
enum Phase {
    New,
    Running,
    /// The editor is about to leave.
    Done,
}

/// A file that is open in the editor.
struct Document {
    uri: String,
    text: Arc<str>,
}

/// What is checked together.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Root {
    Project(PathBuf),
    /// A file that isn't a part of any project.
    File(PathBuf),
}

#[derive(Default)]
struct Known {
    /// The last analysis, unless something changed since.
    current: Option<Arc<Analysis>>,
    /// For each file, the last one in which it had no errors.
    good: HashMap<PathBuf, Arc<Analysis>>,
    findings: Vec<lint::Finding>,
    /// The files that the editor shows problems for.
    shown: BTreeSet<PathBuf>,
}

struct Server {
    output: Box<dyn Write>,
    version: String,
    phase: Phase,
    encoding: Encoding,
    /// Whether the editor can tell when files change.
    watches: bool,
    /// How many requests this has sent.
    requests: u64,
    documents: BTreeMap<PathBuf, Document>,
    roots: BTreeMap<Root, Known>,
}

impl Server {
    fn run(&mut self, messages: &Receiver<Value>) -> std::io::Result<bool> {
        loop {
            let is_waiting = self.roots.values().any(|known| known.current.is_none());
            let message = match is_waiting {
                true => match messages.recv_timeout(PAUSE) {
                    Err(RecvTimeoutError::Timeout) => {
                        for root in self.roots.keys().cloned().collect::<Vec<_>>() {
                            self.analysis(&root)?;
                            self.recover(&root);
                        }
                        continue;
                    }
                    Err(RecvTimeoutError::Disconnected) => None,
                    Ok(message) => Some(message),
                },
                false => messages.recv().ok(),
            };
            let Some(message) = message else { return Ok(self.phase == Phase::Done) };
            let method = message["method"].as_str().unwrap_or("").to_owned();
            if method == "exit" {
                return Ok(self.phase == Phase::Done);
            }
            self.handle(&method, &message)?;
        }
    }

    fn send(&mut self, mut message: Value) -> std::io::Result<()> {
        message["jsonrpc"] = "2.0".into();
        let text = message.to_string();
        write!(self.output, "Content-Length: {}\r\n\r\n{text}", text.len())?;
        self.output.flush()
    }

    fn notify(&mut self, method: &str, params: Value) -> std::io::Result<()> {
        self.send(json!({ "method": method, "params": params }))
    }

    fn handle(&mut self, method: &str, message: &Value) -> std::io::Result<()> {
        let params = &message["params"];
        let Some(id) = message.get("id").filter(|id| !id.is_null()).cloned() else {
            if self.phase == Phase::Running {
                self.notified(method, params)?;
            }
            return Ok(());
        };
        if method.is_empty() {
            // The editor answers something.
            return match message.get("result").is_some() || message.get("error").is_some() {
                true => Ok(()),
                false => {
                    let error = json!({ "code": INVALID_REQUEST, "message": "there is no method" });
                    self.send(json!({ "id": id, "error": error }))
                }
            };
        }
        let answer = match (self.phase, method) {
            (Phase::New, "initialize") => Ok(self.initialize(params)),
            (Phase::New, _) => {
                let message = "`initialize` must be first".to_owned();
                Err(Failure { code: NOT_INITIALIZED, message })
            }
            (Phase::Done, _) | (_, "initialize") => {
                let message = format!("`{method}` can't come now");
                Err(Failure { code: INVALID_REQUEST, message })
            }
            (Phase::Running, "shutdown") => {
                self.phase = Phase::Done;
                Ok(Value::Null)
            }
            (Phase::Running, _) => {
                // A mistake in here shouldn't end the editor's session.
                catch_unwind(AssertUnwindSafe(|| self.answer(method, params))).unwrap_or_else(
                    |_| {
                        let message = format!("`{method}` failed, which is a mistake in Abel");
                        Err(Failure { code: INTERNAL_ERROR, message })
                    },
                )
            }
        };
        self.send(match answer {
            Ok(result) => json!({ "id": id, "result": result }),
            Err(Failure { code, message }) => {
                json!({ "id": id, "error": { "code": code, "message": message } })
            }
        })
    }

    fn initialize(&mut self, params: &Value) -> Value {
        self.phase = Phase::Running;
        let capabilities = &params["capabilities"];
        let encodings = capabilities["general"]["positionEncodings"].as_array();
        if encodings.is_some_and(|all| all.iter().any(|encoding| encoding == "utf-8")) {
            self.encoding = Encoding::Utf8;
        }
        let watching = &capabilities["workspace"]["didChangeWatchedFiles"]["dynamicRegistration"];
        self.watches = watching == true;
        json!({
            "serverInfo": { "name": "abel", "version": self.version },
            "capabilities": {
                "positionEncoding": match self.encoding {
                    Encoding::Utf8 => "utf-8",
                    Encoding::Utf16 => "utf-16",
                },
                "textDocumentSync": { "openClose": true, "change": 2, "save": true },
                "hoverProvider": true,
                "definitionProvider": true,
                "referencesProvider": true,
                "documentHighlightProvider": true,
                "documentSymbolProvider": true,
                "workspaceSymbolProvider": true,
                "documentFormattingProvider": true,
                "renameProvider": { "prepareProvider": true },
                "completionProvider": { "triggerCharacters": ["/", ":"] },
                "signatureHelpProvider": { "triggerCharacters": [" "] },
                "codeActionProvider": {
                    "codeActionKinds": ["quickfix", "source.fixAll.abel"]
                },
            },
        })
    }

    fn notified(&mut self, method: &str, params: &Value) -> std::io::Result<()> {
        let uri = params["textDocument"]["uri"].as_str().unwrap_or("");
        let path = path_of(uri);
        match method {
            "initialized" if self.watches => {
                self.requests += 1;
                let watchers = ["**/*.abel", "**/abel.edn", "**/*.wit", "**/*.wasm"]
                    .map(|pattern| json!({ "globPattern": pattern }));
                let registration = json!({
                    "id": "files",
                    "method": "workspace/didChangeWatchedFiles",
                    "registerOptions": { "watchers": watchers },
                });
                let params = json!({ "registrations": [registration] });
                let id = format!("abel-{}", self.requests);
                self.send(
                    json!({ "id": id, "method": "client/registerCapability", "params": params }),
                )?;
            }
            "textDocument/didOpen" => {
                let text = params["textDocument"]["text"].as_str().unwrap_or("").into();
                self.documents.insert(path.clone(), Document { uri: uri.to_owned(), text });
                if !is_library(&path) {
                    self.roots.entry(root_of(&path)).or_default();
                }
                self.changed();
            }
            "textDocument/didChange" => {
                let encoding = self.encoding;
                let Some(document) = self.documents.get_mut(&path) else { return Ok(()) };
                let mut text = document.text.to_string();
                for change in params["contentChanges"].as_array().into_iter().flatten() {
                    let new = change["text"].as_str().unwrap_or("");
                    match change.get("range") {
                        Some(range) => {
                            let from = text::offset(&text, position(&range["start"]), encoding);
                            let to = text::offset(&text, position(&range["end"]), encoding);
                            text.replace_range(from..to.max(from), new);
                        }
                        None => text = new.to_owned(),
                    }
                }
                document.text = text.into();
                self.changed();
            }
            "textDocument/didClose" => {
                self.documents.remove(&path);
                let root = Root::File(path);
                if let Some(known) = self.roots.remove(&root) {
                    for path in known.shown {
                        self.publish(&path, Vec::new())?;
                    }
                }
                self.changed();
            }
            "textDocument/didSave" | "workspace/didChangeWatchedFiles" => {
                // A file can have become a part of a project, or no longer be one.
                let open: Vec<_> =
                    self.documents.keys().filter(|path| !is_library(path)).cloned().collect();
                let roots: BTreeSet<_> = open.iter().map(|path| root_of(path)).collect();
                let old = std::mem::take(&mut self.roots);
                for (root, known) in old {
                    if roots.contains(&root) || matches!(root, Root::Project(_)) {
                        self.roots.insert(root, known);
                        continue;
                    }
                    for path in known.shown {
                        self.publish(&path, Vec::new())?;
                    }
                }
                roots.into_iter().for_each(|root| {
                    self.roots.entry(root).or_default();
                });
                self.changed();
            }
            _ => {}
        }
        Ok(())
    }

    /// Everything must be checked again.
    fn changed(&mut self) {
        self.roots.values_mut().for_each(|known| known.current = None);
    }

    fn unsaved(&self) -> Unsaved {
        let all = self.documents.iter();
        Arc::new(all.map(|(path, document)| (path.clone(), document.text.clone())).collect())
    }

    /// The analysis of what the editor has now.
    fn analysis(&mut self, root: &Root) -> std::io::Result<Option<Arc<Analysis>>> {
        let unsaved = self.unsaved();
        let Some(known) = self.roots.get_mut(root) else { return Ok(None) };
        if let Some(current) = &known.current {
            return Ok(Some(current.clone()));
        }
        let found = catch_unwind(AssertUnwindSafe(|| {
            let found = analyze(root, &unsaved)?;
            let findings = query::findings(&found);
            Ok((found, findings))
        }));
        let (found, findings) = match found {
            Ok(Ok(found)) => found,
            failed => {
                let message = match failed {
                    Ok(Err(message)) => message,
                    _ => "the code can't be checked, which is a mistake in Abel".to_owned(),
                };
                // It is tried again after the next change.
                known.current = known.good.values().next().cloned();
                self.notify("window/logMessage", json!({ "type": 1, "message": message }))?;
                return Ok(self.roots[root].current.clone());
            }
        };
        let found = Arc::new(found);
        for (path, _) in found.good() {
            known.good.insert(path.to_owned(), found.clone());
        }
        known.current = Some(found.clone());
        known.findings = findings;
        self.show(root, &found)?;
        Ok(Some(found))
    }

    /// Finds out more about files with errors.
    fn recover(&mut self, root: &Root) {
        let unsaved = self.unsaved();
        let Some(known) = self.roots.get_mut(root) else { return };
        let Some(current) = known.current.clone().filter(|current| current.has_errors()) else {
            return;
        };
        let check = |unsaved: &Unsaved| analyze(root, unsaved);
        let found = || query::recover(&current, &unsaved, check);
        let Ok(Some(found)) = catch_unwind(AssertUnwindSafe(found)) else { return };
        let found = Arc::new(found);
        for (path, _) in found.good() {
            known.good.insert(path.to_owned(), found.clone());
        }
    }

    /// Tells the editor all problems.
    fn show(&mut self, root: &Root, found: &Analysis) -> std::io::Result<()> {
        let mut all: BTreeMap<PathBuf, Vec<Value>> = BTreeMap::new();
        let known = &self.roots[root];
        known.shown.iter().for_each(|path| {
            all.insert(path.clone(), Vec::new());
        });
        for diagnostic in &found.diagnostics {
            let (path, problem) = self.problem(root, found, diagnostic);
            all.entry(path).or_default().push(problem);
        }
        for finding in &known.findings {
            let Some(path) = found.path(finding.span.file) else { continue };
            let mut problem = json!({
                "range": self.range(found, finding.span),
                "severity": 2,
                "source": "abel lint",
                "code": finding.rule,
                "message": finding.message,
            });
            if finding.rule.starts_with("unused-") {
                // Editors show this in gray.
                problem["tags"] = json!([1]);
            }
            all.entry(path.to_owned()).or_default().push(problem);
        }
        let shown = all.iter().filter(|(_, problems)| !problems.is_empty());
        let shown = shown.map(|(path, _)| path.clone()).collect();
        self.roots.get_mut(root).unwrap().shown = shown;
        for (path, problems) in all {
            self.publish(&path, problems)?;
        }
        Ok(())
    }

    fn publish(&mut self, path: &Path, problems: Vec<Value>) -> std::io::Result<()> {
        let params = json!({ "uri": self.uri(path), "diagnostics": problems });
        self.notify("textDocument/publishDiagnostics", params)
    }

    fn problem(&self, root: &Root, found: &Analysis, diagnostic: &Diagnostic) -> (PathBuf, Value) {
        // What is wrong in the library was caused elsewhere.
        let labels = &diagnostic.labels;
        let main = labels.iter().position(|label| found.path(label.span.file).is_some());
        let (path, range) = match main {
            Some(main) => {
                let span = labels[main].span;
                (found.path(span.file).unwrap().to_owned(), self.range(found, span))
            }
            None => {
                let path = match root {
                    Root::Project(root) => root.join(FILE),
                    Root::File(file) => file.clone(),
                };
                let start = json!({ "line": 0, "character": 0 });
                (path, json!({ "start": start, "end": start }))
            }
        };
        let text = main.map_or("", |main| &labels[main].text);
        let parts = [diagnostic.message.as_str(), text].into_iter();
        let parts = parts.chain(diagnostic.notes.iter().map(String::as_str));
        let message = parts.filter(|part| !part.is_empty()).collect::<Vec<_>>().join("\n");
        let others = labels.iter().enumerate().filter(|(i, label)| {
            Some(*i) != main && !label.text.is_empty() && found.path(label.span.file).is_some()
        });
        let related: Vec<_> = others
            .map(|(_, label)| {
                json!({ "location": self.location(found, label.span), "message": label.text })
            })
            .collect();
        let problem = json!({
            "range": range,
            "severity": if diagnostic.is_warning { 2 } else { 1 },
            "source": "abel",
            "message": message,
            "relatedInformation": related,
        });
        (path, problem)
    }

    // Places

    fn uri(&self, path: &Path) -> String {
        self.documents.get(path).map_or_else(|| uri_of(path), |document| document.uri.clone())
    }

    fn range_in(&self, text: &str, range: std::ops::Range<usize>) -> Value {
        let [start, end] = [range.start, range.end].map(|offset| {
            let Position { line, character } = text::position(text, offset, self.encoding);
            json!({ "line": line, "character": character })
        });
        json!({ "start": start, "end": end })
    }

    fn range(&self, found: &Analysis, span: Span) -> Value {
        let text = found.sources.text(span.file);
        self.range_in(&text, span.start as usize..span.end as usize)
    }

    /// Where something is. A file of the library is written to where editors can open it.
    fn location(&self, found: &Analysis, span: Span) -> Option<Value> {
        let uri = match found.path(span.file) {
            Some(path) => self.uri(path),
            None => {
                let name = found.sources.name(span.file);
                uri_of(&library_file(name, &found.sources.text(span.file)).ok()?)
            }
        };
        Some(json!({ "uri": uri, "range": self.range(found, span) }))
    }

    /// The file and place that a request is about.
    fn asked(&self, params: &Value) -> Result<(PathBuf, Arc<str>, usize), Failure> {
        let (path, text) = self.document(params)?;
        let offset = text::offset(&text, position(&params["position"]), self.encoding);
        Ok((path, text, offset))
    }

    fn document(&self, params: &Value) -> Result<(PathBuf, Arc<str>), Failure> {
        let path = path_of(params["textDocument"]["uri"].as_str().unwrap_or(""));
        match self.documents.get(&path) {
            Some(document) => Ok((path, document.text.clone())),
            None => Err(format!("{} isn't open", path.display()).into()),
        }
    }

    /// The current analysis of a file.
    fn checked(&mut self, path: &Path) -> Result<Option<(Arc<Analysis>, FileId)>, Failure> {
        let found = self.analysis(&root_of(path)).map_err(|e| e.to_string())?;
        Ok(found.and_then(|found| {
            let file = *found.files.get(path)?;
            Some((found, file))
        }))
    }

    /// The last analysis of a file in which it had no errors, or that left them out.
    fn good(&mut self, path: &Path) -> Option<Arc<Analysis>> {
        let root = root_of(path);
        if !self.roots.get(&root)?.good.contains_key(path) {
            self.analysis(&root).ok()?;
            if !self.roots.get(&root)?.good.contains_key(path) {
                self.recover(&root);
            }
        }
        self.roots.get(&root)?.good.get(path).cloned()
    }

    fn named(&mut self, params: &Value) -> Result<Option<(Arc<Analysis>, FileId, Name)>, Failure> {
        let (path, _, offset) = self.asked(params)?;
        let Some((found, file)) = self.checked(&path)? else { return Ok(None) };
        let name = found.name_at(file, offset);
        Ok(name.map(|name| (found, file, name)))
    }

    // Requests

    fn answer(&mut self, method: &str, params: &Value) -> Answer {
        match method {
            "textDocument/hover" => self.hover(params),
            "textDocument/definition" => self.definition(params),
            "textDocument/references" => {
                let with_definition = params["context"]["includeDeclaration"] == true;
                let Some((found, _, name)) = self.named(params)? else { return Ok(Value::Null) };
                let places: BTreeSet<_> = (name.targets.iter())
                    .flat_map(|target| found.places(target, with_definition))
                    .filter(|span| found.path(span.file).is_some())
                    .collect();
                Ok(places.into_iter().filter_map(|span| self.location(&found, span)).collect())
            }
            "textDocument/documentHighlight" => {
                let Some((found, file, name)) = self.named(params)? else { return Ok(Value::Null) };
                let places = name.targets.iter().flat_map(|target| found.places(target, true));
                let places: BTreeSet<_> = places.filter(|span| span.file == file).collect();
                let highlight = |span| json!({ "range": self.range(&found, span) });
                Ok(places.into_iter().map(highlight).collect())
            }
            "textDocument/prepareRename" => {
                let Some((found, _, name)) = self.named(params)? else {
                    return Err("this can't be renamed".to_owned().into());
                };
                let (_, old) = query::renamable(&found, &name)?;
                let span = query::core(&found.sources, name.span, &old)
                    .ok_or_else(|| "a macro makes this name".to_owned())?;
                Ok(json!({ "range": self.range(&found, span), "placeholder": old }))
            }
            "textDocument/rename" => self.rename(params),
            "textDocument/completion" => self.completion(params),
            "textDocument/signatureHelp" => self.signature(params),
            "textDocument/documentSymbol" => {
                let (_, text) = self.document(params)?;
                let root = Node::read(&text);
                let symbol = |one: text::Outline| {
                    json!({
                        "name": one.name,
                        "kind": symbol_kind(one.keyword),
                        "range": self.range_in(&text, one.range),
                        "selectionRange": self.range_in(&text, one.name_range),
                    })
                };
                Ok(text::outline(&root).into_iter().map(symbol).collect())
            }
            "workspace/symbol" => self.symbols(params["query"].as_str().unwrap_or("")),
            "textDocument/formatting" => {
                let (_, text) = self.document(params)?;
                // One that isn't complete stays as it is. The editor shows why already.
                let Ok(new) = abel_syntax::format(&text) else { return Ok(Value::Null) };
                Ok(self.difference(&text, &new).into_iter().collect())
            }
            "textDocument/codeAction" => self.actions(params),
            _ => {
                let message = format!("`{method}` isn't supported");
                Err(Failure { code: UNKNOWN_METHOD, message })
            }
        }
    }

    fn hover(&mut self, params: &Value) -> Answer {
        let (path, text, offset) = self.asked(params)?;
        let show = |range: Value, (line, docs): (String, String)| {
            let value = format!("```abel\n{line}\n```\n{docs}");
            let contents = json!({ "kind": "markdown", "value": value.trim_end() });
            json!({ "contents": contents, "range": range })
        };
        if let Some((found, _, name)) = self.named(params)?
            && let Some(shown) = name.targets.iter().find_map(|target| found.explain(target))
        {
            return Ok(show(self.range(&found, name.span), shown));
        }
        // Forms of the language aren't defined anywhere, and nothing is known about what
        // follows an error.
        let current = self.checked(&path)?.map(|(found, _)| found);
        let all = [self.good(&path), current];
        let guess = all.iter().flatten().find_map(|known| query::guess(known, &text, offset));
        Ok(guess.zip(text::word(&text, offset)).map_or(Value::Null, |(found, range)| {
            show(self.range_in(&text, range), query::explain(&found))
        }))
    }

    fn definition(&mut self, params: &Value) -> Answer {
        let (path, text, offset) = self.asked(params)?;
        if let Some((found, _, name)) = self.named(params)? {
            let places: BTreeSet<_> =
                name.targets.iter().filter_map(|target| found.place(target)).collect();
            if !places.is_empty() {
                let all = places.into_iter().filter_map(|span| self.location(&found, span));
                return Ok(all.collect());
            }
        }
        let Some(known) = self.good(&path) else { return Ok(Value::Null) };
        let Some(found) = query::guess(&known, &text, offset) else { return Ok(Value::Null) };
        let Some(span) = found.span else { return Ok(Value::Null) };
        // The file can have changed since.
        if let Some(home) = known.path(span.file)
            && let Some(document) = self.documents.get(home)
        {
            let root = Node::read(&document.text);
            let now = text::outline(&root).into_iter().find(|one| one.name == found.name);
            if let Some(now) = now {
                let range = self.range_in(&document.text, now.name_range);
                return Ok(json!([{ "uri": document.uri, "range": range }]));
            }
        }
        Ok(self.location(&known, span).into_iter().collect())
    }

    fn rename(&mut self, params: &Value) -> Answer {
        let new = params["newName"].as_str().unwrap_or("").to_owned();
        let (path, ..) = self.asked(params)?;
        if self.checked(&path)?.is_some_and(|(found, _)| found.has_errors()) {
            return Err(query::HAS_ERRORS.to_owned().into());
        }
        let Some((found, _, name)) = self.named(params)? else {
            return Err("this can't be renamed".to_owned().into());
        };
        let root = root_of(&path);
        let unsaved = self.unsaved();
        let edits =
            query::rename(&found, &name, &new, &unsaved, |unsaved| analyze(&root, unsaved))?;
        let edits = edits.iter().map(|(path, edits)| (self.uri(path), self.edits(&found, edits)));
        Ok(json!({ "changes": edits.collect::<serde_json::Map<_, _>>() }))
    }

    fn edits(&self, found: &Analysis, edits: &[(Span, String)]) -> Value {
        let edit = |(span, new): &(Span, String)| json!({ "range": self.range(found, *span), "newText": new });
        edits.iter().map(edit).collect()
    }

    fn completion(&mut self, params: &Value) -> Answer {
        let (path, text, offset) = self.asked(params)?;
        // While somebody types, what is there rarely has no errors.
        let known = match self.good(&path) {
            Some(known) => known,
            None => match self.checked(&path)? {
                Some((found, _)) => found,
                None => return Ok(Value::Null),
            },
        };
        let root = match root_of(&path) {
            Root::Project(root) => Some(root),
            Root::File(_) => None,
        };
        let (start, all) = query::complete(&known, &text, offset, root.as_deref());
        let end = text::word(&text, offset).map_or(offset, |range| range.end);
        let range = self.range_in(&text, start..end);
        let item = |one: Completion| {
            json!({
                "label": one.text,
                "kind": completion_kind(one.kind),
                "detail": one.detail,
                "documentation": { "kind": "markdown", "value": one.docs },
                "filterText": one.text,
                "textEdit": { "range": range, "newText": one.text },
            })
        };
        // Local names are what is most likely meant.
        let mut items: Vec<_> = all.into_iter().map(item).collect();
        for item in &mut items {
            let rank = if item["detail"] == "local" { 0 } else { 1 };
            item["sortText"] = format!("{rank}{}", item["label"].as_str().unwrap()).into();
        }
        Ok(items.into())
    }

    fn signature(&mut self, params: &Value) -> Answer {
        let (path, text, offset) = self.asked(params)?;
        let root = Node::read(&text);
        let Some((_, name, argument)) = query::call(&root, offset) else { return Ok(Value::Null) };
        // The name is before what is being written, so that the last good analysis has it.
        let current = self.checked(&path)?;
        let named = current.as_ref().and_then(|(found, file)| {
            Some((found.clone(), found.name_at(*file, name.start)?.targets))
        });
        let guessed = || {
            let known = self.good(&path)?;
            let found = query::guess(&known, &text, name.start)?;
            let target = Target::Def { namespace: found.namespace, name: found.name };
            Some((known, BTreeSet::from([target])))
        };
        let Some((found, targets)) = named.or_else(guessed) else { return Ok(Value::Null) };
        let Some((label, places)) = targets.iter().find_map(|target| found.signature(target))
        else {
            return Ok(Value::Null);
        };
        let docs = targets.iter().find_map(|target| found.explain(target)).map(|(_, docs)| docs);
        // Labels are counted in UTF-16, whatever positions are in.
        let count = |end: usize| label[..end].encode_utf16().count();
        let parameters: Vec<_> = (places.iter())
            .map(|(start, end)| json!({ "label": [count(*start), count(*end)] }))
            .collect();
        // The rest of a macro's arguments belong to its last parameter.
        let active = argument.min(places.len().saturating_sub(1));
        let signature = json!({
            "label": label,
            "documentation": { "kind": "markdown", "value": docs.unwrap_or_default() },
            "parameters": parameters,
        });
        Ok(json!({ "signatures": [signature], "activeSignature": 0, "activeParameter": active }))
    }

    fn symbols(&mut self, query: &str) -> Answer {
        let roots: Vec<_> = self.roots.keys().cloned().collect();
        let mut all = Vec::new();
        for root in roots {
            let Some(found) = self.analysis(&root).map_err(|e| e.to_string())? else { continue };
            for path in &found.own {
                let Some(file) = found.files.get(path) else { continue };
                let text = found.sources.text(*file);
                let node = Node::read(&text);
                for one in text::outline(&node).into_iter().filter(|one| matches(one.name, query)) {
                    let range = self.range_in(&text, one.name_range);
                    all.push(json!({
                        "name": one.name,
                        "kind": symbol_kind(one.keyword),
                        "containerName": text::namespace(&node),
                        "location": { "uri": self.uri(path), "range": range },
                    }));
                }
            }
        }
        Ok(all.into())
    }

    /// The smallest edit that makes one text of another, in whole lines.
    fn difference(&self, old: &str, new: &str) -> Option<Value> {
        if old == new {
            return None;
        }
        let lines = old.split_inclusive('\n').zip(new.split_inclusive('\n'));
        let start: usize = lines.take_while(|(a, b)| a == b).map(|(a, _)| a.len()).sum();
        let (old_rest, new_rest) = (&old[start..], &new[start..]);
        let lines = old_rest.split_inclusive('\n').rev().zip(new_rest.split_inclusive('\n').rev());
        let end: usize = lines.take_while(|(a, b)| a == b).map(|(a, _)| a.len()).sum();
        let range = self.range_in(old, start..old.len() - end);
        Some(json!({ "range": range, "newText": new_rest[..new_rest.len() - end] }))
    }

    fn actions(&mut self, params: &Value) -> Answer {
        let (path, text) = self.document(params)?;
        let Some((found, file)) = self.checked(&path)? else { return Ok(Value::Null) };
        let only = params["context"]["only"].as_array();
        let wants = |kind: &str| {
            only.is_none_or(|all| {
                let mut all = all.iter().filter_map(Value::as_str);
                all.any(|asked| kind == asked || kind.starts_with(&format!("{asked}.")))
            })
        };
        let [from, to] = ["start", "end"]
            .map(|end| text::offset(&text, position(&params["range"][end]), self.encoding) as u32);
        let uri = self.uri(&path);
        let findings = &self.roots[&root_of(&path)].findings;
        let own: Vec<_> = findings.iter().filter(|finding| finding.span.file == file).collect();
        let mut actions = Vec::new();
        for finding in own.iter().filter(|f| f.span.start <= to && from <= f.span.end) {
            if !wants("quickfix") {
                break;
            }
            let mut add = |title: &str, edits: Value, is_preferred: bool| {
                actions.push(json!({
                    "title": title,
                    "kind": "quickfix",
                    "isPreferred": is_preferred,
                    "edit": { "changes": { uri.clone(): edits } },
                }));
            };
            if let Some(fix) = &finding.fix {
                add(&fix.title, self.edits(&found, &fix.edits), fix.is_automatic);
            }
            if finding.rule != "needless-allow" {
                let (at, new) = allowing(&text, finding.span.start as usize, finding.rule);
                let edit = json!([{ "range": self.range_in(&text, at..at), "newText": new }]);
                add(&format!("Allow `{}` here", finding.rule), edit, false);
            }
        }
        let own: Vec<_> = own.into_iter().cloned().collect();
        if wants("source.fixAll.abel")
            && let Some(new) = lint::fixed(&text, &own)
        {
            actions.push(json!({
                "title": "Fix all that can be fixed automatically",
                "kind": "source.fixAll.abel",
                "edit": { "changes": { uri: self.difference(&text, &new).into_iter().collect::<Value>() } },
            }));
        }
        Ok(actions.into())
    }
}

fn analyze(root: &Root, unsaved: &Unsaved) -> Result<Analysis, String> {
    match root {
        Root::Project(root) => Analysis::project(root, unsaved),
        Root::File(path) => {
            let text = match unsaved.get(path) {
                Some(text) => text.to_string(),
                None => {
                    std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?
                }
            };
            Analysis::file(path, &text, unsaved)
        }
    }
}

/// The comment that turns a rule off for what starts at a place, and where to write it.
fn allowing(text: &str, offset: usize, rule: &str) -> (usize, String) {
    let start = text[..offset].rfind('\n').map_or(0, |at| at + 1);
    let end = text[offset..].find('\n').map_or(text.len(), |at| offset + at);
    let end = start + text[start..end].trim_end().len();
    let mut at = 0;
    let has_comment = tokens(text).any(|token| {
        at += token.text().len();
        matches!(token, Token::Comment(_)) && start < at && at <= end
    });
    match has_comment {
        // It counts for the form that the line starts with.
        true => {
            let space: String = text[start..].chars().take_while(|c| *c == ' ').collect();
            (start, format!("{space}; lint: allow {rule}\n"))
        }
        false => (end, format!(" ; lint: allow {rule}")),
    }
}

/// Whether the letters of a query are in a name in the same order.
fn matches(name: &str, query: &str) -> bool {
    let mut letters = name.chars().flat_map(char::to_lowercase);
    query.chars().flat_map(char::to_lowercase).all(|c| letters.any(|letter| letter == c))
}

fn symbol_kind(keyword: &str) -> u8 {
    match keyword {
        "defrecord" => 23,
        "defvariant" => 10,
        "defprotocol" => 11,
        "def" | "deflazy" => 13,
        _ => 12,
    }
}

fn completion_kind(kind: &str) -> u8 {
    match kind {
        "function" | "built in" | "macro" => 3,
        "method" => 2,
        "constructor" => 4,
        "field" => 5,
        "local" | "value" => 6,
        "type" => 22,
        "protocol" => 8,
        "namespace" => 9,
        "case" => 20,
        _ => 14,
    }
}

fn position(value: &Value) -> Position {
    let number = |name: &str| value[name].as_u64().unwrap_or(0) as usize;
    Position { line: number("line"), character: number("character") }
}

/// What a file belongs to.
fn root_of(path: &Path) -> Root {
    let project = path.parent().and_then(Project::find);
    let is_part = |root: &PathBuf| {
        path.ends_with(FILE)
            || Project::files(root, false).is_ok_and(|files| files.iter().any(|file| file == path))
            // The project file has an error, or this isn't saved yet.
            || !path.exists()
            || Project::files(root, false).is_err()
    };
    match project.filter(is_part) {
        Some(root) => Root::Project(root),
        None => Root::File(path.to_owned()),
    }
}

/// The path that a URI names. One without a file gets a path that no file has.
fn path_of(uri: &str) -> PathBuf {
    let Some(rest) = uri.strip_prefix("file://") else { return PathBuf::from(uri) };
    // The name of a computer can be first, but only `localhost` makes sense.
    let rest = rest.strip_prefix("localhost").unwrap_or(rest);
    let mut bytes = Vec::new();
    let mut all = rest.as_bytes().iter();
    while let Some(&byte) = all.next() {
        let digits = all.as_slice().get(..2).and_then(|digits| std::str::from_utf8(digits).ok());
        match digits.filter(|_| byte == b'%').and_then(|d| u8::from_str_radix(d, 16).ok()) {
            Some(decoded) => {
                bytes.push(decoded);
                all.nth(1);
            }
            None => bytes.push(byte),
        }
    }
    let text = String::from_utf8_lossy(&bytes).into_owned();
    match cfg!(windows) {
        // `/c:/a` is `c:/a`.
        true => PathBuf::from(text.trim_start_matches('/')),
        false => PathBuf::from(text),
    }
}

fn uri_of(path: &Path) -> String {
    let text = path.display().to_string();
    if text.contains("://") || text.starts_with("untitled:") {
        return text;
    }
    let text = if cfg!(windows) { format!("/{}", text.replace('\\', "/")) } else { text };
    let mut uri = "file://".to_owned();
    for byte in text.bytes() {
        match byte {
            b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'/' | b'-' | b'_' | b'.' | b'~' => {
                uri.push(byte as char);
            }
            _ => uri += &format!("%{byte:02X}"),
        }
    }
    uri
}

/// Where the files of the library are, for editors.
fn library() -> Option<PathBuf> {
    let variable =
        |name| std::env::var_os(name).filter(|value| !value.is_empty()).map(PathBuf::from);
    let cache = variable("XDG_CACHE_HOME").or_else(|| match std::env::consts::OS {
        "macos" => Some(variable("HOME")?.join("Library/Caches")),
        "windows" => variable("LOCALAPPDATA"),
        _ => Some(variable("HOME")?.join(".cache")),
    })?;
    Some(cache.join("abel").join(env!("CARGO_PKG_VERSION")))
}

fn is_library(path: &Path) -> bool {
    library().is_some_and(|library| path.starts_with(library))
}

/// Writes a file of the library, unless it is there.
fn library_file(name: &str, text: &str) -> std::io::Result<PathBuf> {
    let directory = library().ok_or_else(|| std::io::Error::other("there is no home directory"))?;
    // Interfaces have names such as `wasi:cli/exit@0.3.0`.
    let mut name = name.replace(':', "-");
    if !name.ends_with(".abel") {
        name += ".abel";
    }
    let path = directory.join(name);
    if std::fs::read_to_string(&path).is_ok_and(|old| old == text) {
        return Ok(path);
    }
    std::fs::create_dir_all(path.parent().unwrap())?;
    // Another server can do the same now.
    let new = path.with_extension(format!("new-{}", std::process::id()));
    std::fs::write(&new, text)?;
    let mut access = new.metadata()?.permissions();
    access.set_readonly(true);
    std::fs::set_permissions(&new, access)?;
    std::fs::rename(&new, &path)?;
    Ok(path)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn uris() {
        for (path, uri) in
            [("/a/b c/ü.abel", "file:///a/b%20c/%C3%BC.abel"), ("/a+b", "file:///a%2Bb")]
        {
            assert_eq!(uri_of(Path::new(path)), uri);
            assert_eq!(path_of(uri), Path::new(path));
        }
        assert_eq!(path_of("file:///a%"), Path::new("/a%"));
        assert_eq!(uri_of(&path_of("untitled:Untitled-1")), "untitled:Untitled-1");
    }

    #[test]
    fn comments_that_allow() {
        let allow = |text: &str| {
            let at = text.find("let").unwrap();
            let (at, new) = allowing(text, at, "r");
            format!("{}{new}{}", &text[..at], &text[at..])
        };
        assert_eq!(allow("(a\n  (let [])\n  b)"), "(a\n  (let []) ; lint: allow r\n  b)");
        assert_eq!(
            allow("(a\n  (let []) ; c\n  b)"),
            "(a\n  ; lint: allow r\n  (let []) ; c\n  b)"
        );
    }
}
