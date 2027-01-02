//! The files that would have the definitions of a session.

use abel_syntax::{Form, Kind, Located, Place, Sources, read_all};
use std::collections::BTreeMap;
use std::sync::Arc;

/// Where a form was typed.
#[derive(Clone, Debug)]
pub(crate) struct Origin {
    pub file: String,
    /// This counts from 1.
    pub line: usize,
    /// What is before it in its line.
    pub before: String,
}

#[derive(Clone)]
struct Piece {
    /// What it defines, if that is known. A later form with the same replaces it.
    key: Option<String>,
    /// What is between it and the one before, such as comments.
    before: String,
    text: String,
    /// Only for those that no file had when they came.
    origin: Option<Origin>,
}

/// The file of one namespace.
#[derive(Clone)]
pub(crate) struct Draft {
    pub file: String,
    pieces: Vec<Arc<Piece>>,
    /// What follows the last form.
    rest: String,
}

/// How the definitions of a session differ from the files.
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct Differences {
    pub only_here: Vec<String>,
    pub changed: Vec<String>,
    pub only_in_files: Vec<String>,
}

fn head(form: &Form) -> Option<&str> {
    form.list()?.first()?.name()
}

/// The name of the namespace that an `ns` form is for.
fn namespace(form: &Form) -> Option<&str> {
    (head(form)? == "ns").then(|| form.list()?.get(1)?.name())?
}

fn key(form: &Form) -> Option<String> {
    let items = form.list()?;
    let text = |index: usize| items.get(index).map(Form::to_string);
    Some(match items.first()?.name()? {
        "ns" => "ns".to_owned(),
        "extend" => format!("(extend {} {})", text(1)?, text(2)?),
        // What a macro makes probably has this name too.
        _ => items.get(1)?.name()?.to_owned(),
    })
}

/// What an `ns` form requires, as it is written.
fn requires(form: &Form) -> Vec<String> {
    let clauses = form.list().into_iter().flatten().filter_map(Form::list);
    let clauses = clauses.filter(|clause| {
        matches!(clause.first().map(|first| &first.kind), Some(Kind::Keyword(k)) if *k.name == *"require")
    });
    clauses.flat_map(|clause| &clause[1..]).map(Form::to_string).collect()
}

fn read(text: &str) -> Vec<Form> {
    // It was compiled before.
    read_all(Sources::default().add("", text), text).unwrap_or_default()
}

impl Draft {
    fn new(file: &str, text: &str) -> Self {
        let (mut pieces, mut end) = (Vec::new(), 0);
        for form in read(text) {
            let (start, stop) = (form.span.start as usize, form.span.end as usize);
            pieces.push(Arc::new(Piece {
                key: key(&form),
                before: text[end..start].to_owned(),
                text: text[start..stop].to_owned(),
                origin: None,
            }));
            end = stop;
        }
        Self { file: file.to_owned(), pieces, rest: text[end..].to_owned() }
    }

    fn find(&mut self, key: &str) -> Option<&mut Piece> {
        let piece = self.pieces.iter_mut().find(|piece| piece.key.as_deref() == Some(key));
        piece.map(Arc::make_mut)
    }

    fn put(&mut self, key: Option<String>, text: &str, origin: Origin) {
        if let Some(piece) = key.as_deref().and_then(|key| self.find(key)) {
            if piece.text != text {
                (piece.text, piece.origin) = (text.to_owned(), Some(origin));
            }
            return;
        }
        let before = "\n\n".to_owned();
        let piece = Piece { key, before, text: text.to_owned(), origin: Some(origin) };
        self.pieces.push(Arc::new(piece));
    }

    /// An `ns` form at the prompt often only names what is new, so the rest stays.
    fn add_requires(&mut self, form: &Form, origin: Origin) {
        let Some(piece) = self.find("ns") else { return };
        let known: Vec<_> = read(&piece.text).iter().flat_map(requires).collect();
        let new: Vec<_> = requires(form).into_iter().filter(|one| !known.contains(one)).collect();
        if !new.is_empty()
            && let Some(start) = piece.text.strip_suffix(')')
        {
            piece.text = format!("{start}\n  (:require {}))", new.join(" "));
            piece.origin = Some(origin);
        }
    }

    pub fn text(&self) -> String {
        let mut text = String::new();
        for piece in &self.pieces {
            text += &piece.before;
            text += &piece.text;
        }
        text + &self.rest
    }

    /// The form at an offset in the text, if it was typed, and where it starts.
    fn typed_at(&self, offset: usize) -> Option<(usize, usize, &Origin)> {
        let mut start = 0;
        for (index, piece) in self.pieces.iter().enumerate() {
            start += piece.before.len();
            if (start..start + piece.text.len()).contains(&offset) {
                return piece.origin.as_ref().map(|origin| (index, start, origin));
            }
            start += piece.text.len();
        }
        None
    }
}

/// The files of a session, by namespace. Copies share their parts.
#[derive(Clone, Default)]
pub(crate) struct Drafts(pub BTreeMap<String, Draft>);

impl Drafts {
    /// A file was loaded. What it lacks and was typed is still there.
    pub fn load(&mut self, file: &str, text: &str) {
        let mut draft = Draft::new(file, text);
        let name = read(text).first().and_then(namespace).unwrap_or("user").to_owned();
        for piece in self.0.remove(&name).into_iter().flat_map(|old| old.pieces) {
            let is_ns = piece.key.as_deref() == Some("ns");
            let is_known = piece.key.as_deref().is_some_and(|key| draft.find(key).is_some());
            if let Some(origin) = &piece.origin
                && !is_ns
                && !is_known
            {
                draft.put(piece.key.clone(), &piece.text, origin.clone());
            }
        }
        self.0.insert(name, draft);
    }

    /// A form was evaluated in a namespace, and defined something or was an `ns` form.
    pub fn add(&mut self, within: &str, text: &str, origin: Origin) {
        let forms = read(text);
        let Some(form) = forms.first() else { return };
        let new = |name: &str| {
            let text = format!("(ns {name})");
            Draft::new(&format!("{}.abel", name.replace('.', "/")), &text)
        };
        match namespace(form) {
            Some(name) => {
                let draft = self.0.entry(name.to_owned()).or_insert_with(|| new(name));
                draft.add_requires(form, origin);
            }
            None => {
                let draft = self.0.entry(within.to_owned()).or_insert_with(|| new(within));
                draft.put(key(form), text, origin);
            }
        }
    }

    /// Whether the first place of a problem is in a form that was typed. Places in such forms become
    /// those where they were typed.
    pub fn locate(
        &self,
        sources: &Sources,
        spans: &[abel_syntax::Span],
        all: &mut Located,
    ) -> bool {
        let mut is_typed = false;
        for (rank, (span, place)) in spans.iter().zip(&mut all.places).enumerate() {
            let draft = self.0.values().find(|draft| draft.file == sources.name(span.file));
            let found = draft.and_then(|draft| draft.typed_at(span.start as usize));
            let Some((index, start, origin)) = found else { continue };
            is_typed |= rank == 0;
            let (first, indent) = sources.position(span.file, start as u32);
            let column = origin.before.chars().count() + 1;
            if place.line == first {
                let shown = place.excerpt.chars().skip(indent - 1);
                place.excerpt = origin.before.chars().chain(shown).collect();
            }
            let Place { line, column: at, end_line, end_column, .. } = place;
            for (line, at) in [(line, at), (end_line, end_column)] {
                if *line == first {
                    *at = *at + column - indent;
                }
                *line = *line + origin.line - first;
            }
            place.file = origin.file.clone();
            // Each form is shown by itself, like one that was just typed.
            place.source = u32::MAX - index as u32;
        }
        is_typed
    }

    /// Compares those that `is_own` accepts with files, which are there by namespace.
    pub fn compare(
        &self,
        files: &BTreeMap<String, String>,
        is_own: impl Fn(&String) -> bool,
    ) -> Differences {
        let mut all = Differences::default();
        let show = |name: &str, key: &str| match key.starts_with('(') {
            true => format!("{key} in {name}"),
            false => format!("{name}/{key}"),
        };
        let nothing = Draft::new("", "");
        for name in self
            .0
            .keys()
            .filter(|name| is_own(name))
            .chain(files.keys().filter(|name| !self.0.contains_key(*name)))
        {
            let here = self.0.get(name).unwrap_or(&nothing);
            let file = Draft::new("", files.get(name).map_or("", |text| text));
            let by_key = |draft: &Draft| -> BTreeMap<String, String> {
                let named = draft
                    .pieces
                    .iter()
                    .filter_map(|piece| Some((piece.key.clone()?, piece.text.clone())));
                named.filter(|(key, _)| key != "ns").collect()
            };
            let (here, file) = (by_key(here), by_key(&file));
            for (key, text) in &here {
                match file.get(key) {
                    None => all.only_here.push(show(name, key)),
                    Some(other) if other != text => all.changed.push(show(name, key)),
                    Some(_) => {}
                }
            }
            let missing = file.keys().filter(|key| !here.contains_key(*key));
            all.only_in_files.extend(missing.map(|key| show(name, key)));
        }
        all
    }
}

#[cfg(test)]
mod tests {
    use super::{Drafts, Origin};
    use std::collections::BTreeMap;

    const SHOP: &str = "(ns shop\n  (:require [abel.time :as t]))\n\n; Twice.\n(defn double [n] (* 2 n))\n\n(defrecord P [^s64 a])\n; end\n";

    fn typed() -> Origin {
        Origin { file: "repl".into(), line: 1, before: String::new() }
    }

    #[test]
    fn forms_take_their_place() {
        let mut drafts = Drafts::default();
        drafts.load("src/shop.abel", SHOP);
        assert_eq!(drafts.0["shop"].text(), SHOP);
        drafts.add("user", "(ns shop)", typed());
        drafts.add("shop", "(defn double [n] (* 2 n))", typed());
        assert_eq!(drafts.0["shop"].text(), SHOP);

        drafts.add("shop", "(defn double [n] (+ n n))", typed());
        drafts.add("shop", "(extend Show P (show [p] \"p\"))", typed());
        drafts.add("shop", "(extend Show P (show [p] \"q\"))", typed());
        drafts.add("shop", "(ns shop (:require [abel.time :as t] [abel.json :as j]))", typed());
        let expected = SHOP
            .replace("(* 2 n)", "(+ n n)")
            .replace("t]))", "t])\n  (:require [abel.json :as j]))")
            .replace("\n; end", "\n\n(extend Show P (show [p] \"q\"))\n; end");
        assert_eq!(drafts.0["shop"].text(), expected);
        let files = BTreeMap::from([
            ("shop".into(), format!("{SHOP}(def x 1)")),
            ("other".into(), "(ns other)\n(def y 1)".into()),
        ]);
        let all = drafts.compare(&files, |_| true);
        assert_eq!(all.only_here, ["(extend Show P) in shop"]);
        assert_eq!(all.changed, ["shop/double"]);
        assert_eq!(all.only_in_files, ["shop/x", "other/y"]);

        // A file that is loaded again wins, except over what it doesn't have.
        drafts.load("src/shop.abel", SHOP);
        let text = drafts.0["shop"].text();
        assert!(text.contains("(* 2 n)") && text.contains("\"q\""), "{text}");

        drafts.add("user", "(def x 1)", typed());
        assert_eq!(drafts.0["user"].text(), "(ns user)\n\n(def x 1)");
    }
}
