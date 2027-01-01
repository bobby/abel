//! Functions that a world exports with resources of the program itself.
//!
//! To other components such a resource is a number. In between, it is a `Shared`, because that is
//! always one pointer, which the canonical ABI can keep for us. Programs only see the value in
//! it. For each function that has such a type, [`wrapper`] makes the one that is exported.

use crate::wit::{WitSignature, WitType};
use abel_syntax::{Form, Kind, Span, Symbol};

/// The start of the names of these functions. No name in source can have a parenthesis.
const PREFIX: &str = "(export ";

/// Whether a definition is one of these functions.
pub(crate) fn is_wrapper(name: &str) -> bool {
    name.starts_with(PREFIX)
}

impl WitType {
    /// Whether the program's own resources are in a type.
    fn has_exported(&self) -> bool {
        match self {
            WitType::Exported(..) => true,
            // Maps can't have resources.
            WitType::Prim(_) | WitType::String | WitType::Named(..) | WitType::Map(..) => false,
            WitType::List(ty)
            | WitType::Option(ty)
            | WitType::Stream(ty)
            | WitType::Future(ty)
            | WitType::Shared(ty) => ty.has_exported(),
            WitType::Result(ok, err) => ok.has_exported() || err.has_exported(),
            WitType::Tuple(parts) => parts.iter().any(WitType::has_exported),
        }
    }

    /// The type of the wrapper, in which those are shared.
    fn shared(&self) -> WitType {
        let shared = |ty: &WitType| Box::new(ty.shared());
        match self {
            WitType::Exported(..) => WitType::Shared(Box::new(self.clone())),
            WitType::List(ty) => WitType::List(shared(ty)),
            WitType::Option(ty) => WitType::Option(shared(ty)),
            WitType::Result(ok, err) => WitType::Result(shared(ok), shared(err)),
            WitType::Tuple(parts) => WitType::Tuple(parts.iter().map(WitType::shared).collect()),
            // Streams of these aren't supported yet, and maps can't have them.
            _ => self.clone(),
        }
    }
}

impl WitSignature {
    /// Whether the function needs a wrapper.
    pub(crate) fn has_exported(&self) -> bool {
        self.params.iter().chain([&self.ret]).any(WitType::has_exported)
    }

    pub(crate) fn shared(&self) -> Self {
        Self {
            params: self.params.iter().map(WitType::shared).collect(),
            ret: self.ret.shared(),
            ..self.clone()
        }
    }
}

struct Maker {
    span: Span,
    /// How many names there are.
    count: usize,
}

impl Maker {
    fn form(&self, kind: Kind) -> Form {
        Form::new(kind, self.span)
    }

    fn symbol(&self, name: &str) -> Form {
        self.form(Kind::Symbol(Symbol::plain(name)))
    }

    fn core(&self, name: &str) -> Form {
        let symbol = Symbol { namespace: Some(crate::library::CORE.into()), name: name.into() };
        self.form(Kind::Symbol(symbol))
    }

    fn list(&self, items: Vec<Form>) -> Form {
        self.form(Kind::List(items))
    }

    fn name(&mut self) -> Form {
        self.count += 1;
        self.symbol(&format!("(v{})", self.count))
    }

    /// Applies `function`, which `share`s or borrows, to each resource in a value.
    fn convert(&mut self, ty: &WitType, value: Form, function: &str) -> Form {
        if !ty.has_exported() {
            return value;
        }
        match ty {
            WitType::Exported(..) => self.list(vec![self.core(function), value]),
            WitType::List(item) => {
                let name = self.name();
                let body = self.convert(item, name.clone(), function);
                let params = self.form(Kind::Vector(vec![name]));
                let each = self.list(vec![self.symbol("fn"), params, body]);
                let all = self.list(vec![self.core("map"), each, value]);
                self.list(vec![self.core("into-array"), all])
            }
            WitType::Option(some) => {
                let none = self.list(vec![self.symbol("none")]);
                let mut all = vec![self.symbol("match"), value, none.clone(), none];
                all.extend(self.case("some", std::slice::from_ref(&**some), function));
                self.list(all)
            }
            WitType::Result(ok, err) => {
                let mut all = vec![self.symbol("match"), value];
                all.extend(self.case("ok", std::slice::from_ref(&**ok), function));
                all.extend(self.case("err", std::slice::from_ref(&**err), function));
                self.list(all)
            }
            WitType::Tuple(parts) => {
                let mut all = vec![self.symbol("match"), value];
                all.extend(self.case("tuple", parts, function));
                self.list(all)
            }
            _ => value,
        }
    }

    /// A pattern and what it becomes.
    fn case(&mut self, name: &str, parts: &[WitType], function: &str) -> [Form; 2] {
        let (mut from, mut to) = (vec![self.symbol(name)], vec![self.symbol(name)]);
        for ty in parts {
            let name = self.name();
            from.push(name.clone());
            to.push(self.convert(ty, name, function));
        }
        [self.list(from), self.list(to)]
    }
}

/// Makes the function that is exported in place of one of the program's. `path` is what it is
/// exported as.
pub(crate) fn wrapper(name: &str, path: &str, signature: &WitSignature, span: Span) -> Form {
    let mut maker = Maker { span, count: 0 };
    let params: Vec<_> = signature.params.iter().map(|_| maker.name()).collect();
    let mut call = vec![maker.symbol(name)];
    for (ty, param) in signature.params.iter().zip(&params) {
        call.push(maker.convert(ty, param.clone(), "deref"));
    }
    let call = maker.list(call);
    let body = maker.convert(&signature.ret, call, "share");
    let mut own = maker.symbol(&format!("{PREFIX}{name})"));
    let key = maker.form(Kind::Keyword(Symbol::plain("export")));
    own.meta.push(maker.form(Kind::Map(vec![key, maker.form(Kind::String(path.into()))])));
    maker.list(vec![maker.symbol("defn"), own, maker.form(Kind::Vector(params)), body])
}
