//! Functions that work on several types of collections.
//!
//! An operation such as `conj` needs any collection, and its other operands and its result
//! depend on that one's parts. Inference therefore knows a type that is only used as a
//! collection by the set of those it can be, with the types of its keys, values and items.
//! It becomes a type variable like any other. When all types are known, the operation is
//! replaced by one on arrays or by a call of the library.

use super::{Engine, Node, Parts, Reason, Shape, Ty};
use crate::ir::{self, Place};
use crate::op::Op;
use crate::resolve::Expr;
use crate::types::{Collection, Collections, Con, Generic, Items, Mask, Named, Prim, Type};
use abel_syntax::Span;

/// Types that must be the same.
type Pairs = Vec<(Ty, Ty)>;

impl<'a> Engine<'a> {
    /// The type of a certain collection with the given parts, and what follows for those.
    fn collection(&mut self, kind: Collection, [key, value, item]: Parts) -> (Shape, Pairs) {
        let con = self.state.collection_con(kind);
        match kind {
            Collection::Vec | Collection::Array => (
                Shape::Con(con, vec![value]),
                self.links(Collections::of(kind), [key, value, item]),
            ),
            Collection::Map => {
                let entry = self.new_type(Shape::Con(Con::Tuple, vec![key, value]), None);
                (Shape::Con(con, vec![key, value]), vec![(item, entry)])
            }
            Collection::Set => (Shape::Con(con, vec![item]), vec![(key, item), (value, item)]),
        }
    }

    /// What follows for a collection's parts from the types it can have.
    fn links(&mut self, kinds: Collections, parts: Parts) -> Pairs {
        match kinds.meet(Collections::ORDERED) == Some(kinds) {
            true => {
                let [key, value, item] = parts;
                let index = self.new_type(Shape::Scalar(Mask::of(Prim::S64)), None);
                vec![(key, index), (item, value)]
            }
            false => Vec::new(),
        }
    }

    /// A type that is only known to be a collection.
    pub(super) fn any_collection(
        &mut self,
        kinds: Collections,
        parts: Parts,
        reason: Reason,
    ) -> Shape {
        for (a, b) in self.links(kinds, parts) {
            self.unify(a, b, reason.span);
        }
        Shape::Items(kinds, parts)
    }

    /// What two types are together, if one is a collection that isn't decided.
    pub(super) fn merge_items(&mut self, a: &Shape, b: &Shape) -> Option<(Shape, Pairs)> {
        match (a, b) {
            (Shape::Items(a, a_parts), Shape::Items(b, b_parts)) => {
                let kinds = a.meet(*b)?;
                let mut pairs: Pairs = a_parts.iter().copied().zip(*b_parts).collect();
                Some(match kinds.single() {
                    Some(kind) => {
                        let (shape, more) = self.collection(kind, *b_parts);
                        pairs.extend(more);
                        (shape, pairs)
                    }
                    None => {
                        pairs.extend(self.links(kinds, *b_parts));
                        (Shape::Items(kinds, *b_parts), pairs)
                    }
                })
            }
            (Shape::Items(kinds, parts), Shape::Con(con, own))
            | (Shape::Con(con, own), Shape::Items(kinds, parts)) => {
                let kind = self.state.collection(con).filter(|kind| kinds.contains(*kind))?;
                let (shape, mut pairs) = self.collection(kind, *parts);
                let Shape::Con(_, found) = shape else { unreachable!() };
                pairs.extend(found.into_iter().zip(own.iter().copied()));
                Some((Shape::Con(con.clone(), own.clone()), pairs))
            }
            _ => None,
        }
    }

    /// Decides on the type of a collection that nothing else decides.
    pub(super) fn choose_collection(&mut self, ty: Ty) {
        let (root, shape, reason) = self.root(ty);
        let (&Shape::Items(kinds, parts), reason) = (shape, reason.clone()) else { return };
        let (shape, pairs) = self.collection(kinds.first(), parts);
        self.nodes[root.0] = Node::Root(shape, reason.clone());
        for (a, b) in pairs {
            let span = reason
                .as_ref()
                .map_or(self.inputs[self.current].body.functions[0].span, |r| r.span);
            self.unify(a, b, span);
        }
    }

    /// What limits a variable of a generic function to collections.
    pub(super) fn general_items(&self, ty: Ty, vars: &[Ty]) -> Option<Items> {
        let &Shape::Items(kinds, parts) = self.shape(ty) else { return None };
        let [key, value, item] = parts.map(|part| self.general(part, vars));
        Some(Items { kinds, key, value, item })
    }

    /// Applies such limits to the variables of a use of the function.
    pub(super) fn instantiate_items(
        &mut self,
        generic: &Generic,
        vars: &[Ty],
        span: Span,
        name: &str,
    ) {
        for (var, limits) in vars.iter().zip(&generic.vars) {
            let Some(Items { kinds, key, value, item }) = &limits.items else { continue };
            let text = format!("`{name}` needs {kinds}");
            let parts = [key, value, item].map(|ty| self.applied(ty, vars, span, &*text));
            let reason = Reason { span, text };
            let shape = self.any_collection(*kinds, parts, reason.clone());
            self.nodes[var.0] = Node::Root(shape, Some(reason));
        }
    }

    pub(super) fn is_map(&self, ty: &Type) -> bool {
        matches!(ty, Type::Con(con, _) if self.state.collection(con) == Some(Collection::Map))
    }

    /// Whether only the library can see what a type consists of.
    pub(super) fn is_hidden(&self, named: &Named) -> bool {
        let is_own = |id| self.state.is_library(id);
        !self.inputs[self.current].id.is_some_and(is_own) && self.state.is_opaque(named)
    }

    /// Lowers an operation on a collection, whose type is known by now.
    pub(super) fn lower_collection(
        &mut self,
        op: Op,
        args: &'a [Expr],
        ty: Type,
        span: Span,
    ) -> ir::Expr {
        let mut args = self.lower_all(args);
        let Type::Con(con, _) = &args[0].ty else { unreachable!("it is a collection") };
        let kind = self.state.collection(con).expect("it is a collection");
        let (name, on_arrays) = op.collection().unwrap();
        if let (Collection::Array, Some(op)) = (kind, on_arrays) {
            return ir::Expr::new(ty, span, ir::ExprKind::Op(op, args));
        }
        let name = format!("{}-{name}", kind.name().to_lowercase());
        let check = match op {
            Op::Nth | Op::Assoc => Op::CheckIndex,
            Op::Slice => Op::CheckRange,
            Op::Pop => Op::CheckItems,
            _ => return self.library_call(&name, args, ty, span),
        };
        if kind != Collection::Vec {
            return self.library_call(&name, args, ty, span);
        }
        // Check positions here, so that a mistake is reported where it was made.
        let index = Type::from(Prim::S64);
        let mut bindings = Vec::new();
        for arg in &mut args {
            let local = self.new_local(&arg.ty);
            let read = self.read(local, arg.span);
            bindings.push((local, std::mem::replace(arg, read)));
        }
        // The size is a vector's first field.
        let place =
            Place { local: bindings[0].0, path: vec![(0, 0)], last: false, borrowed: false };
        let size = ir::Expr::new(Prim::U32.into(), span, ir::ExprKind::Project(place));
        let count = ir::ExprKind::Op(Op::Convert(Prim::S64), vec![size]);
        let count = ir::Expr::new(index.clone(), span, count);
        let checked = match op {
            Op::Slice => vec![args[1].clone(), args[2].clone(), count],
            Op::Pop => vec![count],
            _ => vec![args[1].clone(), count],
        };
        let checked = ir::Expr::new(index, span, ir::ExprKind::Op(check, checked));
        match args.get_mut(1) {
            Some(index) => *index = checked,
            None => {
                let local = self.new_local(&checked.ty);
                bindings.push((local, checked));
            }
        }
        let call = self.library_call(&name, args, ty, span);
        super::lower::let_all(bindings, call)
    }

    /// Calls a function of the library, whose types follow from those of its arguments and
    /// its result.
    pub(super) fn library_call(
        &mut self,
        name: &str,
        args: Vec<ir::Expr>,
        ty: Type,
        span: Span,
    ) -> ir::Expr {
        let id = self.state.core_def(name).unwrap_or_else(|| panic!("the library has `{name}`"));
        let callee = match self.state.generic(id) {
            None => ir::Callee::Def(id),
            Some(generic) => {
                let mut found = vec![None; generic.vars.len()];
                let signature = &generic.signature;
                for (param, arg) in signature.params.iter().zip(&args) {
                    find_vars(param, &arg.ty, &mut found);
                }
                find_vars(&signature.ret, &ty, &mut found);
                let found = found.into_iter().map(|ty| ty.expect("its type mentions all"));
                self.instance(id, found.collect())
            }
        };
        ir::Expr::new(ty, span, ir::ExprKind::Call(callee, args))
    }
}

/// Finds the types that variables stand for.
fn find_vars(general: &Type, ty: &Type, found: &mut [Option<Type>]) {
    match (general, ty) {
        (Type::Var(index), _) => found[*index as usize] = Some(ty.clone()),
        (Type::Con(_, general), Type::Con(_, parts)) => {
            general.iter().zip(&**parts).for_each(|(general, ty)| find_vars(general, ty, found));
        }
        _ => {}
    }
}
