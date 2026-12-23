//! The lowered program that static passes read: names resolved, clauses
//! separated from the body, every node positioned. The interpreter still
//! evaluates the `Sexp` bodies kept beside each declaration.

use crate::builtin::Builtin;
use crate::diag::{Diag, ErrorKind};
use crate::sexp::{flat, Pos, Sexp, SpanTree};
use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;

pub type EffectSet = BTreeSet<String>;
pub type ExprId = usize;
pub type FnIdx = usize;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Type {
    I64,
    Bool,
    Str,
    Vec(Box<Type>),
    /// Parameter types, return type, and the effects a call performs.
    Fn(Vec<Type>, Box<Type>, EffectSet),
    Record(Arc<Record>),
}

/// A record type (D53). A type holds the declaration itself, so a pass can
/// read the fields without the module. A record never contains itself, so
/// this ends. Names are unique in a module, and so is the `Arc` of each.
#[derive(Debug, PartialEq, Eq)]
pub struct Record {
    pub name: String,
    /// In the order of the declaration. Never empty, and never functions.
    pub fields: Vec<(String, Type)>,
}

impl Record {
    fn field(&self, name: &str) -> Option<usize> {
        self.fields.iter().position(|(n, _)| n == name)
    }

    /// `Order.qty`, the name of the function that reads a field.
    pub fn getter(&self, field: usize) -> String {
        format!("{}.{}", self.name, self.fields[field].0)
    }
}

impl Type {
    pub fn to_sexp(&self) -> String {
        match self {
            Type::I64 => "i64".into(),
            Type::Bool => "Bool".into(),
            Type::Str => "Str".into(),
            Type::Vec(t) => format!("(Vec {})", t.to_sexp()),
            Type::Fn(ps, r, effs) => {
                let ps: Vec<String> = ps.iter().map(Type::to_sexp).collect();
                let effs = if effs.is_empty() { String::new() } else { format!(" :effects {}", effects_sexp(effs)) };
                format!("(Fn [{}] {}{})", ps.join(" "), r.to_sexp(), effs)
            }
            Type::Record(r) => r.name.clone(),
        }
    }

    /// Whether a value of this type holds functions.
    pub fn has_fn(&self) -> bool {
        match self {
            Type::Fn(..) => true,
            Type::Vec(t) => t.has_fn(),
            Type::I64 | Type::Bool | Type::Str | Type::Record(_) => false,
        }
    }
}

pub fn effects_sexp(effs: &EffectSet) -> String {
    format!("[{}]", effs.iter().cloned().collect::<Vec<_>>().join(" "))
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub id: ExprId,
    pub at: Pos,
    pub kind: ExprKind,
}

impl Expr {
    pub fn children(&self) -> Vec<&Expr> {
        match &self.kind {
            ExprKind::VecLit(v) | ExprKind::Do(v) | ExprKind::And(v) | ExprKind::Or(v) | ExprKind::Make(_, v) => v.iter().collect(),
            ExprKind::If(c, t, f) => vec![c, t, f],
            ExprKind::Let(bs, body) => bs.iter().map(|(_, e)| e).chain(body).collect(),
            ExprKind::Lambda(_, body) => body.iter().collect(),
            ExprKind::Call(f, args) => std::iter::once(&**f).chain(args).collect(),
            ExprKind::With(_, base, new) => std::iter::once(&**base).chain(new.iter().map(|(_, e)| e)).collect(),
            ExprKind::Int(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::Local(_)
            | ExprKind::Global(_)
            | ExprKind::Builtin(_)
            | ExprKind::Getter(..) => Vec::new(),
        }
    }

    /// Calls `f` on each function this expression names.
    pub fn for_each_global(&mut self, f: &mut impl FnMut(&mut FnIdx)) {
        match &mut self.kind {
            ExprKind::Global(g) => f(g),
            ExprKind::VecLit(v) | ExprKind::Do(v) | ExprKind::And(v) | ExprKind::Or(v) | ExprKind::Lambda(_, v) | ExprKind::Make(_, v) => {
                v.iter_mut().for_each(|e| e.for_each_global(f));
            }
            ExprKind::If(c, t, e) => [c, t, e].into_iter().for_each(|e| e.for_each_global(f)),
            ExprKind::Let(bs, body) => bs.iter_mut().map(|(_, e)| e).chain(body).for_each(|e| e.for_each_global(f)),
            ExprKind::Call(g, args) => std::iter::once(&mut **g).chain(args).for_each(|e| e.for_each_global(f)),
            ExprKind::With(_, base, new) => {
                std::iter::once(&mut **base).chain(new.iter_mut().map(|(_, e)| e)).for_each(|e| e.for_each_global(f));
            }
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Str(_) | ExprKind::Local(_) | ExprKind::Builtin(_) | ExprKind::Getter(..) => {}
        }
    }
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Int(i64),
    Bool(bool),
    Str(String),
    Local(String),
    Global(FnIdx),
    Builtin(Builtin),
    VecLit(Vec<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Let(Vec<(String, Expr)>, Vec<Expr>),
    Lambda(Vec<LambdaParam>, Vec<Expr>),
    Do(Vec<Expr>),
    And(Vec<Expr>),
    Or(Vec<Expr>),
    Call(Box<Expr>, Vec<Expr>),
    /// `(Order :id E :qty E)`: a value for every field, in order (D54).
    Make(Arc<Record>, Vec<Expr>),
    /// `(Order.with E :qty E)`: a copy with some fields replaced, each once
    /// and in order.
    With(Arc<Record>, Box<Expr>, Vec<(usize, Expr)>),
    /// `Order.qty`, the function that reads a field.
    Getter(Arc<Record>, usize),
}

#[derive(Clone, Debug)]
pub struct Param {
    pub name: String,
    pub ty: Type,
    pub at: Pos,
}

#[derive(Clone, Debug)]
pub struct LambdaParam {
    pub name: String,
    pub ty: Option<Type>,
    pub at: Pos,
}

#[derive(Clone, Debug)]
pub struct Budget {
    pub wall_ms: Option<f64>,
}

#[derive(Clone, Debug)]
pub struct Clause {
    pub expr: Expr,
    pub src: Sexp,
}

#[derive(Clone, Debug, Default)]
pub struct Spec {
    /// `None` = no clause; `Some(empty)` = declared pure.
    pub effects: Option<EffectSet>,
    pub requires: Vec<Clause>,
    pub ensures: Vec<Clause>,
    /// The measure that shows recursion ends (D36). Only the VCs read it;
    /// nothing evaluates it at run time.
    pub decreases: Option<Clause>,
    pub budget: Option<Budget>,
}

#[derive(Clone, Debug)]
pub struct FnDecl {
    pub name: String,
    pub at: Pos,
    pub params: Vec<Param>,
    pub ret: Type,
    pub spec: Spec,
    pub body: Vec<Expr>,
    pub body_src: Vec<Sexp>,
    /// The whole canonical `(defn ...)` form.
    pub source: Sexp,
}

#[derive(Clone, Debug)]
pub struct TypeDecl {
    pub record: Arc<Record>,
    pub at: Pos,
    /// The whole canonical `(record ...)` form.
    pub source: Sexp,
}

#[derive(Clone, Debug)]
pub struct Module {
    /// Source order, like `fns`.
    pub types: Vec<TypeDecl>,
    /// Source order.
    pub fns: Vec<FnDecl>,
    pub index: HashMap<String, FnIdx>,
    /// Every `ExprId` is below this.
    pub n_exprs: usize,
}

impl FnDecl {
    /// A `defn` without a body: in a spec file, a function the implementation
    /// must define (D33). `lower` never makes one.
    pub fn is_obligation(&self) -> bool {
        self.body.is_empty()
    }

    /// Body and contract clauses: what can run, so not the measure.
    pub fn exprs(&self) -> impl Iterator<Item = &Expr> {
        self.spec.requires.iter().chain(&self.spec.ensures).map(|c| &c.expr).chain(&self.body)
    }

    /// Top-level functions this one refers to, called or passed as values.
    pub fn callees(&self) -> Vec<FnIdx> {
        let mut out = Vec::new();
        let mut stack: Vec<&Expr> = self.exprs().collect();
        while let Some(e) = stack.pop() {
            if let ExprKind::Global(i) = e.kind {
                out.push(i);
            }
            stack.extend(e.children());
        }
        out.sort_unstable();
        out.dedup();
        out
    }
}

impl Module {
    pub fn get(&self, name: &str) -> Option<&FnDecl> {
        self.index.get(name).map(|&i| &self.fns[i])
    }

    pub fn call_graph(&self) -> CallGraph {
        CallGraph::new(self.fns.iter().map(FnDecl::callees).collect())
    }
}

/// Which functions refer to which, in bodies and contracts, by a call or as
/// a value, and the strongly connected components of that graph.
pub struct CallGraph {
    edges: Vec<Vec<FnIdx>>,
    component: Vec<usize>,
    /// Members of each component. Every component comes after the others it
    /// reaches.
    components: Vec<Vec<FnIdx>>,
}

impl CallGraph {
    /// Tarjan's algorithm, with its own stack: a chain of calls can be as
    /// long as the program.
    fn new(edges: Vec<Vec<FnIdx>>) -> CallGraph {
        const NONE: usize = usize::MAX;
        let n = edges.len();
        let (mut order, mut low, mut component) = (vec![NONE; n], vec![0; n], vec![NONE; n]);
        let (mut components, mut open, mut visited) = (Vec::new(), Vec::new(), 0);
        for root in 0..n {
            if order[root] != NONE {
                continue;
            }
            // Functions being visited, each with its next edge to follow.
            let mut path = vec![(root, 0)];
            while let Some((f, next)) = path.last_mut() {
                let f = *f;
                if *next == 0 {
                    (order[f], low[f]) = (visited, visited);
                    visited += 1;
                    open.push(f);
                }
                if let Some(&g) = edges[f].get(*next) {
                    *next += 1;
                    if order[g] == NONE {
                        path.push((g, 0));
                    } else if component[g] == NONE {
                        low[f] = low[f].min(order[g]);
                    }
                    continue;
                }
                path.pop();
                if let Some(&(caller, _)) = path.last() {
                    low[caller] = low[caller].min(low[f]);
                }
                if low[f] == order[f] {
                    let start = open.iter().rposition(|&g| g == f).expect("f stays open until its component closes");
                    let members = open.split_off(start);
                    for &g in &members {
                        component[g] = components.len();
                    }
                    components.push(members);
                }
            }
        }
        CallGraph { edges, component, components }
    }

    /// Whether `f` and `g` are in one component: each reaches the other, or
    /// they are the same function.
    pub fn same_component(&self, f: FnIdx, g: FnIdx) -> bool {
        self.component[f] == self.component[g]
    }

    /// Whether `f` can reach itself.
    pub fn recursive(&self, f: FnIdx) -> bool {
        self.components[self.component[f]].len() > 1 || self.edges[f].contains(&f)
    }

    /// For each function, whether `ok` holds for it and all it reaches.
    pub fn all_reached(&self, ok: impl Fn(FnIdx) -> bool) -> Vec<bool> {
        let mut fine: Vec<bool> = Vec::with_capacity(self.components.len());
        for (c, members) in self.components.iter().enumerate() {
            let reached = |f: &FnIdx| self.edges[*f].iter().all(|g| self.component[*g] == c || fine[self.component[*g]]);
            fine.push(members.iter().all(|f| ok(*f) && reached(f)));
        }
        self.component.iter().map(|c| fine[*c]).collect()
    }
}

type R<T> = Result<T, Diag>;

fn syntax(at: Pos, msg: impl Into<String>) -> Diag {
    Diag::new(ErrorKind::Syntax, at, msg)
}

fn sym(e: &Sexp) -> Option<&str> {
    match e {
        Sexp::Sym(s) => Some(s),
        _ => None,
    }
}

/// Special forms. Like builtins, a `defn` may not take their names (D41).
pub const SPECIAL_FORMS: &[&str] = &["if", "let", "fn", "do", "and", "or"];

/// Lowers a program. Every `defn` needs a body.
pub fn lower(forms: &[Sexp], spans: &[SpanTree]) -> R<Module> {
    lower_with(forms, spans, false)
}

/// Lowers a spec file (D33): a `defn` without a body is an obligation the
/// implementation must meet.
pub fn lower_spec(forms: &[Sexp], spans: &[SpanTree]) -> R<Module> {
    lower_with(forms, spans, true)
}

/// Whether a top-level form declares a type rather than a function.
pub fn is_type_form(form: &Sexp) -> bool {
    matches!(form, Sexp::List(items) if items.first().and_then(sym) == Some("record"))
}

fn lower_with(forms: &[Sexp], spans: &[SpanTree], obligations: bool) -> R<Module> {
    let types = type_decls(forms, spans)?;
    let records: Records = types.iter().map(|t| (t.record.name.clone(), t.record.clone())).collect();
    let defns = || forms.iter().zip(spans).filter(|(f, _)| !is_type_form(f));
    let mut index = HashMap::new();
    for (f, sp) in defns() {
        let bad = || syntax(sp.at, format!("top-level form must be (defn ...) or (record ...), got `{}`", flat(f)));
        let Sexp::List(items) = f else { return Err(bad()) };
        if items.first().and_then(sym) != Some("defn") {
            return Err(bad());
        }
        let Some(Sexp::Sym(name)) = items.get(1) else { return Err(syntax(sp.at, "defn needs a name")) };
        if Builtin::from_name(name).is_some() || SPECIAL_FORMS.contains(&name.as_str()) {
            return Err(Diag::new(ErrorKind::Load, sp.kids[1].at, format!("{} is a builtin name; give the function another name", name)));
        }
        if !matches!(resolve_type_name(&records, name), TypeName::None) {
            return Err(Diag::new(ErrorKind::Load, sp.kids[1].at, format!("duplicate definition of {}, which a record defines", name)));
        }
        if index.insert(name.clone(), index.len()).is_some() {
            return Err(Diag::new(ErrorKind::Load, sp.kids[1].at, format!("duplicate definition of {}", name)));
        }
    }
    let mut lw = Lowerer { records: &records, globals: &index, next_id: 0, scope: Vec::new(), obligations };
    let mut fns = Vec::with_capacity(index.len());
    for (f, sp) in defns() {
        fns.push(lw.defn(f, sp)?);
    }
    let n_exprs = lw.next_id;
    Ok(Module { types, fns, index, n_exprs })
}

type Records = HashMap<String, Arc<Record>>;

/// What a name that a type declaration introduces stands for.
enum TypeName<'r> {
    None,
    /// `Order`
    Make(&'r Arc<Record>),
    /// `Order.with`
    With(&'r Arc<Record>),
    /// `Order.qty`
    Getter(&'r Arc<Record>, usize),
}

fn resolve_type_name<'r>(records: &'r Records, name: &str) -> TypeName<'r> {
    // Neither a type nor a field has a `.` in its name.
    let Some((ty, member)) = name.split_once('.') else { return records.get(name).map_or(TypeName::None, TypeName::Make) };
    match records.get(ty) {
        Some(r) if member == "with" => TypeName::With(r),
        Some(r) => r.field(member).map_or(TypeName::None, |i| TypeName::Getter(r, i)),
        None => TypeName::None,
    }
}

/// The type declarations among `forms`, in source order. They may refer to
/// one another in any order, but not in a cycle (D53).
fn type_decls(forms: &[Sexp], spans: &[SpanTree]) -> R<Vec<TypeDecl>> {
    let mut decls = Declarations { forms: HashMap::new(), done: HashMap::new(), open: Vec::new() };
    let mut names = Vec::new();
    for (f, sp) in forms.iter().zip(spans).filter(|(f, _)| is_type_form(f)) {
        let Sexp::List(items) = f else { unreachable!("is_type_form accepts only lists") };
        let (Some(Sexp::Sym(name)), Some(Sexp::Vector(fields)), 3) = (items.get(1), items.get(2), items.len()) else {
            return Err(syntax(sp.at, "write a record as (record Name [field : T ...])"));
        };
        let at = sp.kids[1].at;
        if !name.starts_with(char::is_uppercase) || name.contains('.') || ["Bool", "Str", "Vec", "Fn"].contains(&name.as_str()) {
            return Err(Diag::new(
                ErrorKind::Load,
                at,
                format!("{} cannot name a type; use a new name that starts with a capital letter and has no `.`", name),
            ));
        }
        if decls.forms.insert(name, (fields, &sp.kids[2])).is_some() {
            return Err(Diag::new(ErrorKind::Load, at, format!("duplicate definition of {}", name)));
        }
        names.push((name, sp.at, f));
    }
    for (name, at, _) in &names {
        decls.declare(name, *at)?;
    }
    Ok(names.into_iter().map(|(name, at, f)| TypeDecl { record: decls.done[name].clone(), at, source: f.clone() }).collect())
}

struct Declarations<'f> {
    forms: HashMap<&'f str, (&'f [Sexp], &'f SpanTree)>,
    done: Records,
    /// The declarations being read, outermost first.
    open: Vec<&'f str>,
}

impl<'f> Declarations<'f> {
    fn declare(&mut self, name: &'f str, at: Pos) -> R<()> {
        if self.done.contains_key(name) {
            return Ok(());
        }
        if let Some(start) = self.open.iter().position(|n| *n == name) {
            let path = [&self.open[start..], &[name]].concat().join(" ");
            return Err(Diag::new(ErrorKind::Load, at, format!("the type {} contains itself via ({})", name, path)));
        }
        let (items, sp) = self.forms[name];
        self.open.push(name);
        self.declare_named(items, &sp.kids)?;
        let mut fields: Vec<(String, Type)> = Vec::new();
        for p in params(items, sp, &self.done)? {
            let Some(ty) = p.ty else {
                return Err(Diag::new(ErrorKind::Type, p.at, format!("field `{}` of {} needs a type: `{} : T`", p.name, name, p.name)));
            };
            if ty.has_fn() {
                return Err(Diag::new(ErrorKind::Type, p.at, format!("field `{}` of {} cannot hold a function", p.name, name)));
            }
            if p.name.contains('.') || p.name == "with" {
                return Err(Diag::new(ErrorKind::Load, p.at, format!("`{}` cannot name a field: {}.{} is taken", p.name, name, p.name)));
            }
            if fields.iter().any(|(n, _)| *n == p.name) {
                return Err(Diag::new(ErrorKind::Load, p.at, format!("{} has two fields named `{}`", name, p.name)));
            }
            fields.push((p.name, ty));
        }
        if fields.is_empty() {
            return Err(syntax(sp.at, format!("the record {} needs a field", name)));
        }
        self.open.pop();
        self.done.insert(name.to_string(), Arc::new(Record { name: name.to_string(), fields }));
        Ok(())
    }

    /// Declares the types that the types of some fields name. A field may
    /// have the name of a type too, so only what follows a `:` counts.
    fn declare_named(&mut self, items: &'f [Sexp], sps: &'f [SpanTree]) -> R<()> {
        for (i, (e, sp)) in items.iter().zip(sps).enumerate() {
            if i > 0 && sym(&items[i - 1]) == Some(":") {
                self.declare_in(e, sp)?;
            }
        }
        Ok(())
    }

    fn declare_in(&mut self, e: &'f Sexp, sp: &'f SpanTree) -> R<()> {
        match e {
            Sexp::Sym(s) if self.forms.contains_key(s.as_str()) => self.declare(s, sp.at),
            Sexp::List(v) | Sexp::Vector(v) => v.iter().zip(&sp.kids).try_for_each(|(x, xsp)| self.declare_in(x, xsp)),
            _ => Ok(()),
        }
    }
}

struct Lowerer<'m> {
    records: &'m Records,
    globals: &'m HashMap<String, FnIdx>,
    next_id: ExprId,
    scope: Vec<String>,
    /// Whether a `defn` may have no body (a spec file).
    obligations: bool,
}

impl Lowerer<'_> {
    fn defn(&mut self, form: &Sexp, sp: &SpanTree) -> R<FnDecl> {
        let Sexp::List(items) = form else { unreachable!("checked in lower") };
        let kids = &sp.kids;
        let name = sym(&items[1]).expect("checked in lower").to_string();
        let Some(Sexp::Vector(ps)) = items.get(2) else {
            return Err(syntax(sp.at, format!("defn {} needs a [params] vector", name)));
        };
        let params: Vec<Param> = params(ps, &kids[2], self.records)?
            .into_iter()
            .map(|p| match p.ty {
                Some(ty) => Ok(Param { name: p.name, ty, at: p.at }),
                None => Err(Diag::new(ErrorKind::Type, p.at, format!("parameter `{}` of {} needs a type: `{} : T`", p.name, name, p.name))),
            })
            .collect::<R<_>>()?;
        if items.get(3).and_then(sym) != Some("->") || items.get(4).is_none() {
            return Err(Diag::new(ErrorKind::Type, kids[1].at, format!("defn {} needs a return type: `[params] -> T`", name)));
        }
        let ret = parse_type(&items[4], &kids[4], self.records)?;

        self.scope = params.iter().map(|p| p.name.clone()).collect();
        let mut spec = Spec::default();
        let (mut body, mut body_src) = (Vec::new(), Vec::new());
        for (it, isp) in items[5..].iter().zip(&kids[5..]) {
            match it {
                Sexp::List(cl) if matches!(cl.first(), Some(Sexp::Kw(_))) => self.clause(&name, cl, isp, &mut spec)?,
                _ => {
                    body.push(self.expr(it, isp)?);
                    body_src.push(it.clone());
                }
            }
        }
        if body.is_empty() && !self.obligations {
            return Err(syntax(sp.at, format!("defn {} has no body", name)));
        }
        Ok(FnDecl { name, at: sp.at, params, ret, spec, body, body_src, source: form.clone() })
    }

    fn clause(&mut self, fname: &str, cl: &[Sexp], sp: &SpanTree, spec: &mut Spec) -> R<()> {
        let Sexp::Kw(k) = &cl[0] else { unreachable!("caller matched a keyword head") };
        let args = cl[1..].iter().zip(&sp.kids[1..]);
        match k.as_str() {
            "effects" => match cl.get(1) {
                Some(Sexp::Vector(es)) if cl.len() == 2 => spec.effects = Some(effect_set(es, &sp.kids[1])?),
                _ => return Err(syntax(sp.at, "write effects as (:effects [io ...])")),
            },
            "requires" => {
                for (e, esp) in args {
                    spec.requires.push(Clause { expr: self.expr(e, esp)?, src: e.clone() });
                }
            }
            "ensures" => {
                self.scope.push("result".into());
                for (e, esp) in args {
                    spec.ensures.push(Clause { expr: self.expr(e, esp)?, src: e.clone() });
                }
                self.scope.pop();
            }
            "decreases" => {
                let (Some(e), 2) = (cl.get(1), cl.len()) else {
                    return Err(syntax(sp.at, "write the measure as (:decreases E)"));
                };
                if spec.decreases.is_some() {
                    return Err(syntax(sp.at, format!("{} has more than one :decreases", fname)));
                }
                spec.decreases = Some(Clause { expr: self.expr(e, &sp.kids[1])?, src: e.clone() });
            }
            "budget" => spec.budget = Some(budget(&cl[1..], &sp.kids[1..])?),
            other => return Err(syntax(sp.at, format!("unknown clause :{} in {}", other, fname))),
        }
        Ok(())
    }

    fn node(&mut self, at: Pos, kind: ExprKind) -> Expr {
        self.next_id += 1;
        Expr { id: self.next_id - 1, at, kind }
    }

    fn resolve(&self, s: &str, at: Pos) -> R<ExprKind> {
        if self.scope.iter().any(|n| n == s) {
            return Ok(ExprKind::Local(s.to_string()));
        }
        if let Some(&i) = self.globals.get(s) {
            return Ok(ExprKind::Global(i));
        }
        match resolve_type_name(self.records, s) {
            TypeName::Getter(r, i) => return Ok(ExprKind::Getter(r.clone(), i)),
            TypeName::Make(r) => {
                return Err(Diag::new(ErrorKind::Type, at, format!("`{}` is not a value; write {}", s, make_usage(r))));
            }
            TypeName::With(r) => {
                return Err(Diag::new(ErrorKind::Type, at, format!("`{}` is not a value; write {}", s, with_usage(r))));
            }
            TypeName::None => {}
        }
        if let Some(b) = Builtin::from_name(s) {
            return Ok(ExprKind::Builtin(b));
        }
        Err(Diag::new(ErrorKind::Unbound, at, format!("unbound symbol `{}`", s)))
    }

    /// `:qty E ...`: the number of the field that each value is for. They
    /// come in the order of the declaration, so that one meaning has one
    /// text (D54).
    fn field_values(&mut self, r: &Record, items: &[Sexp], sps: &[SpanTree], at: Pos, usage: &str) -> R<Vec<(usize, Expr)>> {
        let mut out: Vec<(usize, Expr)> = Vec::new();
        for (pair, psp) in items.chunks(2).zip(sps.chunks(2)) {
            let bad = |at: Pos, msg: String| Err(Diag::new(ErrorKind::Type, at, format!("{}; write {}", msg, usage)));
            let Sexp::Kw(k) = &pair[0] else { return bad(psp[0].at, format!("expected a field of {}, got `{}`", r.name, flat(&pair[0]))) };
            let Some(i) = r.field(k) else { return bad(psp[0].at, format!("{} has no field `{}`", r.name, k)) };
            if out.last().is_some_and(|(last, _)| *last >= i) {
                return bad(psp[0].at, format!("field `{}` of {} is repeated or out of order", k, r.name));
            }
            let Some(value) = pair.get(1) else { return bad(at, format!("field `{}` has no value", k)) };
            out.push((i, self.expr(value, &psp[1])?));
        }
        Ok(out)
    }

    fn make(&mut self, r: &Arc<Record>, items: &[Sexp], sps: &[SpanTree], at: Pos) -> R<ExprKind> {
        let usage = make_usage(r);
        let values = self.field_values(r, items, sps, at, &usage)?;
        // In order and without repeats, so only a missing one is left.
        if let Some(i) = (0..r.fields.len()).find(|i| values.get(*i).is_none_or(|(got, _)| got != i)) {
            return Err(Diag::new(ErrorKind::Type, at, format!("field `{}` of {} is missing; write {}", r.fields[i].0, r.name, usage)));
        }
        Ok(ExprKind::Make(r.clone(), values.into_iter().map(|(_, e)| e).collect()))
    }

    fn with(&mut self, r: &Arc<Record>, items: &[Sexp], sps: &[SpanTree], at: Pos) -> R<ExprKind> {
        let usage = with_usage(r);
        if items.len() < 2 || matches!(items[0], Sexp::Kw(_)) {
            return Err(Diag::new(ErrorKind::Type, at, format!("{}.with needs a value and a field; write {}", r.name, usage)));
        }
        let base = self.expr(&items[0], &sps[0])?;
        let new = self.field_values(r, &items[1..], &sps[1..], at, &usage)?;
        Ok(ExprKind::With(r.clone(), Box::new(base), new))
    }

    fn exprs(&mut self, es: &[Sexp], sps: &[SpanTree]) -> R<Vec<Expr>> {
        es.iter().zip(sps).map(|(e, sp)| self.expr(e, sp)).collect()
    }

    fn body(&mut self, es: &[Sexp], sps: &[SpanTree], at: Pos, what: &str) -> R<Vec<Expr>> {
        if es.is_empty() {
            return Err(syntax(at, format!("{} has no body", what)));
        }
        self.exprs(es, sps)
    }

    fn expr(&mut self, e: &Sexp, sp: &SpanTree) -> R<Expr> {
        let at = sp.at;
        let kind = match e {
            Sexp::Int(n) => ExprKind::Int(*n),
            Sexp::Dec(_) => return Err(syntax(at, "a program has no decimals")),
            Sexp::Bool(b) => ExprKind::Bool(*b),
            Sexp::Str(s) => ExprKind::Str(s.clone()),
            Sexp::Kw(k) => return Err(syntax(at, format!(":{} is not an expression", k))),
            Sexp::Sym(s) => self.resolve(s, at)?,
            Sexp::Vector(items) => ExprKind::VecLit(self.exprs(items, &sp.kids)?),
            Sexp::List(items) => {
                let Some(head) = items.first() else { return Err(syntax(at, "() is not an expression")) };
                let kids = &sp.kids;
                // Like a `defn`, a record gives way to a local of its name.
                let local = |s: &str| self.scope.iter().any(|n| n == s);
                match sym(head).filter(|s| !local(s)).map_or(TypeName::None, |s| resolve_type_name(self.records, s)) {
                    TypeName::Make(r) => {
                        let kind = self.make(r, &items[1..], &kids[1..], at)?;
                        return Ok(self.node(at, kind));
                    }
                    TypeName::With(r) => {
                        let kind = self.with(r, &items[1..], &kids[1..], at)?;
                        return Ok(self.node(at, kind));
                    }
                    TypeName::Getter(..) | TypeName::None => {}
                }
                match sym(head) {
                    Some("if") => {
                        if items.len() != 4 {
                            return Err(syntax(at, "(if cond then else)"));
                        }
                        let Ok([c, t, f]) = <[Expr; 3]>::try_from(self.exprs(&items[1..], &kids[1..])?) else {
                            unreachable!("(if) has three operands, checked above")
                        };
                        ExprKind::If(Box::new(c), Box::new(t), Box::new(f))
                    }
                    Some("let") => {
                        let Some(Sexp::Vector(bs)) = items.get(1) else {
                            return Err(syntax(at, "(let [name expr ...] body ...)"));
                        };
                        if bs.len() % 2 != 0 {
                            return Err(syntax(kids[1].at, "let bindings must come in pairs"));
                        }
                        let depth = self.scope.len();
                        let mut binds = Vec::new();
                        for (pair, psp) in bs.chunks(2).zip(kids[1].kids.chunks(2)) {
                            let Sexp::Sym(n) = &pair[0] else {
                                return Err(syntax(psp[0].at, "let binding name must be a symbol"));
                            };
                            let v = self.expr(&pair[1], &psp[1])?;
                            self.scope.push(n.clone());
                            binds.push((n.clone(), v));
                        }
                        let body = self.body(&items[2..], &kids[2..], at, "let");
                        self.scope.truncate(depth);
                        ExprKind::Let(binds, body?)
                    }
                    Some("fn") => {
                        let Some(Sexp::Vector(ps)) = items.get(1) else {
                            return Err(syntax(at, "(fn [params] body ...)"));
                        };
                        let ps = params(ps, &kids[1], self.records)?;
                        let depth = self.scope.len();
                        self.scope.extend(ps.iter().map(|p| p.name.clone()));
                        let body = self.body(&items[2..], &kids[2..], at, "fn");
                        self.scope.truncate(depth);
                        ExprKind::Lambda(ps, body?)
                    }
                    Some("do") => ExprKind::Do(self.body(&items[1..], &kids[1..], at, "do")?),
                    Some("and") => ExprKind::And(self.exprs(&items[1..], &kids[1..])?),
                    Some("or") => ExprKind::Or(self.exprs(&items[1..], &kids[1..])?),
                    Some("defn") => return Err(syntax(at, "defn is only allowed at top level")),
                    _ => {
                        let f = self.expr(head, &kids[0])?;
                        ExprKind::Call(Box::new(f), self.exprs(&items[1..], &kids[1..])?)
                    }
                }
            }
        };
        Ok(self.node(at, kind))
    }
}

fn make_usage(r: &Record) -> String {
    let fields: String = r.fields.iter().map(|(n, _)| format!(" :{} E", n)).collect();
    format!("({}{})", r.name, fields)
}

fn with_usage(r: &Record) -> String {
    format!("({}.with E :{} E ...), with fields in the order of the record", r.name, r.fields[0].0)
}

/// `[a : T b c : U]`. Types are optional here; `defn` demands them.
fn params(v: &[Sexp], sp: &SpanTree, records: &Records) -> R<Vec<LambdaParam>> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < v.len() {
        let at = sp.kids[i].at;
        match &v[i] {
            Sexp::Sym(s) if s != ":" => {
                let mut ty = None;
                i += 1;
                if v.get(i).and_then(sym) == Some(":") {
                    let Some(t) = v.get(i + 1) else {
                        return Err(syntax(at, format!("parameter `{}` has `:` but no type", s)));
                    };
                    ty = Some(parse_type(t, &sp.kids[i + 1], records)?);
                    i += 2;
                }
                out.push(LambdaParam { name: s.clone(), ty, at });
            }
            other => return Err(syntax(at, format!("bad parameter `{}`", flat(other)))),
        }
    }
    Ok(out)
}

fn effect_set(es: &[Sexp], sp: &SpanTree) -> R<EffectSet> {
    es.iter().zip(&sp.kids).map(|(e, esp)| sym(e).map(str::to_string).ok_or_else(|| syntax(esp.at, "effects must be symbols"))).collect()
}

fn budget(xs: &[Sexp], sps: &[SpanTree]) -> R<Budget> {
    let mut b = Budget { wall_ms: None };
    for (x, sp) in xs.iter().zip(sps) {
        match x {
            Sexp::List(v) if v.len() == 2 && sym(&v[0]) == Some("wall-ms") => match &v[1] {
                Sexp::Int(n) => b.wall_ms = Some(*n as f64),
                _ => return Err(syntax(sp.at, "(wall-ms N) needs an integer")),
            },
            _ => return Err(syntax(sp.at, format!("unknown budget item `{}`", flat(x)))),
        }
    }
    Ok(b)
}

fn parse_type(e: &Sexp, sp: &SpanTree, records: &Records) -> R<Type> {
    let bad = || {
        let msg = format!("unknown type `{}`; expected i64, Bool, Str, (Vec T), (Fn [T ...] R) or a record", flat(e));
        Diag::new(ErrorKind::Type, sp.at, msg)
    };
    match e {
        Sexp::Sym(s) => match s.as_str() {
            "i64" => Ok(Type::I64),
            "Bool" => Ok(Type::Bool),
            "Str" => Ok(Type::Str),
            name => records.get(name).map(|r| Type::Record(r.clone())).ok_or_else(bad),
        },
        Sexp::List(v) => match (v.first().and_then(sym), v.len()) {
            (Some("Vec"), 2) => Ok(Type::Vec(Box::new(parse_type(&v[1], &sp.kids[1], records)?))),
            (Some("Fn"), 3 | 5) => {
                let Sexp::Vector(ps) = &v[1] else { return Err(bad()) };
                let ps = ps.iter().zip(&sp.kids[1].kids).map(|(p, psp)| parse_type(p, psp, records)).collect::<R<_>>()?;
                let ret = parse_type(&v[2], &sp.kids[2], records)?;
                let effs = match v.get(3..) {
                    Some([Sexp::Kw(k), Sexp::Vector(es)]) if k == "effects" => effect_set(es, &sp.kids[4])?,
                    Some([]) => EffectSet::new(),
                    _ => return Err(bad()),
                };
                Ok(Type::Fn(ps, Box::new(ret), effs))
            }
            _ => Err(bad()),
        },
        _ => Err(bad()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sexp::parse_all_spanned;

    fn lower_src(src: &str) -> R<Module> {
        let (f, s) = parse_all_spanned(src).unwrap();
        lower(&f, &s)
    }

    fn err_at(src: &str) -> (&'static str, usize, usize) {
        let d = lower_src(src).unwrap_err();
        let at = d.at.expect("positioned");
        (d.kind.as_str(), at.line, at.col)
    }

    #[test]
    fn resolves_locals_globals_and_builtins() {
        let m = lower_src("(defn f [len : i64] -> i64 (g len))\n(defn g [x : i64] -> i64 (+ x 1))").unwrap();
        let ExprKind::Call(head, args) = &m.fns[0].body[0].kind else { panic!() };
        assert!(matches!(head.kind, ExprKind::Global(1)));
        assert!(matches!(&args[0].kind, ExprKind::Local(n) if n == "len"));
        let ExprKind::Call(head, _) = &m.fns[1].body[0].kind else { panic!() };
        assert!(matches!(head.kind, ExprKind::Builtin(Builtin::Add)));
    }

    #[test]
    fn result_is_bound_only_in_ensures() {
        assert!(lower_src("(defn f [x : i64] -> i64 (:ensures (>= result x)) x)").is_ok());
        assert_eq!(err_at("(defn f [x : i64] -> i64\n  (:requires (>= result x)) x)"), ("unbound", 2, 18));
    }

    #[test]
    fn unbound_symbols_are_positioned() {
        assert_eq!(err_at("(defn f [] -> i64\n  (let [y 1] (+ y z)))"), ("unbound", 2, 19));
    }

    #[test]
    fn defn_needs_parameter_and_return_types() {
        assert_eq!(err_at("(defn f [x] -> i64 x)"), ("type", 1, 10));
        assert_eq!(err_at("(defn f [x : i64] x)"), ("type", 1, 7));
        assert_eq!(err_at("(defn f [x : int] -> i64 x)"), ("type", 1, 14));
    }

    #[test]
    fn finds_direct_and_mutual_recursion() {
        let m = lower_src(
            "(defn even [n : i64] -> Bool (if (= n 0) true (odd (- n 1))))
             (defn odd [n : i64] -> Bool (if (= n 0) false (even (- n 1))))
             (defn fact [n : i64] -> i64 (if (= n 0) 1 (* n (fact (- n 1)))))
             (defn main [] -> Bool (even 4))",
        )
        .unwrap();
        let g = m.call_graph();
        assert_eq!((0..4).map(|f| g.recursive(f)).collect::<Vec<_>>(), [true, true, true, false]);
        assert!(g.same_component(0, 1) && !g.same_component(0, 2) && !g.same_component(0, 3));
        assert_eq!(g.all_reached(|f| f != 1), [false, false, true, false]);
        assert_eq!(g.all_reached(|f| f != 3), [true, true, true, false]);
    }

    #[test]
    fn components_match_reachability() {
        let mut seed = 0x9e37_79b9_u64;
        let mut next = |n: usize| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            (seed >> 33) as usize % n
        };
        for _ in 0..500 {
            let n = 1 + next(8);
            let edges: Vec<Vec<FnIdx>> = (0..n).map(|_| (0..next(3)).map(|_| next(n)).collect()).collect();
            let mut reach = vec![vec![false; n]; n];
            for (f, row) in reach.iter_mut().enumerate() {
                let mut stack = edges[f].clone();
                while let Some(g) = stack.pop() {
                    if !std::mem::replace(&mut row[g], true) {
                        stack.extend(&edges[g]);
                    }
                }
            }
            let bad = next(n);
            let g = CallGraph::new(edges.clone());
            let fine = g.all_reached(|f| f != bad);
            for a in 0..n {
                assert_eq!(g.recursive(a), reach[a][a], "{:?}", edges);
                assert_eq!(fine[a], a != bad && !reach[a][bad], "{:?}", edges);
                for (b, from_b) in reach.iter().enumerate() {
                    assert_eq!(g.same_component(a, b), a == b || (reach[a][b] && from_b[a]), "{:?}", edges);
                }
            }
        }
    }

    #[test]
    fn records_may_refer_to_one_another_in_any_order_but_not_in_a_cycle() {
        let m = lower_src("(record A [B : i64 b : (Vec B)])\n(defn f [a : A] -> i64 (A.B a))\n(record B [c : C])\n(record C [n : i64])")
            .unwrap();
        assert_eq!(m.types.iter().map(|t| t.record.name.as_str()).collect::<Vec<_>>(), ["A", "B", "C"]);
        assert_eq!(m.fns.len(), 1);
        let Type::Vec(b) = &m.types[0].record.fields[1].1 else { panic!() };
        assert_eq!(**b, Type::Record(m.types[1].record.clone()));
        for src in ["(record A [a : A])", "(record A [b : (Vec B)]) (record B [a : A])"] {
            let e = lower_src(src).unwrap_err();
            assert!(e.kind == ErrorKind::Load && e.msg.contains("A contains itself via (A"), "{:?}", e);
        }
    }

    #[test]
    fn malformed_records_are_rejected() {
        for (src, want) in [
            ("(record A)", "write a record as"),
            ("(record A [])", "needs a field"),
            ("(record A [x])", "field `x` of A needs a type"),
            ("(record A [x : i64 x : Bool])", "two fields named `x`"),
            ("(record A [with : i64])", "cannot name a field"),
            ("(record A [x.y : i64])", "cannot name a field"),
            ("(record A [f : (Vec (Fn [i64] i64))])", "cannot hold a function"),
            ("(record A [x : B])", "unknown type `B`"),
            ("(record a [x : i64])", "cannot name a type"),
            ("(record A.B [x : i64])", "cannot name a type"),
            ("(record Vec [x : i64])", "cannot name a type"),
            ("(record A [x : i64]) (record A [x : i64])", "duplicate definition of A"),
            ("(record A [x : i64]) (defn A [] -> i64 1)", "duplicate definition of A"),
            ("(defn A.x [] -> i64 1) (record A [x : i64])", "duplicate definition of A.x"),
            ("(defn A.with [] -> i64 1) (record A [x : i64])", "duplicate definition of A.with"),
        ] {
            let e = lower_src(src).unwrap_err();
            assert!(e.msg.contains(want) && e.at.is_some(), "{}: {:?}", src, e);
        }
        assert!(lower_src("(record A [x : i64]) (defn A.y [] -> i64 1)").is_ok());
    }

    #[test]
    fn a_record_value_names_its_fields_in_order() {
        let of = |e: &str| lower_src(&format!("(record P [x : i64 y : i64])\n(defn f [p : P] -> P {})", e));
        assert!(of("(P.with (P :x 1 :y (P.x p)) :y 2)").is_ok());
        for (e, want) in [
            ("(P :x 1)", "field `y` of P is missing"),
            ("(P :y 1)", "field `x` of P is missing"),
            ("(P)", "field `x` of P is missing"),
            ("(P :y 1 :x 1)", "field `x` of P is repeated or out of order"),
            ("(P :x 1 :x 1 :y 1)", "field `x` of P is repeated or out of order"),
            ("(P :x 1 :y 1 :z 1)", "P has no field `z`"),
            ("(P 1 2)", "expected a field of P, got `1`"),
            ("(P :x 1 :y)", "field `y` has no value"),
            ("(P.with p)", "needs a value and a field"),
            ("(P.with :x 1)", "needs a value and a field"),
            ("(P.with p :y 1 :x 1)", "repeated or out of order"),
            ("(P.with p :z 1)", "P has no field `z`"),
            ("P", "`P` is not a value"),
            ("(map P.with [p])", "`P.with` is not a value"),
            ("(P.z p)", "unbound symbol `P.z`"),
        ] {
            let d = of(e).unwrap_err();
            assert!(d.msg.contains(want) && d.kind.exit_code() == 1, "{}: {:?}", e, d);
        }
        // A local of the same name wins, as it does over a `defn`.
        assert!(lower_src("(record P [x : i64]) (defn f [P : (Fn [i64] i64)] -> i64 (P 1))").is_ok());
    }

    #[test]
    fn parses_function_types_with_latent_effects() {
        let m = lower_src("(defn f [g : (Fn [i64 Bool] Str :effects [io])] -> (Fn [] i64) g)").unwrap();
        assert_eq!(m.fns[0].params[0].ty.to_sexp(), "(Fn [i64 Bool] Str :effects [io])");
        assert_eq!(m.fns[0].ret.to_sexp(), "(Fn [] i64)");
    }
}
