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
    /// A record or an enum.
    Data(Arc<TypeDef>),
}

/// A type a program declares (D53): a record or an enum. A record is an
/// enum of one constructor, which has the name of the type. A type holds
/// the declaration itself, so a pass can read the fields without the
/// module. A type never contains itself, so this ends. Names are unique in
/// a module, and so is the `Arc` of each.
#[derive(Debug, PartialEq, Eq)]
pub struct TypeDef {
    pub name: String,
    pub is_enum: bool,
    /// In the order of the declaration. Never empty; a record has one.
    pub ctors: Vec<Ctor>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Ctor {
    /// The name of the type, for a record.
    pub name: String,
    /// In the order of the declaration, and never functions. Never empty in
    /// a record.
    pub fields: Vec<(String, Type)>,
}

impl Ctor {
    fn field(&self, name: &str) -> Option<usize> {
        self.fields.iter().position(|(n, _)| n == name)
    }
}

impl TypeDef {
    /// The fields of a record.
    pub fn fields(&self) -> &[(String, Type)] {
        debug_assert!(!self.is_enum, "only a record has fields of its own");
        &self.ctors[0].fields
    }

    /// `Order.qty`, the name of the function that reads a field of a record.
    pub fn getter(&self, field: usize) -> String {
        format!("{}.{}", self.name, self.fields()[field].0)
    }

    /// `Order` or `Acct.Open`, the name that makes a value.
    pub fn ctor_name(&self, ctor: usize) -> String {
        if self.is_enum {
            format!("{}.{}", self.name, self.ctors[ctor].name)
        } else {
            self.name.clone()
        }
    }

    /// The types of the fields of every constructor.
    pub fn field_types(&self) -> impl Iterator<Item = &Type> {
        self.ctors.iter().flat_map(|c| c.fields.iter().map(|(_, t)| t))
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
            Type::Data(r) => r.name.clone(),
        }
    }

    /// Whether a value of this type holds functions.
    pub fn has_fn(&self) -> bool {
        match self {
            Type::Fn(..) => true,
            Type::Vec(t) => t.has_fn(),
            Type::I64 | Type::Bool | Type::Str | Type::Data(_) => false,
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
            ExprKind::VecLit(v) | ExprKind::Do(v) | ExprKind::And(v) | ExprKind::Or(v) | ExprKind::Make(_, _, v) => v.iter().collect(),
            ExprKind::If(c, t, f) => vec![c, t, f],
            ExprKind::Match(of, _, arms) => std::iter::once(&**of).chain(arms.iter().map(|a| &a.body)).collect(),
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
            ExprKind::VecLit(v)
            | ExprKind::Do(v)
            | ExprKind::And(v)
            | ExprKind::Or(v)
            | ExprKind::Lambda(_, v)
            | ExprKind::Make(_, _, v) => {
                v.iter_mut().for_each(|e| e.for_each_global(f));
            }
            ExprKind::If(c, t, e) => [c, t, e].into_iter().for_each(|e| e.for_each_global(f)),
            ExprKind::Match(of, _, arms) => {
                std::iter::once(&mut **of).chain(arms.iter_mut().map(|a| &mut a.body)).for_each(|e| e.for_each_global(f));
            }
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
    /// `(Order :id E :qty E)` or `(Acct.Open :balance E)`: the number of the
    /// constructor, and a value for each of its fields, in order (D54).
    Make(Arc<TypeDef>, usize, Vec<Expr>),
    /// `(Order.with E :qty E)`: a copy of a record with some fields
    /// replaced, each once and in order.
    With(Arc<TypeDef>, Box<Expr>, Vec<(usize, Expr)>),
    /// `Order.qty`, the function that reads a field of a record.
    Getter(Arc<TypeDef>, usize),
    /// `(match E (Acct.Open [:balance b] E) (Acct.Closed [] E))`: one arm
    /// for each constructor, in order (D55).
    Match(Box<Expr>, Arc<TypeDef>, Vec<Arm>),
}

/// The arm of a `match` for one constructor.
#[derive(Clone, Debug)]
pub struct Arm {
    /// The fields the arm names, in order, and the local each is bound to.
    pub binds: Vec<(usize, String)>,
    pub body: Expr,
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
    pub def: Arc<TypeDef>,
    pub at: Pos,
    /// The whole canonical `(record ...)` or `(enum ...)` form.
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
pub const SPECIAL_FORMS: &[&str] = &["if", "let", "fn", "do", "and", "or", "match"];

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
    matches!(form, Sexp::List(items) if matches!(items.first().and_then(sym), Some("record" | "enum")))
}

fn lower_with(forms: &[Sexp], spans: &[SpanTree], obligations: bool) -> R<Module> {
    let types = type_decls(forms, spans)?;
    let records: Records = types.iter().map(|t| (t.def.name.clone(), t.def.clone())).collect();
    let defns = || forms.iter().zip(spans).filter(|(f, _)| !is_type_form(f));
    let mut index = HashMap::new();
    for (f, sp) in defns() {
        let bad = || syntax(sp.at, format!("top-level form must be (defn ...), (record ...) or (enum ...), got `{}`", flat(f)));
        let Sexp::List(items) = f else { return Err(bad()) };
        if items.first().and_then(sym) != Some("defn") {
            return Err(bad());
        }
        let Some(Sexp::Sym(name)) = items.get(1) else { return Err(syntax(sp.at, "defn needs a name")) };
        if Builtin::from_name(name).is_some() || SPECIAL_FORMS.contains(&name.as_str()) {
            return Err(Diag::new(ErrorKind::Load, sp.kids[1].at, format!("{} is a builtin name; give the function another name", name)));
        }
        let owner = match resolve_type_name(&records, name) {
            TypeName::None => None,
            TypeName::Make(t, _) | TypeName::Enum(t) | TypeName::With(t) | TypeName::Getter(t, _) => Some(t),
        };
        if let Some(t) = owner {
            let kind = if t.is_enum { "an enum" } else { "a record" };
            return Err(Diag::new(ErrorKind::Load, sp.kids[1].at, format!("duplicate definition of {}, which {} defines", name, kind)));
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

type Records = HashMap<String, Arc<TypeDef>>;

/// What a name that a type declaration introduces stands for.
enum TypeName<'r> {
    None,
    /// `Order` or `Acct.Open`, and the number of the constructor
    Make(&'r Arc<TypeDef>, usize),
    /// `Acct`, which makes nothing: an enum makes values with its
    /// constructors
    Enum(&'r Arc<TypeDef>),
    /// `Order.with`
    With(&'r Arc<TypeDef>),
    /// `Order.qty`
    Getter(&'r Arc<TypeDef>, usize),
}

fn resolve_type_name<'r>(records: &'r Records, name: &str) -> TypeName<'r> {
    // Neither a type, nor a field, nor a constructor has a `.` in its name.
    let Some((ty, member)) = name.split_once('.') else {
        return match records.get(name) {
            Some(t) if t.is_enum => TypeName::Enum(t),
            Some(t) => TypeName::Make(t, 0),
            None => TypeName::None,
        };
    };
    match records.get(ty) {
        Some(t) if t.is_enum => t.ctors.iter().position(|c| c.name == member).map_or(TypeName::None, |c| TypeName::Make(t, c)),
        Some(r) if member == "with" => TypeName::With(r),
        Some(r) => r.ctors[0].field(member).map_or(TypeName::None, |i| TypeName::Getter(r, i)),
        None => TypeName::None,
    }
}

/// A constructor as written: its name, its fields, and where they are.
type CtorForm<'f> = (&'f str, Pos, &'f [Sexp], &'f SpanTree);

/// The type declarations among `forms`, in source order. They may refer to
/// one another in any order, but not in a cycle (D53).
fn type_decls(forms: &[Sexp], spans: &[SpanTree]) -> R<Vec<TypeDecl>> {
    let mut decls = Declarations { forms: HashMap::new(), done: HashMap::new(), open: Vec::new() };
    let mut names = Vec::new();
    for (f, sp) in forms.iter().zip(spans).filter(|(f, _)| is_type_form(f)) {
        let Sexp::List(items) = f else { unreachable!("is_type_form accepts only lists") };
        let is_enum = sym(&items[0]) == Some("enum");
        let Some(Sexp::Sym(name)) = items.get(1) else { return Err(syntax(sp.at, type_usage(is_enum))) };
        let at = sp.kids[1].at;
        if !capitalized(name) || ["Bool", "Str", "Vec", "Fn"].contains(&name.as_str()) {
            return Err(Diag::new(
                ErrorKind::Load,
                at,
                format!("{} cannot name a type; use a new name that starts with a capital letter and has no `.`", name),
            ));
        }
        let ctors: Vec<CtorForm> = if is_enum {
            let mut ctors: Vec<CtorForm> = Vec::new();
            for (c, csp) in items[2..].iter().zip(&sp.kids[2..]) {
                let Sexp::List(parts) = c else { return Err(syntax(csp.at, type_usage(true))) };
                let (Some(Sexp::Sym(cname)), Some(Sexp::Vector(fields)), 2) = (parts.first(), parts.get(1), parts.len()) else {
                    return Err(syntax(csp.at, type_usage(true)));
                };
                if !capitalized(cname) {
                    let msg = format!("{} cannot name a constructor; use a name that starts with a capital letter and has no `.`", cname);
                    return Err(Diag::new(ErrorKind::Load, csp.kids[0].at, msg));
                }
                if ctors.iter().any(|(n, ..)| n == cname) {
                    return Err(Diag::new(ErrorKind::Load, csp.kids[0].at, format!("{} has two constructors named {}", name, cname)));
                }
                ctors.push((cname, csp.at, fields, &csp.kids[1]));
            }
            if ctors.is_empty() {
                return Err(syntax(sp.at, format!("the enum {} needs a constructor", name)));
            }
            ctors
        } else {
            let (Some(Sexp::Vector(fields)), 3) = (items.get(2), items.len()) else { return Err(syntax(sp.at, type_usage(false))) };
            vec![(name, sp.at, fields, &sp.kids[2])]
        };
        if decls.forms.insert(name, (is_enum, ctors)).is_some() {
            return Err(Diag::new(ErrorKind::Load, at, format!("duplicate definition of {}", name)));
        }
        names.push((name, sp.at, f));
    }
    for (name, at, _) in &names {
        decls.declare(name, *at)?;
    }
    Ok(names.into_iter().map(|(name, at, f)| TypeDecl { def: decls.done[name].clone(), at, source: f.clone() }).collect())
}

fn capitalized(name: &str) -> bool {
    name.starts_with(char::is_uppercase) && !name.contains('.')
}

fn type_usage(is_enum: bool) -> &'static str {
    if is_enum {
        "write an enum as (enum Name (Ctor [field : T ...]) ...)"
    } else {
        "write a record as (record Name [field : T ...])"
    }
}

struct Declarations<'f> {
    forms: HashMap<&'f str, (bool, Vec<CtorForm<'f>>)>,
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
        let (is_enum, forms) = self.forms[name].clone();
        self.open.push(name);
        let mut ctors = Vec::new();
        for (cname, cat, items, sp) in forms {
            self.declare_named(items, &sp.kids)?;
            // `Acct.Open` for a constructor of an enum.
            let owner = if is_enum { format!("{}.{}", name, cname) } else { name.to_string() };
            let mut fields: Vec<(String, Type)> = Vec::new();
            for p in params(items, sp, &self.done)? {
                let Some(ty) = p.ty else {
                    return Err(Diag::new(
                        ErrorKind::Type,
                        p.at,
                        format!("field `{}` of {} needs a type: `{} : T`", p.name, owner, p.name),
                    ));
                };
                if ty.has_fn() {
                    return Err(Diag::new(ErrorKind::Type, p.at, format!("field `{}` of {} cannot hold a function", p.name, owner)));
                }
                if p.name.contains('.') || p.name == "with" {
                    return Err(Diag::new(
                        ErrorKind::Load,
                        p.at,
                        format!("`{}` cannot name a field: {}.{} is taken", p.name, name, p.name),
                    ));
                }
                if fields.iter().any(|(n, _)| *n == p.name) {
                    return Err(Diag::new(ErrorKind::Load, p.at, format!("{} has two fields named `{}`", owner, p.name)));
                }
                fields.push((p.name, ty));
            }
            // A constructor of an enum may have none: `(Acct.Closed)`.
            if fields.is_empty() && !is_enum {
                return Err(syntax(cat, format!("the record {} needs a field", name)));
            }
            ctors.push(Ctor { name: cname.to_string(), fields });
        }
        self.open.pop();
        self.done.insert(name.to_string(), Arc::new(TypeDef { name: name.to_string(), is_enum, ctors }));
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
            TypeName::Make(t, c) => {
                return Err(Diag::new(ErrorKind::Type, at, format!("`{}` is not a value; write {}", s, make_usage(t, c))));
            }
            TypeName::Enum(t) => return Err(Diag::new(ErrorKind::Type, at, enum_usage(t))),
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
    fn field_values(&mut self, t: &TypeDef, c: usize, items: &[Sexp], sps: &[SpanTree], at: Pos, usage: &str) -> R<Vec<(usize, Expr)>> {
        let mut out: Vec<(usize, Expr)> = Vec::new();
        for (pair, psp) in items.chunks(2).zip(sps.chunks(2)) {
            let i = field_name(t, c, &pair[0], psp[0].at, out.last().map(|(i, _)| *i), usage)?;
            let Some(value) = pair.get(1) else {
                return Err(field_error(at, format!("field `{}` has no value", t.ctors[c].fields[i].0), usage));
            };
            out.push((i, self.expr(value, &psp[1])?));
        }
        Ok(out)
    }

    fn make(&mut self, t: &Arc<TypeDef>, c: usize, items: &[Sexp], sps: &[SpanTree], at: Pos) -> R<ExprKind> {
        let usage = make_usage(t, c);
        let values = self.field_values(t, c, items, sps, at, &usage)?;
        let fields = &t.ctors[c].fields;
        // In order and without repeats, so only a missing one is left.
        if let Some(i) = (0..fields.len()).find(|i| values.get(*i).is_none_or(|(got, _)| got != i)) {
            let msg = format!("field `{}` of {} is missing; write {}", fields[i].0, t.ctor_name(c), usage);
            return Err(Diag::new(ErrorKind::Type, at, msg));
        }
        Ok(ExprKind::Make(t.clone(), c, values.into_iter().map(|(_, e)| e).collect()))
    }

    fn with(&mut self, r: &Arc<TypeDef>, items: &[Sexp], sps: &[SpanTree], at: Pos) -> R<ExprKind> {
        let usage = with_usage(r);
        if items.len() < 2 || matches!(items[0], Sexp::Kw(_)) {
            return Err(Diag::new(ErrorKind::Type, at, format!("{}.with needs a value and a field; write {}", r.name, usage)));
        }
        let base = self.expr(&items[0], &sps[0])?;
        let new = self.field_values(r, 0, &items[1..], &sps[1..], at, &usage)?;
        Ok(ExprKind::With(r.clone(), Box::new(base), new))
    }

    /// `(match E (Acct.Open [:balance b] E) (Acct.Closed [] E))`. The arms
    /// name the type, so the arms that are missing are known here, before
    /// the type of `E` is (D55).
    fn match_(&mut self, items: &[Sexp], sps: &[SpanTree], at: Pos) -> R<ExprKind> {
        const USAGE: &str = "(match E (Ctor [:field name ...] E) ...)";
        let Some((scrutinee, arms)) = items.split_first().filter(|(_, arms)| !arms.is_empty()) else {
            return Err(syntax(at, format!("write a match as {}, with an arm for each constructor", USAGE)));
        };
        let of = self.expr(scrutinee, &sps[0])?;
        let mut ty: Option<&Arc<TypeDef>> = None;
        let mut out: Vec<Arm> = Vec::new();
        for (arm, asp) in arms.iter().zip(&sps[1..]) {
            let parts = match arm {
                Sexp::List(parts) if parts.len() == 3 => parts,
                _ => return Err(syntax(asp.at, format!("write an arm as (Ctor [:field name ...] E); a match is {}", USAGE))),
            };
            let head = sym(&parts[0]).map_or(TypeName::None, |s| resolve_type_name(self.records, s));
            let TypeName::Make(t, c) = head else {
                return Err(Diag::new(ErrorKind::Type, asp.kids[0].at, format!("`{}` is not a constructor", flat(&parts[0]))));
            };
            let first = *ty.get_or_insert(t);
            if !Arc::ptr_eq(first, t) {
                let msg = format!("the arms of a match name one type: {} is not a constructor of {}", flat(&parts[0]), first.name);
                return Err(Diag::new(ErrorKind::Type, asp.kids[0].at, msg));
            }
            let pattern = pattern_usage(t, c);
            if c != out.len() {
                let msg = if c < out.len() {
                    format!("the arm for {} is repeated or out of order; write the arms in the order of {}", t.ctor_name(c), t.name)
                } else {
                    format!("the match misses {}; write the arms in the order of {}", t.ctor_name(out.len()), t.name)
                };
                return Err(Diag::new(ErrorKind::Type, asp.kids[0].at, msg));
            }
            let Sexp::Vector(names) = &parts[1] else {
                return Err(syntax(asp.kids[1].at, format!("the fields an arm names come in a vector: {}", pattern)));
            };
            let mut binds: Vec<(usize, String)> = Vec::new();
            for (pair, psp) in names.chunks(2).zip(asp.kids[1].kids.chunks(2)) {
                let i = field_name(t, c, &pair[0], psp[0].at, binds.last().map(|(i, _)| *i), &pattern)?;
                let Some(Sexp::Sym(n)) = pair.get(1) else {
                    return Err(field_error(asp.kids[1].at, format!("field `{}` needs a name", flat(&pair[0])), &pattern));
                };
                if binds.iter().any(|(_, b)| b == n) {
                    return Err(field_error(psp[1].at, format!("`{}` names two fields", n), &pattern));
                }
                binds.push((i, n.clone()));
            }
            let depth = self.scope.len();
            self.scope.extend(binds.iter().map(|(_, n)| n.clone()));
            let body = self.expr(&parts[2], &asp.kids[2]);
            self.scope.truncate(depth);
            out.push(Arm { binds, body: body? });
        }
        let t = ty.expect("a match has an arm").clone();
        if out.len() < t.ctors.len() {
            return Err(Diag::new(
                ErrorKind::Type,
                at,
                format!("the match misses {}; write an arm for each constructor", t.ctor_name(out.len())),
            ));
        }
        Ok(ExprKind::Match(Box::new(of), t, out))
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
                    TypeName::Make(t, c) => {
                        let kind = self.make(t, c, &items[1..], &kids[1..], at)?;
                        return Ok(self.node(at, kind));
                    }
                    TypeName::With(r) => {
                        let kind = self.with(r, &items[1..], &kids[1..], at)?;
                        return Ok(self.node(at, kind));
                    }
                    TypeName::Enum(t) => return Err(Diag::new(ErrorKind::Type, kids[0].at, enum_usage(t))),
                    TypeName::Getter(..) | TypeName::None => {}
                }
                match sym(head) {
                    Some("match") => self.match_(&items[1..], &kids[1..], at)?,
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

/// The number of the field `key` names in constructor `c`, which must come
/// after the field `last` (D54).
fn field_name(t: &TypeDef, c: usize, key: &Sexp, at: Pos, last: Option<usize>, usage: &str) -> R<usize> {
    let owner = t.ctor_name(c);
    let Sexp::Kw(k) = key else { return Err(field_error(at, format!("expected a field of {}, got `{}`", owner, flat(key)), usage)) };
    let fields = &t.ctors[c].fields;
    let Some(i) = fields.iter().position(|(n, _)| n == k) else {
        let has = if fields.is_empty() { format!("{} has no fields", owner) } else { format!("{} has no field `{}`", owner, k) };
        return Err(field_error(at, has, usage));
    };
    if last.is_some_and(|last| last >= i) {
        return Err(field_error(at, format!("field `{}` of {} is repeated or out of order", k, owner), usage));
    }
    Ok(i)
}

fn field_error(at: Pos, msg: String, usage: &str) -> Diag {
    Diag::new(ErrorKind::Type, at, format!("{}; write {}", msg, usage))
}

fn make_usage(t: &TypeDef, c: usize) -> String {
    let fields: String = t.ctors[c].fields.iter().map(|(n, _)| format!(" :{} E", n)).collect();
    format!("({}{})", t.ctor_name(c), fields)
}

fn with_usage(r: &TypeDef) -> String {
    format!("({}.with E :{} E ...), with fields in the order of the record", r.name, r.fields()[0].0)
}

fn pattern_usage(t: &TypeDef, c: usize) -> String {
    let fields: Vec<String> = t.ctors[c].fields.iter().map(|(n, _)| format!(":{} {}", n, n)).collect();
    format!("({} [{}] E), with the fields it uses in the order of {}", t.ctor_name(c), fields.join(" "), t.name)
}

fn enum_usage(t: &TypeDef) -> String {
    let ctors: Vec<String> = (0..t.ctors.len()).map(|c| t.ctor_name(c)).collect();
    format!("the enum {} makes values with its constructors: {}", t.name, ctors.join(", "))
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
            name => records.get(name).map(|r| Type::Data(r.clone())).ok_or_else(bad),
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
        assert_eq!(m.types.iter().map(|t| t.def.name.as_str()).collect::<Vec<_>>(), ["A", "B", "C"]);
        assert_eq!(m.fns.len(), 1);
        let Type::Vec(b) = &m.types[0].def.fields()[1].1 else { panic!() };
        assert_eq!(**b, Type::Data(m.types[1].def.clone()));
        for src in [
            "(record A [a : A])",
            "(record A [b : (Vec B)]) (record B [a : A])",
            "(enum A (X []) (Y [a : A]))",
            "(enum A (X [b : B])) (record B [a : (Vec A)])",
        ] {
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
    fn malformed_enums_are_rejected() {
        for (src, want) in [
            ("(enum A)", "the enum A needs a constructor"),
            ("(enum A [x : i64])", "write an enum as"),
            ("(enum A (X))", "write an enum as"),
            ("(enum A (X [] []))", "write an enum as"),
            ("(enum A X)", "write an enum as"),
            ("(enum A (x []))", "x cannot name a constructor"),
            ("(enum A (X.Y []))", "X.Y cannot name a constructor"),
            ("(enum A (X []) (X [n : i64]))", "A has two constructors named X"),
            ("(enum A (X [n : i64 n : i64]))", "A.X has two fields named `n`"),
            ("(enum A (X [n]))", "field `n` of A.X needs a type"),
            ("(enum A (X [f : (Fn [] i64)]))", "field `f` of A.X cannot hold a function"),
            ("(enum a (X []))", "a cannot name a type"),
            ("(enum A (X [])) (record A [n : i64])", "duplicate definition of A"),
            ("(enum A (X [])) (defn A.X [] -> i64 1)", "duplicate definition of A.X, which an enum defines"),
            ("(enum A (X [])) (defn A [] -> i64 1)", "duplicate definition of A, which an enum defines"),
            ("(defn match [] -> i64 1)", "match is a builtin name"),
        ] {
            let e = lower_src(src).unwrap_err();
            assert!(e.msg.contains(want) && e.at.is_some(), "{}: {:?}", src, e);
        }
        // Only a record has `with` and getters.
        assert!(lower_src("(enum A (X [n : i64])) (defn A.with [] -> i64 1) (defn A.n [] -> i64 1)").is_ok());
    }

    #[test]
    fn an_enum_value_names_its_constructor_and_fields() {
        let of = |e: &str| lower_src(&format!("(enum A (X [n : i64 m : i64]) (Y []))\n(defn f [a : A] -> A {})", e));
        assert!(of("(A.X :n 1 :m 2)").is_ok() && of("(A.Y)").is_ok());
        for (e, want) in [
            ("(A.X :n 1)", "field `m` of A.X is missing; write (A.X :n E :m E)"),
            ("(A.X :m 1 :n 2)", "field `n` of A.X is repeated or out of order"),
            ("(A.Y :n 1)", "A.Y has no fields; write (A.Y)"),
            ("(A :n 1)", "the enum A makes values with its constructors: A.X, A.Y"),
            ("A", "the enum A makes values with its constructors"),
            ("A.Y", "`A.Y` is not a value; write (A.Y)"),
            ("(A.n a)", "unbound symbol `A.n`"),
            ("(A.with a :n 1)", "unbound symbol `A.with`"),
            ("(A.Z)", "unbound symbol `A.Z`"),
        ] {
            let d = of(e).unwrap_err();
            assert!(d.msg.contains(want) && d.kind.exit_code() == 1, "{}: {:?}", e, d);
        }
    }

    #[test]
    fn a_match_has_one_arm_for_each_constructor_in_order() {
        let decls = "(enum A (X [n : i64 m : i64]) (Y []) (Z [s : Str]))\n(record P [x : i64])\n";
        let of = |e: &str| lower_src(&format!("{}(defn f [a : A p : P] -> i64 {})", decls, e));
        for ok in [
            "(match a (A.X [:n n :m m] (+ n m)) (A.Y [] 0) (A.Z [] 1))",
            "(match a (A.X [:m n] n) (A.Y [] 0) (A.Z [:s a] (len [a])))",
            "(match p (P [:x x] x))",
            "(match p (P [] 0))",
        ] {
            assert!(of(ok).is_ok(), "{}: {:?}", ok, of(ok));
        }
        for (e, want) in [
            ("(match a (A.X [] 0) (A.Y [] 0))", "the match misses A.Z; write an arm for each constructor"),
            ("(match a (A.X [] 0) (A.Z [] 0) (A.Y [] 0))", "the match misses A.Y; write the arms in the order of A"),
            ("(match a (A.X [] 0) (A.Y [] 0) (A.Y [] 0) (A.Z [] 0))", "the arm for A.Y is repeated or out of order"),
            ("(match a (A.X [] 0) (A.Y [] 0) (A.Z [] 0) (A.X [] 0))", "the arm for A.X is repeated or out of order"),
            ("(match a (A.X [] 0) (P [] 0))", "the arms of a match name one type: P is not a constructor of A"),
            ("(match a (_ [] 0))", "`_` is not a constructor"),
            ("(match a (A [] 0))", "`A` is not a constructor"),
            ("(match a (A.X [:m m :n n] 0) (A.Y [] 0) (A.Z [] 0))", "field `n` of A.X is repeated or out of order"),
            ("(match a (A.X [:k k] 0) (A.Y [] 0) (A.Z [] 0))", "A.X has no field `k`"),
            ("(match a (A.X [:n n :m n] 0) (A.Y [] 0) (A.Z [] 0))", "`n` names two fields"),
            ("(match a (A.X [:n] 0) (A.Y [] 0) (A.Z [] 0))", "field `:n` needs a name"),
            ("(match a (A.X [:n 1] 0) (A.Y [] 0) (A.Z [] 0))", "field `:n` needs a name"),
            ("(match a (A.X [n n] 0) (A.Y [] 0) (A.Z [] 0))", "expected a field of A.X, got `n`"),
        ] {
            let d = of(e).unwrap_err();
            assert!(d.msg.contains(want) && d.kind.exit_code() == 1, "{}: {:?}", e, d);
        }
        for (e, want) in [
            ("(match a)", "write a match as"),
            ("(match)", "write a match as"),
            ("(match a (A.X 0) (A.Y [] 0) (A.Z [] 0))", "write an arm as"),
            ("(match a (A.X [] 0 1) (A.Y [] 0) (A.Z [] 0))", "write an arm as"),
            ("(match a (A.X (n) 0) (A.Y [] 0) (A.Z [] 0))", "come in a vector"),
        ] {
            let d = of(e).unwrap_err();
            assert!(d.msg.contains(want) && d.kind == ErrorKind::Syntax, "{}: {:?}", e, d);
        }
        // The names an arm binds are in scope in its body only.
        let d = of("(match a (A.X [:n k] k) (A.Y [] k) (A.Z [] 0))").unwrap_err();
        assert!(d.msg.contains("unbound symbol `k`"), "{:?}", d);
    }

    #[test]
    fn parses_function_types_with_latent_effects() {
        let m = lower_src("(defn f [g : (Fn [i64 Bool] Str :effects [io])] -> (Fn [] i64) g)").unwrap();
        assert_eq!(m.fns[0].params[0].ty.to_sexp(), "(Fn [i64 Bool] Str :effects [io])");
        assert_eq!(m.fns[0].ret.to_sexp(), "(Fn [] i64)");
    }
}
