//! Verification conditions (M1-4). Each function body is executed
//! symbolically; every property it must satisfy at some point becomes one
//! `Obligation` carrying a self-contained SMT-LIB script.
//!
//! Verification is modular: a call checks the callee's `:requires` and
//! assumes its `:ensures`, recursive calls included, so results are partial
//! correctness. `:decreases` adds VCs that recursion ends (D36), which
//! `verify::termination` puts together. `perm?` compares occurrence counts
//! (`cnt-VI`, one function for each vector sort), defined for each vector
//! operation the first time a `perm?`
//! needs it. A construct with no encoding (vectors of functions) becomes a fresh
//! unconstrained constant; assuming something about it constrains nothing
//! else, so it is sound.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;

use crate::ast::{Arm, CallGraph, Clause, Expr, ExprId, ExprKind, FnDecl, FnIdx, LambdaParam, Module, Type, TypeDef};
use crate::builtin::Builtin;
use crate::sexp::Pos;
use crate::smt::{
    counts_decl, default_array, eq_fn, field_sel, int_lit, is_ctor, make_record, quote_sym, record_decl, record_sort, sort, str_lit,
    vec_decl, vec_sort, I64_MIN, MAX_LEN, PRELUDE,
};
use crate::types::{Ty, TypeInfo};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum VcKind {
    Requires {
        callee: String,
        index: usize,
    },
    Ensures {
        index: usize,
    },
    Overflow,
    DivZero,
    Bounds,
    /// The caller's measure is at least 0, and the callee's, for these
    /// arguments, is smaller.
    Decreases {
        callee: String,
    },
    /// The function's `:decreases` can be used as a measure. Only ever
    /// `unsupported`.
    Measure,
    /// The requires of a spec obligation contradict each other. Unlike the
    /// others, `proved` here is a defect of the spec (D35).
    Vacuous,
}

impl VcKind {
    pub fn name(&self) -> &'static str {
        match self {
            VcKind::Requires { .. } => "requires",
            VcKind::Ensures { .. } => "ensures",
            VcKind::Overflow => "overflow",
            VcKind::DivZero => "div-zero",
            VcKind::Bounds => "bounds",
            VcKind::Decreases { .. } => "decreases",
            VcKind::Measure => "measure",
            VcKind::Vacuous => "vacuous",
        }
    }

    pub fn to_sexp(&self) -> String {
        match self {
            VcKind::Requires { callee, index } => format!("requires :callee {} :clause {}", callee, index),
            VcKind::Ensures { index } => format!("ensures :clause {}", index),
            VcKind::Overflow => "overflow".into(),
            VcKind::DivZero => "div-zero".into(),
            VcKind::Bounds => "bounds".into(),
            VcKind::Decreases { callee } => format!("decreases :callee {}", callee),
            VcKind::Measure => "measure".into(),
            VcKind::Vacuous => "vacuous".into(),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Goal {
    /// Asserts everything known plus the negated goal; `unsat` means proved.
    Script(String),
    Unsupported(String),
}

/// Which part of the function being verified an obligation came from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Site {
    Body,
    Requires(usize),
    Ensures(usize),
    Decreases,
}

/// Where an obligation is attached: the call or clause expression.
#[derive(Clone, Copy)]
struct Origin {
    pos: Pos,
    expr: ExprId,
}

impl Origin {
    fn of(e: &Expr) -> Origin {
        Origin { pos: e.at, expr: e.id }
    }
}

#[derive(Clone, Debug)]
pub struct Obligation {
    pub fn_name: String,
    pub kind: VcKind,
    pub at: Pos,
    pub expr: ExprId,
    pub site: Site,
    pub goal: Goal,
    /// SMT constants read back as a counterexample: the function's parameters.
    pub inputs: Vec<(String, Ty)>,
}

impl Obligation {
    /// `(vc :fn F :kind K :at (line L col C)` without the closing paren, so
    /// callers can append the outcome.
    pub fn head_sexp(&self) -> String {
        format!("(vc :fn {} :kind {} :at (line {} col {})", self.fn_name, self.kind.to_sexp(), self.at.line, self.at.col)
    }
}

/// A reference from a recursive function to one of its component.
pub struct RecursiveSite {
    /// The call, or the function's name where it is used as a value.
    pub expr: ExprId,
    at: Pos,
    callee: FnIdx,
    /// Why no measure can be compared here, if so.
    unsupported: Option<&'static str>,
}

/// Every reference from `f` to a function in its component, found in the
/// syntax, so one that symbolic execution never reaches (in a lambda nothing
/// applies) is here too. Termination needs a proved VC at each.
pub fn recursive_sites(m: &Module, g: &CallGraph, f: FnIdx) -> Vec<RecursiveSite> {
    let mut out = Vec::new();
    if !g.recursive(f) {
        return out;
    }
    let d = &m.fns[f];
    let in_requires = Some("a recursive call in a requires clause, which the measure may rely on");
    let mut stack: Vec<(&Expr, Option<&'static str>)> = d.spec.requires.iter().map(|c| (&c.expr, in_requires)).collect();
    stack.extend(d.spec.ensures.iter().map(|c| &c.expr).chain(&d.body).map(|e| (e, None)));
    while let Some((e, unsupported)) = stack.pop() {
        match &e.kind {
            ExprKind::Call(head, args) if matches!(head.kind, ExprKind::Global(_)) => {
                let ExprKind::Global(callee) = head.kind else { unreachable!() };
                if g.same_component(f, callee) {
                    out.push(RecursiveSite { expr: e.id, at: e.at, callee, unsupported });
                }
                stack.extend(args.iter().map(|a| (a, unsupported)));
            }
            ExprKind::Global(callee) if g.same_component(f, *callee) => {
                let unsupported = Some("a recursive function used as a value");
                out.push(RecursiveSite { expr: e.id, at: e.at, callee: *callee, unsupported });
            }
            ExprKind::Lambda(_, body) => {
                let why = unsupported.or(Some("a recursive call inside a lambda"));
                stack.extend(body.iter().map(|b| (b, why)));
            }
            _ => stack.extend(e.children().into_iter().map(|c| (c, unsupported))),
        }
    }
    out
}

/// The measure of `d`, or why it cannot be used. Nothing checks a measure at
/// run time, so it may not depend on a contract that could be wrong: it may
/// not name a function, nor a parameter that holds one.
fn measure(d: &FnDecl) -> Result<&Clause, String> {
    let Some(c) = &d.spec.decreases else { return Err(format!("{} has no :decreases", d.name)) };
    let held: Vec<&str> = d.params.iter().filter(|p| matches!(p.ty, Type::Fn(..))).map(|p| p.name.as_str()).collect();
    if names_function(&c.expr, &held) {
        return Err(format!("the :decreases of {} names a function; it may use builtins and parameters that are data", d.name));
    }
    Ok(c)
}

/// Whether `e` refers to a top-level function or to one of `held`, the
/// parameters in scope that hold a function.
fn names_function(e: &Expr, held: &[&str]) -> bool {
    match &e.kind {
        ExprKind::Global(_) => true,
        ExprKind::Local(n) => held.contains(&n.as_str()),
        ExprKind::Let(binds, body) => {
            let mut held = held.to_vec();
            for (n, v) in binds {
                if names_function(v, &held) {
                    return true;
                }
                held.retain(|h| h != n);
            }
            body.iter().any(|b| names_function(b, &held))
        }
        ExprKind::Lambda(ps, body) => {
            let held: Vec<&str> = held.iter().copied().filter(|h| ps.iter().all(|p| p.name != *h)).collect();
            body.iter().any(|b| names_function(b, &held))
        }
        // A field holds no function, and hides one of the same name.
        ExprKind::Match(of, _, arms) => {
            names_function(of, held)
                || arms.iter().any(|a| {
                    let held: Vec<&str> = held.iter().copied().filter(|h| a.binds.iter().all(|(_, n)| n != h)).collect();
                    names_function(&a.body, &held)
                })
        }
        _ => e.children().into_iter().any(|c| names_function(c, held)),
    }
}

pub fn generate(m: &Module, ty: &TypeInfo) -> Vec<Obligation> {
    let mut out = Vec::new();
    let graph = m.fns.iter().any(|d| d.spec.decreases.is_some()).then(|| m.call_graph());
    for (f, d) in m.fns.iter().enumerate() {
        let mut x = Exec::new(m, ty, d);
        if let (Some(g), Some(_)) = (&graph, &d.spec.decreases) {
            x.recursion = recursive_sites(m, g, f);
        }
        x.function(d);
        out.append(&mut x.out);
    }
    out
}

/// For each spec obligation with requires, a `vacuous` VC whose goal is
/// `false` under the requires: `proved` means no input satisfies them, and
/// the counterexample of `failed` is an input that does.
pub fn vacuity(m: &Module, ty: &TypeInfo) -> Vec<Obligation> {
    let mut out = Vec::new();
    for d in m.fns.iter().filter(|d| d.is_obligation() && !d.spec.requires.is_empty()) {
        let mut x = Exec::new(m, ty, d);
        x.emit = false;
        x.all_defs = true;
        let mut env = x.params(d);
        let mut exact = true;
        for c in &d.spec.requires {
            match x.eval(&c.expr, &mut env) {
                V::T(t) => x.facts.push(t),
                _ => exact = false,
            }
        }
        x.emit = true;
        let at = Origin::of(&d.spec.requires[0].expr);
        if exact && x.approx == 0 {
            x.require(VcKind::Vacuous, at, "false".into());
        } else {
            // A model of over-approximated requires need not be a real input.
            let why = "the requires use a value the SMT encoding only approximates, so a model is not a witness";
            x.obligation(VcKind::Vacuous, at, Goal::Unsupported(why.into()));
        }
        out.append(&mut x.out);
    }
    out
}

impl<'a> Exec<'a> {
    fn new(m: &'a Module, ty: &'a TypeInfo, d: &FnDecl) -> Exec<'a> {
        Exec {
            m,
            ty,
            fn_name: d.name.clone(),
            sorts: Vec::new(),
            decls: Vec::new(),
            facts: Vec::new(),
            fresh: 0,
            binders: 0,
            out: Vec::new(),
            emit: true,
            inputs: Vec::new(),
            site: Site::Body,
            clause_depth: 0,
            vec_ops: HashMap::new(),
            record_ops: HashMap::new(),
            counted: HashMap::new(),
            defs: Vec::new(),
            perms: Vec::new(),
            counted_sorts: Vec::new(),
            approx: 0,
            all_defs: false,
            recursion: Vec::new(),
            measure: Err(String::new()),
            escaping: HashSet::new(),
        }
    }
}

/// The lambdas, and the builtins that can fail, whose value may reach a
/// place where `apply` does not see which function it calls: passed to a
/// function, returned, stored, or picked by an `if`. The others are called
/// where they are written, or only through the `let` that names them.
fn escaping(d: &FnDecl) -> HashSet<ExprId> {
    let mut out = HashSet::new();
    let mut scope = Vec::new();
    for e in d.exprs().chain(d.spec.decreases.iter().map(|c| &c.expr)) {
        find_escaping(e, false, &mut scope, &mut out);
    }
    out
}

/// `called`: the value of `e` is only called, right here. `scope` has the
/// function each local names, if a `let` binds it to one.
fn find_escaping<'e>(e: &'e Expr, called: bool, scope: &mut Vec<(&'e str, Option<ExprId>)>, out: &mut HashSet<ExprId>) {
    let depth = scope.len();
    match &e.kind {
        ExprKind::Builtin(b) if !called && failure_kind(*b).is_some() => {
            out.insert(e.id);
        }
        ExprKind::Lambda(params, body) => {
            if !called {
                out.insert(e.id);
            }
            scope.extend(params.iter().map(|p| (p.name.as_str(), None)));
            body.iter().for_each(|x| find_escaping(x, false, scope, out));
        }
        ExprKind::Local(n) if !called => {
            out.extend(scope.iter().rev().find(|(k, _)| k == n).and_then(|(_, f)| *f));
        }
        ExprKind::Let(binds, body) => {
            for (n, v) in binds {
                // A builtin that cannot fail gets no VC when it escapes.
                let function = match v.kind {
                    ExprKind::Lambda(..) => true,
                    ExprKind::Builtin(b) => failure_kind(b).is_some(),
                    _ => false,
                };
                find_escaping(v, function, scope, out);
                scope.push((n, function.then_some(v.id)));
            }
            body.iter().for_each(|x| find_escaping(x, false, scope, out));
        }
        ExprKind::Call(f, args) => {
            find_escaping(f, true, scope, out);
            let applies = matches!(f.kind, ExprKind::Builtin(Builtin::Map | Builtin::Filter | Builtin::Fold | Builtin::All));
            for (i, a) in args.iter().enumerate() {
                find_escaping(a, applies && i == 0, scope, out);
            }
        }
        ExprKind::Match(of, _, arms) => {
            find_escaping(of, false, scope, out);
            for a in arms {
                scope.extend(a.binds.iter().map(|(_, n)| (n.as_str(), None)));
                find_escaping(&a.body, false, scope, out);
                scope.truncate(depth);
            }
        }
        _ => e.children().into_iter().for_each(|x| find_escaping(x, false, scope, out)),
    }
    scope.truncate(depth);
}

#[derive(Clone)]
enum V<'a> {
    /// An SMT term whose sort is `smt::sort` of the expression's type.
    T(String),
    F(FnV<'a>),
    /// A value with no SMT encoding.
    Opaque,
}

#[derive(Clone)]
enum FnV<'a> {
    /// The scope is shared: it holds the closures made before this one, and
    /// copying their scopes too would double the work with each.
    Lambda(&'a [LambdaParam], &'a [Expr], Rc<Env<'a>>),
    Global(FnIdx),
    Builtin(Builtin),
    /// Reads a field.
    Getter(Arc<TypeDef>, usize),
    /// A function parameter: nothing is known about it but its type.
    Unknown,
}

type Env<'a> = Vec<(String, V<'a>)>;

/// How a vector term was built, so `perm?` can define its occurrence counts
/// from its operands', and `all?` can range over the vector it is a part of.
/// Fields are SMT terms.
#[derive(Clone)]
enum VecOp {
    Concat(String, String),
    Cons(String, String),
    Rest(String),
    Slice(String, String, String),
    Lit(Vec<String>),
    Ite(String, String, String),
}

/// How a record or enum term was built, so that reading a field gives the
/// term the field was made from, with what is known of it (`VecOp`).
#[derive(Clone)]
enum RecordOp {
    /// The constructor, and the fields.
    Make(usize, Vec<String>),
    Ite(String, String, String),
}

/// How deep callee contracts may refer to other contracts before calls in
/// them are treated as opaque. Stops a contract that calls its own function.
const MAX_CLAUSE_DEPTH: usize = 2;

struct Exec<'a> {
    m: &'a Module,
    ty: &'a TypeInfo,
    fn_name: String,
    /// The sorts of vectors and records that `PRELUDE` lacks and some term
    /// uses, each with its declaration, after the sorts it is made of.
    sorts: Vec<(String, String)>,
    decls: Vec<String>,
    /// Assumptions in scope: parameter ranges, path conditions, callee
    /// postconditions.
    facts: Vec<String>,
    /// Counts fresh constants. A closure body that creates none can be
    /// inlined into a `lambda`.
    fresh: usize,
    binders: usize,
    out: Vec<Obligation>,
    /// False while evaluating a callee's contract as a formula: its own
    /// well-definedness is the callee's obligation, not the caller's.
    emit: bool,
    inputs: Vec<(String, Ty)>,
    site: Site,
    clause_depth: usize,
    vec_ops: HashMap<String, VecOp>,
    record_ops: HashMap<String, RecordOp>,
    /// The constant naming each i64 vector term whose counts are defined.
    counted: HashMap<String, String>,
    /// Definitions of those constants. No branch condition guards them, so
    /// each must hold on every path, also of a term that no real vector can
    /// be: `(rest [])` has length -1 in a branch that never runs.
    defs: Vec<String>,
    perms: Vec<String>,
    /// The vector sorts whose counts some `perm?` uses, each with the sort
    /// of its elements, in the order they were first needed.
    counted_sorts: Vec<(String, String)>,
    /// How many values were over-approximated (a fresh constant standing for
    /// something the encoding does not compute). A `vacuous` VC trusts a
    /// model only when this stays 0.
    approx: usize,
    /// Assert every definition, not only those the goal needs. Leaving one
    /// out weakens the facts, which is sound for a proof but not for a model.
    all_defs: bool,
    /// The sites that need a `decreases` VC. Empty without `:decreases`.
    recursion: Vec<RecursiveSite>,
    /// The function's own measure as an SMT term, with the facts that
    /// evaluating it gave; or why it has none. The facts stay out of every
    /// other VC, because nothing checks them at run time.
    measure: Result<(String, Vec<String>), String>,
    /// See `escaping`. Empty where no VC is emitted.
    escaping: HashSet<ExprId>,
}

fn fn_parts(t: &Ty) -> (Vec<Ty>, Ty) {
    match t {
        Ty::Fn(ps, r) => (ps.clone(), (**r).clone()),
        other => unreachable!("type checker proved this is a function, got {}", other.to_sexp()),
    }
}

impl<'a> Exec<'a> {
    // ---------- sorts ----------

    /// The datatype suffix of a vector type that has an encoding. Every sort
    /// a term uses comes from here or from `sort`, so that it is declared.
    fn vs(&mut self, t: &Ty) -> Option<String> {
        let Ty::Vec(elem) = t else { return None };
        let s = vec_sort(elem)?;
        if matches!(**elem, Ty::Vec(_) | Ty::Data(_)) {
            let inner = self.sort(elem)?;
            self.declare(&s, || vec_decl(&inner));
        }
        Some(s)
    }

    fn sort(&mut self, t: &Ty) -> Option<String> {
        if let Ty::Data(r) = t {
            let s = record_sort(r);
            if !self.sorts.iter().any(|(name, _)| *name == s) {
                for t in r.field_types() {
                    self.sort(&Ty::from_type(t));
                }
                let decl = record_decl(r)?;
                self.declare(&s, || decl);
            }
            return Some(s);
        }
        self.vs(t).or_else(|| sort(t))
    }

    fn declare(&mut self, sort: &str, decl: impl FnOnce() -> String) {
        if !self.sorts.iter().any(|(name, _)| name == sort) {
            self.sorts.push((sort.to_string(), decl()));
        }
    }

    // ---------- obligations ----------

    fn script(&self, goal: &str) -> String {
        let mut s = String::from(PRELUDE);
        s.extend(self.sorts.iter().map(|(_, decl)| decl.as_str()));
        // Quantifiers over vectors keep Z3 from finding counterexamples, so
        // only `perm?` goals get the counts. Leaving definitions out is sound.
        // Without a `perm?` nothing refers to them, and they would keep Z3
        // from finding the model a `vacuous` VC needs.
        let counts = self.perms.iter().any(|p| self.all_defs || goal.contains(p.as_str()));
        if counts {
            for (vs, es) in &self.counted_sorts {
                s += &counts_decl(vs, es);
            }
        }
        for d in &self.decls {
            if counts || !d.starts_with("(declare-const |counted ") {
                s += d;
                s.push('\n');
            }
        }
        let defs = if counts { &self.defs[..] } else { &[] };
        for f in defs.iter().chain(&self.facts) {
            s += &format!("(assert {})\n", f);
        }
        s += &format!("(assert (not {}))\n", goal);
        s
    }

    fn obligation(&mut self, kind: VcKind, at: Origin, goal: Goal) {
        if self.emit {
            let inputs = self.inputs.clone();
            self.out.push(Obligation { fn_name: self.fn_name.clone(), kind, at: at.pos, expr: at.expr, site: self.site, goal, inputs });
        }
    }

    fn require(&mut self, kind: VcKind, at: Origin, goal: String) {
        if !self.emit {
            return;
        }
        let g = Goal::Script(self.script(&goal));
        self.obligation(kind, at, g);
    }

    fn require_value(&mut self, kind: VcKind, at: Origin, v: V<'a>) {
        match v {
            V::T(t) => self.require(kind, at, t),
            _ => self.obligation(kind, at, Goal::Unsupported("a value has no SMT encoding in M1".into())),
        }
    }

    // ---------- values ----------

    fn fresh_sym(&mut self, hint: &str) -> String {
        debug_assert!(!hint.contains(' '), "a hint with a space could name a binder");
        self.fresh += 1;
        // Warrant symbols cannot contain spaces, so these never collide.
        quote_sym(&format!("{} {}", hint, self.fresh))
    }

    /// A name bound by a `lambda`. It has two spaces and `fresh_sym` names
    /// one, so a binder never captures a fresh constant or quantified index:
    /// both were `|k N|` from two counters, and a slice's `lambda` captured
    /// the index of an `all?` around it.
    fn binder(&mut self) -> String {
        self.binders += 1;
        quote_sym(&format!("bound k {}", self.binders))
    }

    /// What holds of any value of type `t`. The limit on a vector's length
    /// holds because making a longer one stops the program, so only of code
    /// that runs to get here: a body. A measure never runs, and a proved
    /// clause need not.
    fn range_facts(&mut self, term: &str, t: &Ty) -> Vec<String> {
        let runs = self.site == Site::Body && self.clause_depth == 0;
        match t {
            Ty::I64 => vec![format!("(in64 {})", term)],
            Ty::Vec(e) => {
                let Some(s) = self.vs(t) else { return Vec::new() };
                let mut v = vec![format!("(<= 0 (len-{} {}))", s, term)];
                if runs {
                    v.push(format!("(<= (len-{} {}) {})", s, term, MAX_LEN));
                }
                if has_range(e) {
                    let i = self.binder();
                    let of_each = self.range_facts(&format!("(select (arr-{} {}) {})", s, term, i), e);
                    let of_each = if let [one] = &of_each[..] { one.clone() } else { format!("(and {})", of_each.join(" ")) };
                    v.push(format!(
                        "(forall (({i} Int)) (=> (and (<= 0 {i}) (< {i} (len-{s} {t}))) {of_each}))",
                        i = i,
                        s = s,
                        t = term,
                        of_each = of_each
                    ));
                }
                v
            }
            Ty::Data(r) => {
                let mut v = Vec::new();
                for (c, ctor) in r.ctors.iter().enumerate() {
                    let mut of_ctor = Vec::new();
                    for (i, (_, t)) in ctor.fields.iter().enumerate() {
                        of_ctor.extend(self.range_facts(&format!("({} {})", field_sel(r, c, i), term), &Ty::from_type(t)));
                    }
                    // The fields of another constructor have no meaning.
                    if r.is_enum && !of_ctor.is_empty() {
                        of_ctor = vec![format!("(=> {} (and {}))", is_ctor(r, c, term), of_ctor.join(" "))];
                    }
                    v.extend(of_ctor);
                }
                v
            }
            _ => Vec::new(),
        }
    }

    /// Field `i` of constructor `c` of `term`. Only meaningful where `term`
    /// was made by `c`.
    fn field(&mut self, r: &TypeDef, c: usize, i: usize, term: &str) -> String {
        let t = Ty::from_type(&r.ctors[c].fields[i].1);
        match self.record_ops.get(term).cloned() {
            Some(RecordOp::Make(k, fields)) if k == c => fields[i].clone(),
            Some(RecordOp::Ite(cond, a, b)) => {
                let (a, b) = (self.field(r, c, i, &a), self.field(r, c, i, &b));
                self.ite(cond, a, b, &t)
            }
            _ => {
                let read = format!("({} {})", field_sel(r, c, i), term);
                if is_constant(term) || self.counted.get(term).is_some_and(|n| n == term) {
                    // As good as a constant for `counts_of`.
                    self.counted.insert(read.clone(), read.clone());
                }
                read
            }
        }
    }

    fn make_record(&mut self, r: &Arc<TypeDef>, c: usize, fields: Vec<String>) -> V<'a> {
        self.sort(&Ty::Data(r.clone()));
        let term = make_record(r, c, &fields);
        self.record_ops.insert(term.clone(), RecordOp::Make(c, fields));
        V::T(term)
    }

    /// `(match of arms...)`: each arm under the assumption that its
    /// constructor made the value, the last one too, so that its VCs do not
    /// hold vacuously or fail on a value it never sees.
    fn match_(&mut self, of: &'a Expr, r: &Arc<TypeDef>, arms: &'a [Arm], t: &Ty, env: &mut Env<'a>) -> V<'a> {
        let term = match self.eval(of, env) {
            V::T(term) => Some(term),
            _ => None,
        };
        let mut vals = Vec::new();
        for (c, arm) in arms.iter().enumerate() {
            let depth = env.len();
            let cond = term.as_ref().map(|s| is_ctor(r, c, s));
            for (i, n) in &arm.binds {
                let v = match &term {
                    Some(s) => V::T(self.field(r, c, *i, s)),
                    None => self.fresh_val(&Ty::from_type(&r.ctors[c].fields[*i].1), "field"),
                };
                env.push((n.clone(), v));
            }
            let v = match (&cond, r.is_enum) {
                (Some(cond), true) => self.under(cond, |x| x.eval(&arm.body, env)),
                _ => self.eval(&arm.body, env),
            };
            env.truncate(depth);
            vals.push((cond, v));
        }
        let mut vals = vals.into_iter().rev();
        let Some((_, V::T(mut out))) = vals.next() else { return self.fresh_val(t, "match") };
        for (cond, v) in vals {
            let (Some(cond), V::T(v)) = (cond, v) else { return self.fresh_val(t, "match") };
            out = self.ite(cond, v, out, t);
        }
        V::T(out)
    }

    fn ite(&mut self, c: String, a: String, b: String, t: &Ty) -> String {
        let term = format!("(ite {} {} {})", c, a, b);
        match t {
            Ty::Vec(_) => drop(self.vec_ops.insert(term.clone(), VecOp::Ite(c, a, b))),
            Ty::Data(_) => drop(self.record_ops.insert(term.clone(), RecordOp::Ite(c, a, b))),
            _ => {}
        }
        term
    }

    /// A new unconstrained value of type `t`, known only to be in range.
    fn fresh_val(&mut self, t: &Ty, hint: &str) -> V<'a> {
        self.approx += 1;
        if let Ty::Fn(..) = t {
            return V::F(FnV::Unknown);
        }
        let Some(s) = self.sort(t) else { return V::Opaque };
        let name = self.fresh_sym(hint);
        self.decls.push(format!("(declare-const {} {})", name, s));
        let facts = self.range_facts(&name, t);
        self.facts.extend(facts);
        V::T(name)
    }

    /// A constant standing for the vector `term` of sort `s` in `cnt-S`,
    /// with its length and occurrence counts defined from how it was built.
    /// `e` is the sort of its elements. A constant names itself.
    fn counts_of(&mut self, term: &str, s: &str, e: &str) -> String {
        if let Some(n) = self.counted.get(term) {
            return n.clone();
        }
        if is_constant(term) {
            return term.to_string();
        }
        let n = self.fresh_sym("counted");
        self.decls.push(format!("(declare-const {} {})", n, s));
        // Only the length: equating `n` with a term built from lambdas makes
        // Z3 give up (unknown) on goals it otherwise proves.
        self.defs.push(format!("(= (len-{s} {}) (len-{s} {}))", n, term, s = s));
        self.counted.insert(term.to_string(), n.clone());
        let x = self.binder();
        let t = "true".to_string();
        let (guard, body) = match self.vec_ops.get(term).cloned() {
            None => {
                // Counts of a term we cannot see into are unconstrained.
                self.approx += 1;
                return n;
            }
            Some(VecOp::Concat(a, b)) => {
                let (a, b) = (self.counts_of(&a, s, e), self.counts_of(&b, s, e));
                let g = format!("(and (<= 0 (len-{s} {})) (<= 0 (len-{s} {})))", a, b, s = s);
                (g, format!("(+ (cnt-{s} {a} {x}) (cnt-{s} {b} {x}))", a = a, b = b, x = x, s = s))
            }
            Some(VecOp::Cons(h, v)) => {
                let c = self.counts_of(&v, s, e);
                (format!("(<= 0 (len-{s} {}))", c, s = s), format!("(+ (cnt-{s} {} {x}) (ite (= {x} {}) 1 0))", c, h, x = x, s = s))
            }
            Some(VecOp::Rest(v)) => {
                let c = self.counts_of(&v, s, e);
                (
                    format!("(> (len-{s} {}) 0)", c, s = s),
                    format!("(- (cnt-{s} {c} {x}) (ite (= {x} (select (arr-{s} {v}) 0)) 1 0))", c = c, v = v, x = x, s = s),
                )
            }
            Some(VecOp::Slice(v, lo, hi)) => {
                let c = self.counts_of(&v, s, e);
                let g = format!("(and (<= 0 {lo}) (<= {lo} {hi}) (<= {hi} (len-{s} {c})))", lo = lo, hi = hi, c = c, s = s);
                (g, format!("(rcnt-{} {} {} {} {})", s, c, lo, hi, x))
            }
            Some(VecOp::Lit(items)) => {
                let ones: Vec<String> = items.iter().map(|i| format!("(ite (= {} {}) 1 0)", x, i)).collect();
                (t, format!("(+ 0 {})", ones.join(" ")))
            }
            Some(VecOp::Ite(c, a, b)) => {
                let (a, b) = (self.counts_of(&a, s, e), self.counts_of(&b, s, e));
                (t, format!("(ite {} (cnt-{s} {} {x}) (cnt-{s} {} {x}))", c, a, b, x = x, s = s))
            }
        };
        self.defs.push(format!(
            "(forall (({x} {e})) (! (=> {g} (= (cnt-{s} {n} {x}) {b})) :pattern ((cnt-{s} {n} {x}))))",
            x = x,
            e = e,
            g = guard,
            n = n,
            b = body,
            s = s
        ));
        n
    }

    /// A Bool constant defined as `(perm? a b)` for vectors of type `vt`.
    /// Facts mention only the constant, so a goal that does not can leave
    /// the counts out. An element type the counts cannot compare with SMT
    /// `=` has no encoding; the type checker rejects it (M4-4).
    fn is_perm(&mut self, a: &str, b: &str, vt: &Ty) -> Option<String> {
        let Ty::Vec(elem) = vt else { return None };
        if !elem.is_countable() {
            return None;
        }
        let (s, e) = (self.vs(vt)?, self.sort(elem)?);
        if !self.counted_sorts.iter().any(|(cs, _)| *cs == s) {
            self.counted_sorts.push((s.clone(), e.clone()));
        }
        let (a, b) = (self.counts_of(a, &s, &e), self.counts_of(b, &s, &e));
        let x = self.binder();
        let p = self.fresh_sym("perm?");
        self.decls.push(format!("(declare-const {} Bool)", p));
        self.defs.push(format!(
            "(= {p} (forall (({x} {e})) (! (= (cnt-{s} {a} {x}) (cnt-{s} {b} {x})) :pattern ((cnt-{s} {a} {x})) :pattern ((cnt-{s} {b} {x})))))",
            p = p,
            x = x,
            e = e,
            a = a,
            b = b,
            s = s
        ));
        self.perms.push(p.clone());
        Some(p)
    }

    /// Runs `f` assuming `cond`. Facts `f` learns stay known afterwards,
    /// guarded by `cond`.
    fn under<T>(&mut self, cond: &str, f: impl FnOnce(&mut Self) -> T) -> T {
        let base = self.facts.len();
        self.facts.push(cond.to_string());
        let r = f(self);
        let learned: Vec<String> = self.facts.drain(base + 1..).collect();
        self.facts.truncate(base);
        if !learned.is_empty() {
            self.facts.push(format!("(=> {} (and {}))", cond, learned.join(" ")));
        }
        r
    }

    // ---------- functions ----------

    fn function(&mut self, d: &'a FnDecl) {
        self.escaping = escaping(d);
        let mut env = self.params(d);
        self.assume_requires(d, &mut env);
        self.own_measure(d, &mut env);
        self.site = Site::Body;
        if d.is_obligation() {
            // A spec obligation: nothing to prove about a body. Its clauses
            // must still be well defined for every result, each assuming the
            // ones before it, as run-time checks evaluate them in order.
            let result = self.fresh_val(&Ty::from_type(&d.ret), "result");
            env.push(("result".into(), result));
            for (index, c) in d.spec.ensures.iter().enumerate() {
                self.site = Site::Ensures(index);
                if let V::T(t) = self.eval(&c.expr, &mut env) {
                    self.facts.push(t);
                }
            }
            return;
        }
        let result = self.eval_seq(&d.body, &mut env);
        env.push(("result".into(), result));
        for (index, c) in d.spec.ensures.iter().enumerate() {
            self.site = Site::Ensures(index);
            let g = self.eval(&c.expr, &mut env);
            self.require_value(VcKind::Ensures { index }, Origin::of(&c.expr), g);
        }
    }

    /// Evaluates the function's own measure, for the `decreases` VCs, and
    /// emits the VCs of the sites where no measure can be compared.
    fn own_measure(&mut self, d: &'a FnDecl, env: &mut Env<'a>) {
        self.site = Site::Decreases;
        let Some(clause) = &d.spec.decreases else { return };
        self.measure = measure(d).and_then(|c| {
            let base = self.facts.len();
            let v = self.eval(&c.expr, env);
            let learned = self.facts.split_off(base);
            match v {
                V::T(t) => Ok((t, learned)),
                _ => Err(format!("the :decreases of {} has no SMT encoding", d.name)),
            }
        });
        if let Err(why) = self.measure.clone() {
            self.obligation(VcKind::Measure, Origin::of(&clause.expr), Goal::Unsupported(why));
        }
        let unsupported: Vec<_> =
            self.recursion.iter().filter_map(|s| Some((s.callee, Origin { pos: s.at, expr: s.expr }, s.unsupported?))).collect();
        for (callee, at, why) in unsupported {
            let kind = VcKind::Decreases { callee: self.m.fns[callee].name.clone() };
            self.obligation(kind, at, Goal::Unsupported(why.into()));
        }
    }

    /// The `decreases` VC of the call at `at`, from what is known before
    /// it: neither its requires nor its ensures are assumed yet.
    fn decreases(&mut self, callee: FnIdx, args: &[V<'a>], at: Origin) {
        if !self.emit || !self.recursion.iter().any(|s| s.expr == at.expr && s.unsupported.is_none()) {
            return;
        }
        let d = &self.m.fns[callee];
        let kind = VcKind::Decreases { callee: d.name.clone() };
        let (own, c) = match (self.measure.clone(), measure(d)) {
            (Ok(own), Ok(c)) => (own, c),
            (Err(why), _) | (_, Err(why)) => return self.obligation(kind, at, Goal::Unsupported(why)),
        };
        let base = self.facts.len();
        let mut env: Env<'a> = d.params.iter().map(|p| p.name.clone()).zip(args.iter().cloned()).collect();
        match self.clause_formula(&c.expr, &mut env) {
            V::T(next) => {
                self.facts.extend(own.1);
                self.require(kind, at, format!("(and (<= 0 {own}) (< {next} {own}))", own = own.0, next = next));
            }
            _ => self.obligation(kind, at, Goal::Unsupported(format!("the :decreases of {} has no SMT encoding", d.name))),
        }
        self.facts.truncate(base);
    }

    /// Declares the parameters, with their ranges as facts.
    fn params(&mut self, d: &FnDecl) -> Env<'a> {
        let mut env: Env<'a> = Vec::new();
        for p in &d.params {
            let t = Ty::from_type(&p.ty);
            let v = match (&t, self.sort(&t)) {
                (Ty::Fn(..), _) => V::F(FnV::Unknown),
                (_, Some(s)) => {
                    let name = quote_sym(&p.name);
                    self.decls.push(format!("(declare-const {} {})", name, s));
                    let facts = self.range_facts(&name, &t);
                    self.facts.extend(facts);
                    self.inputs.push((name.clone(), t));
                    V::T(name)
                }
                _ => V::Opaque,
            };
            env.push((p.name.clone(), v));
        }
        env
    }

    fn assume_requires(&mut self, d: &'a FnDecl, env: &mut Env<'a>) {
        for (index, c) in d.spec.requires.iter().enumerate() {
            self.site = Site::Requires(index);
            if let V::T(t) = self.eval(&c.expr, env) {
                self.facts.push(t);
            }
        }
    }

    /// Evaluates a callee's clause as a formula about the caller's values.
    fn clause_formula(&mut self, e: &'a Expr, env: &mut Env<'a>) -> V<'a> {
        let emit = self.emit;
        self.emit = false;
        self.clause_depth += 1;
        let v = self.eval(e, env);
        self.clause_depth -= 1;
        self.emit = emit;
        v
    }

    fn call_global(&mut self, i: FnIdx, args: Vec<V<'a>>, at: Origin, check_requires: bool) -> V<'a> {
        let d = &self.m.fns[i];
        let ret = Ty::from_type(&d.ret);
        if self.clause_depth > MAX_CLAUSE_DEPTH {
            return self.fresh_val(&ret, &d.name);
        }
        let mut env: Env<'a> = d.params.iter().map(|p| p.name.clone()).zip(args).collect();
        for (index, c) in d.spec.requires.iter().enumerate() {
            let g = self.clause_formula(&c.expr, &mut env);
            if check_requires {
                self.require_value(VcKind::Requires { callee: d.name.clone(), index }, at, g.clone());
            }
            if let V::T(t) = g {
                self.facts.push(t);
            }
        }
        let r = self.fresh_val(&ret, &d.name);
        env.push(("result".into(), r.clone()));
        for c in &d.spec.ensures {
            if let V::T(t) = self.clause_formula(&c.expr, &mut env) {
                self.facts.push(t);
            }
        }
        r
    }

    /// Calls a function value. `fty` is its (resolved) function type.
    fn apply(&mut self, f: V<'a>, args: Vec<V<'a>>, fty: &Ty, at: Origin) -> V<'a> {
        let (ps, ret) = fn_parts(fty);
        match f {
            V::F(FnV::Lambda(params, body, scope)) => {
                let mut env = (*scope).clone();
                env.extend(params.iter().map(|p| p.name.clone()).zip(args));
                self.eval_seq(body, &mut env)
            }
            // Requires of a function passed by value stay checked at run time.
            V::F(FnV::Global(i)) => self.call_global(i, args, at, false),
            V::F(FnV::Builtin(b)) => self.builtin(b, args, &ps, &ret, at),
            V::F(FnV::Getter(r, i)) => match &args[..] {
                [V::T(x)] => V::T(self.field(&r, 0, i, x)),
                _ => self.fresh_val(&ret, "field"),
            },
            V::F(FnV::Unknown) | V::Opaque | V::T(_) => self.fresh_val(&ret, "call"),
        }
    }

    /// Emits the VCs of a call with any arguments: the calls of an escaping
    /// lambda are unknown, and so is whether there are any, so what one
    /// would show is not known afterwards.
    fn any_call(&mut self, f: V<'a>, fty: &Ty, at: Origin) {
        let base = self.facts.len();
        let args = fn_parts(fty).0.iter().map(|t| self.fresh_val(t, "arg")).collect();
        self.apply(f, args, fty, at);
        self.facts.truncate(base);
    }

    // ---------- expressions ----------

    fn eval_seq(&mut self, es: &'a [Expr], env: &mut Env<'a>) -> V<'a> {
        let mut last = V::Opaque;
        for e in es {
            last = self.eval(e, env);
        }
        last
    }

    fn eval(&mut self, e: &'a Expr, env: &mut Env<'a>) -> V<'a> {
        let t = self.ty.of(e).clone();
        match &e.kind {
            ExprKind::Int(n) => V::T(int_lit(*n)),
            ExprKind::Bool(b) => V::T(b.to_string()),
            // A string Z3 cannot hold is some string, which proves less.
            ExprKind::Str(s) => str_lit(s).map_or_else(|| self.fresh_val(&t, "str"), V::T),
            ExprKind::Local(n) => env.iter().rev().find(|(k, _)| k == n).map(|(_, v)| v.clone()).expect("lower resolved every local"),
            ExprKind::Global(i) => V::F(FnV::Global(*i)),
            ExprKind::Builtin(b) => {
                if let (true, Some(kind)) = (self.escaping.contains(&e.id), failure_kind(*b)) {
                    let why =
                        format!("{} can fail, and the calls of a builtin used as a value are not followed; wrap it in a fn", b.name());
                    self.obligation(kind, Origin::of(e), Goal::Unsupported(why));
                }
                V::F(FnV::Builtin(*b))
            }
            ExprKind::Lambda(ps, body) => {
                let f = V::F(FnV::Lambda(ps, body, Rc::new(env.clone())));
                if self.emit && self.escaping.contains(&e.id) {
                    self.any_call(f.clone(), &t, Origin::of(e));
                }
                f
            }
            ExprKind::VecLit(items) => {
                let vals: Vec<V<'a>> = items.iter().map(|x| self.eval(x, env)).collect();
                self.vector(vals, &t)
            }
            ExprKind::If(c, th, el) => {
                let cv = self.eval(c, env);
                let V::T(ct) = cv else {
                    self.eval(th, env);
                    self.eval(el, env);
                    return self.fresh_val(&t, "if");
                };
                let tv = self.under(&ct, |x| x.eval(th, env));
                let fv = self.under(&format!("(not {})", ct), |x| x.eval(el, env));
                match (tv, fv) {
                    (V::T(a), V::T(b)) => V::T(self.ite(ct, a, b, &t)),
                    _ => self.fresh_val(&t, "if"),
                }
            }
            ExprKind::Let(binds, body) => {
                let depth = env.len();
                for (n, v) in binds {
                    let val = self.eval(v, env);
                    env.push((n.clone(), val));
                }
                let r = self.eval_seq(body, env);
                env.truncate(depth);
                r
            }
            ExprKind::Do(es) => self.eval_seq(es, env),
            ExprKind::Getter(r, i) => V::F(FnV::Getter(r.clone(), *i)),
            ExprKind::Make(r, c, values) => {
                let vals: Vec<V<'a>> = values.iter().map(|x| self.eval(x, env)).collect();
                match terms(vals) {
                    Some(fields) => self.make_record(r, *c, fields),
                    None => self.fresh_val(&t, "record"),
                }
            }
            ExprKind::With(r, base, new) => {
                let base = self.eval(base, env);
                let vals: Vec<V<'a>> = new.iter().map(|(_, x)| self.eval(x, env)).collect();
                let (V::T(base), Some(vals)) = (base, terms(vals)) else { return self.fresh_val(&t, "record") };
                let mut fields: Vec<String> = (0..r.fields().len()).map(|i| self.field(r, 0, i, &base)).collect();
                for ((i, _), v) in new.iter().zip(vals) {
                    fields[*i] = v;
                }
                self.make_record(r, 0, fields)
            }
            ExprKind::Match(of, r, arms) => self.match_(of, r, arms, &t, env),
            ExprKind::And(es) => self.junction(es, env, true),
            ExprKind::Or(es) => self.junction(es, env, false),
            ExprKind::Call(f, args) => {
                let vals: Vec<V<'a>> = args.iter().map(|a| self.eval(a, env)).collect();
                match &f.kind {
                    ExprKind::Builtin(b) => {
                        let tys: Vec<Ty> = args.iter().map(|a| self.ty.of(a).clone()).collect();
                        self.builtin(*b, vals, &tys, &t, Origin::of(e))
                    }
                    ExprKind::Global(i) => {
                        self.decreases(*i, &vals, Origin::of(e));
                        self.call_global(*i, vals, Origin::of(e), true)
                    }
                    _ => {
                        let fv = self.eval(f, env);
                        let fty = self.ty.of(f).clone();
                        self.apply(fv, vals, &fty, Origin::of(e))
                    }
                }
            }
        }
    }

    /// `and` / `or` with short-circuit: later operands are evaluated knowing
    /// the earlier ones did not decide the result.
    fn junction(&mut self, es: &'a [Expr], env: &mut Env<'a>, is_and: bool) -> V<'a> {
        let Some((first, rest)) = es.split_first() else { return V::T(is_and.to_string()) };
        let V::T(a) = self.eval(first, env) else {
            for x in rest {
                self.eval(x, env);
            }
            return self.fresh_val(&Ty::Bool, "junction");
        };
        if rest.is_empty() {
            return V::T(a);
        }
        let cond = if is_and { a.clone() } else { format!("(not {})", a) };
        let b = self.under(&cond, |x| x.junction(rest, env, is_and));
        match b {
            V::T(b) => V::T(format!("({} {} {})", if is_and { "and" } else { "or" }, a, b)),
            _ => self.fresh_val(&Ty::Bool, "junction"),
        }
    }

    fn vector(&mut self, vals: Vec<V<'a>>, t: &Ty) -> V<'a> {
        let (Some(s), Ty::Vec(elem)) = (self.vs(t), t) else { return V::Opaque };
        let mut arr = default_array(elem).expect("vec_sort implies an element sort");
        for (i, v) in vals.iter().enumerate() {
            let V::T(x) = v else { return self.fresh_val(t, "vec") };
            arr = format!("(store {} {} {})", arr, i, x);
        }
        let term = format!("(mk-{} {} {})", s, arr, vals.len());
        let items = vals.into_iter().map(|v| if let V::T(x) = v { x } else { unreachable!("checked above") }).collect();
        self.vec_ops.insert(term.clone(), VecOp::Lit(items));
        V::T(term)
    }

    fn builtin(&mut self, b: Builtin, args: Vec<V<'a>>, tys: &[Ty], ret: &Ty, at: Origin) -> V<'a> {
        use Builtin as B;
        match b {
            B::Map | B::Filter | B::Fold | B::All => return self.higher_order(b, args, tys, ret, at),
            B::Vec => return self.vector(args, ret),
            B::Print => return V::T("true".into()),
            _ => {}
        }
        let mut ts = Vec::with_capacity(args.len());
        for a in args {
            let V::T(x) = a else {
                // The operation can still fail at run time: its obligation
                // stays, unprovable, rather than vanishing.
                if let Some(kind) = failure_kind(b) {
                    self.obligation(kind, at, Goal::Unsupported(format!("an argument of {} has no SMT encoding", b.name())));
                }
                return self.fresh_val(ret, b.name());
            };
            ts.push(x);
        }
        if b == B::IsPerm {
            return match self.is_perm(&ts[0], &ts[1], &tys[0]) {
                Some(p) => V::T(p),
                None => self.fresh_val(ret, b.name()),
            };
        }
        let first = tys.first().and_then(|t| self.vs(t));
        let sfx = || first.as_deref().expect("type checker proved a vector of an encodable element");
        let t = |i: usize| ts[i].as_str();
        let term = match b {
            B::Add | B::Mul | B::Sub => {
                let op = match b {
                    B::Add => "+",
                    B::Mul => "*",
                    _ => "-",
                };
                match ts.len() {
                    0 => (if b == B::Mul { "1" } else { "0" }).to_string(),
                    1 if b == B::Sub => {
                        let r = format!("(- {})", t(0));
                        self.require(VcKind::Overflow, at, format!("(in64 {})", r));
                        r
                    }
                    1 => ts[0].clone(),
                    n => {
                        let prefixes: Vec<String> = (2..=n).map(|k| format!("(in64 ({} {}))", op, ts[..k].join(" "))).collect();
                        self.require(VcKind::Overflow, at, format!("(and {})", prefixes.join(" ")));
                        format!("({} {})", op, ts.join(" "))
                    }
                }
            }
            B::Div | B::Mod => {
                self.require(VcKind::DivZero, at, format!("(not (= {} 0))", t(1)));
                self.require(VcKind::Overflow, at, format!("(not (and (= {} {}) (= {} (- 1))))", t(0), I64_MIN, t(1)));
                format!("({} {} {})", if b == B::Div { "tdiv" } else { "mod" }, t(0), t(1))
            }
            B::Eq => format!("({} {} {})", eq_fn(&tys[0]).expect("the type checker rejects functions"), t(0), t(1)),
            B::Lt => format!("(< {} {})", t(0), t(1)),
            B::Le => format!("(<= {} {})", t(0), t(1)),
            B::Gt => format!("(> {} {})", t(0), t(1)),
            B::Ge => format!("(>= {} {})", t(0), t(1)),
            B::Not => format!("(not {})", t(0)),
            B::Len => format!("(len-{} {})", sfx(), t(0)),
            B::IsEmpty => format!("(= (len-{} {}) 0)", sfx(), t(0)),
            B::IsSorted => format!("(sorted-VI {})", t(0)),
            B::Get => {
                let s = sfx();
                self.require(VcKind::Bounds, at, format!("(and (<= 0 {i}) (< {i} (len-{s} {v})))", i = t(1), s = s, v = t(0)));
                format!("(select (arr-{} {}) {})", s, t(0), t(1))
            }
            B::Slice => {
                let s = sfx();
                let (v, lo, hi) = (t(0), t(1), t(2));
                self.require(
                    VcKind::Bounds,
                    at,
                    format!("(and (<= 0 {lo}) (<= {lo} {hi}) (<= {hi} (len-{s} {v})))", lo = lo, hi = hi, s = s, v = v),
                );
                let k = self.binder();
                format!(
                    "(mk-{s} (lambda (({k} Int)) (select (arr-{s} {v}) (+ {k} {lo}))) (- {hi} {lo}))",
                    s = s,
                    k = k,
                    v = v,
                    lo = lo,
                    hi = hi
                )
            }
            B::Rest => {
                let s = sfx();
                self.require(VcKind::Bounds, at, format!("(> (len-{} {}) 0)", s, t(0)));
                let k = self.binder();
                format!("(mk-{s} (lambda (({k} Int)) (select (arr-{s} {v}) (+ {k} 1))) (- (len-{s} {v}) 1))", s = s, k = k, v = t(0))
            }
            B::Concat => {
                let s = sfx();
                let k = self.binder();
                format!(
                    "(mk-{s} (lambda (({k} Int)) (ite (< {k} (len-{s} {a})) (select (arr-{s} {a}) {k}) (select (arr-{s} {b}) (- {k} (len-{s} {a}))))) (+ (len-{s} {a}) (len-{s} {b})))",
                    s = s,
                    k = k,
                    a = t(0),
                    b = t(1)
                )
            }
            B::Cons => {
                let s = self.vs(&tys[1]).expect("type checker proved a vector");
                let k = self.binder();
                format!(
                    "(mk-{s} (lambda (({k} Int)) (ite (= {k} 0) {x} (select (arr-{s} {v}) (- {k} 1)))) (+ (len-{s} {v}) 1))",
                    s = s,
                    k = k,
                    x = t(0),
                    v = t(1)
                )
            }
            B::Range => {
                self.require(VcKind::Bounds, at, format!("(>= {} 0)", t(0)));
                let k = self.binder();
                format!("(mk-VI (lambda (({k} Int)) {k}) {n})", k = k, n = t(0))
            }
            B::Map | B::Filter | B::Fold | B::All | B::Vec | B::Print | B::IsPerm => unreachable!("handled above"),
        };
        let op = match b {
            B::Concat => Some(VecOp::Concat(ts[0].clone(), ts[1].clone())),
            B::Cons => Some(VecOp::Cons(ts[0].clone(), ts[1].clone())),
            B::Rest => Some(VecOp::Rest(ts[0].clone())),
            B::Slice => Some(VecOp::Slice(ts[0].clone(), ts[1].clone(), ts[2].clone())),
            _ => None,
        };
        if let Some(op) = op {
            self.vec_ops.insert(term.clone(), op);
        }
        V::T(term)
    }

    /// `(all? f v)` as a quantifier over `k`. When `v` is a `rest` or `slice`
    /// of another vector (also of one of those), the quantifier ranges
    /// over the indices of that vector instead, with the same meaning:
    /// `v[k]` is `base[k + off]` for every `k`. Z3 cannot match a fact about
    /// `base[k + off]` with a goal about `base[j]`, so a fact about the
    /// halves of a vector told it nothing about the whole one.
    fn all_over_base(&self, v: &str, s: &str, k: &str, elem: &str, body: &str, in_bounds: &str) -> String {
        let mut base = v.to_string();
        let mut offs = Vec::new();
        while let Some(op) = self.vec_ops.get(&base) {
            match op {
                VecOp::Rest(b) => {
                    offs.push("1".to_string());
                    base = b.clone();
                }
                VecOp::Slice(b, lo, _) => {
                    offs.push(lo.clone());
                    base = b.clone();
                }
                _ => break,
            }
        }
        // `k` must reach the body only through the element, or the
        // substitution below would change what the body means.
        if offs.is_empty() || body.replace(elem, "").contains(k) {
            return format!("(forall (({k} Int)) (=> {bounds} {body}))", k = k, bounds = in_bounds, body = body);
        }
        let off = if offs.len() == 1 { offs.remove(0) } else { format!("(+ {})", offs.join(" ")) };
        let body = body.replace(elem, &format!("(select (arr-{} {}) {})", s, base, k));
        format!(
            "(forall (({k} Int)) (=> (and (<= {off} {k}) (< {k} (+ {off} (len-{s} {v})))) {body}))",
            k = k,
            off = off,
            s = s,
            v = v,
            body = body
        )
    }

    /// `map` / `filter` / `fold` / `all?`. The function argument is applied
    /// to an arbitrary in-bounds element `k`, so obligations inside it hold
    /// for every element. A body that needs no fresh constants (no calls,
    /// no approximations) is inlined as a `lambda` or `forall` over `k`.
    fn higher_order(&mut self, b: Builtin, mut args: Vec<V<'a>>, tys: &[Ty], ret: &Ty, at: Origin) -> V<'a> {
        let vec_ty = tys.last().expect("arity checked").clone();
        let xs = args.pop().expect("arity checked");
        let (V::T(v), Some(s)) = (xs, self.vs(&vec_ty)) else {
            // No encoding for the vector: apply the function to an arbitrary
            // element (and accumulator), so obligations in it still hold for
            // every element.
            let f = args.remove(0);
            let Ty::Vec(elem_ty) = &vec_ty else { unreachable!("type checker proved a vector") };
            let elem = self.fresh_val(elem_ty, "elem");
            let call_args = if b == Builtin::Fold { vec![self.fresh_val(ret, "acc"), elem] } else { vec![elem] };
            // If there is one: nothing calls the function for an empty vector.
            let some = self.fresh_sym("nonempty");
            self.decls.push(format!("(declare-const {} Bool)", some));
            self.under(&some, |x| x.apply(f, call_args, &tys[0], at));
            return self.fresh_val(ret, b.name());
        };
        let f = args.remove(0);
        let k = self.fresh_sym("k");
        self.decls.push(format!("(declare-const {} Int)", k));
        let elem_term = format!("(select (arr-{} {}) {})", s, v, k);
        let elem = V::T(elem_term.clone());
        let in_bounds = format!("(and (<= 0 {k}) (< {k} (len-{s} {v})))", k = k, s = s, v = v);
        let before = self.fresh;
        let out = match b {
            B::Fold => {
                let acc = self.fresh_val(ret, "acc");
                self.under(&in_bounds, |x| x.apply(f, vec![acc, elem], &tys[0], at))
            }
            _ => self.under(&in_bounds, |x| x.apply(f, vec![elem], &tys[0], at)),
        };
        let inlinable = self.fresh == before;
        use Builtin as B;
        let ret_sort = self.vs(ret);
        match (b, out, &ret_sort) {
            (B::Map, V::T(body), Some(rs)) if inlinable => {
                V::T(format!("(mk-{rs} (lambda (({k} Int)) {body}) (len-{s} {v}))", rs = rs, k = k, body = body, s = s, v = v))
            }
            (B::All, V::T(body), _) if inlinable => V::T(self.all_over_base(&v, &s, &k, &elem_term, &body, &in_bounds)),
            _ => {
                let r = self.fresh_val(ret, b.name());
                // `fold` returns whatever its function builds, so its length
                // is unrelated to the input's.
                let rel = match b {
                    B::Map => Some("="),
                    B::Filter => Some("<="),
                    _ => None,
                };
                if let (V::T(r), Some(rs), Some(rel)) = (&r, &ret_sort, rel) {
                    self.facts.push(format!("({} (len-{} {}) (len-{} {}))", rel, rs, r, s, v));
                }
                r
            }
        }
    }
}

/// Whether `range_facts` says anything of the elements of a vector of `t`.
fn has_range(t: &Ty) -> bool {
    match t {
        Ty::I64 | Ty::Vec(_) => true,
        Ty::Data(r) => r.field_types().any(|t| has_range(&Ty::from_type(t))),
        _ => false,
    }
}

fn is_constant(term: &str) -> bool {
    term.starts_with('|') && term.ends_with('|') && term.matches('|').count() == 2
}

/// The terms of `vals`, if all have an encoding.
fn terms(vals: Vec<V<'_>>) -> Option<Vec<String>> {
    vals.into_iter().map(|v| if let V::T(x) = v { Some(x) } else { None }).collect()
}

/// The obligation a builtin raises when it can fail at run time.
fn failure_kind(b: Builtin) -> Option<VcKind> {
    use Builtin as B;
    match b {
        B::Add | B::Sub | B::Mul => Some(VcKind::Overflow),
        B::Div | B::Mod => Some(VcKind::DivZero),
        B::Get | B::Slice | B::Rest | B::Range => Some(VcKind::Bounds),
        _ => None,
    }
}

/// `(xs [4000000000] n 3)` from a solver model.
pub fn counterexample_sexp(model: &[(String, String)]) -> String {
    let parts: Vec<String> = model.iter().map(|(k, v)| format!("{} {}", k, v)).collect();
    format!("({})", parts.join(" "))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::lower;
    use crate::sexp::parse_all_spanned;
    use crate::solver::{Outcome, Solver, Z3};

    fn obligations(src: &str) -> Vec<Obligation> {
        let (f, s) = parse_all_spanned(src).unwrap();
        let m = lower(&f, &s).unwrap();
        let ty = crate::types::check(&m).unwrap_or_else(|e| panic!("{:?}", e));
        generate(&m, &ty)
    }

    /// `(fn kind outcome)` per obligation, in source order.
    fn verdicts(src: &str) -> Option<Vec<(String, String, String)>> {
        let z = Z3::find_for_test(5000)?;
        Some(
            obligations(src)
                .into_iter()
                .map(|o| {
                    let r = match &o.goal {
                        Goal::Unsupported(_) => "unsupported".to_string(),
                        Goal::Script(s) => match z.check(s, &o.inputs).unwrap() {
                            Outcome::Proved => "proved".into(),
                            Outcome::Failed { model } => format!("failed {}", counterexample_sexp(&model)),
                            Outcome::Unknown { reason } => format!("unknown {}", reason),
                        },
                    };
                    (o.fn_name, o.kind.to_sexp(), r)
                })
                .collect(),
        )
    }

    fn assert_all(src: &str, want: &str) {
        let Some(v) = verdicts(src) else { return };
        for (f, k, r) in &v {
            assert!(r.starts_with(want), "{} {} -> {}\nall: {:?}", f, k, r, v);
        }
    }

    #[test]
    fn arithmetic_obligations_are_generated_per_operation() {
        let kinds: Vec<String> =
            obligations("(defn f [a : i64 b : i64] -> i64 (+ (* a b) (/ a b)))").iter().map(|o| o.kind.to_sexp()).collect();
        assert_eq!(kinds, ["overflow", "div-zero", "overflow", "overflow"]);
    }

    #[test]
    fn unguarded_arithmetic_fails_with_a_counterexample() {
        let Some(v) = verdicts("(defn f [a : i64] -> i64 (+ a 1))") else { return };
        assert_eq!(v, [("f".into(), "overflow".into(), "failed (a 9223372036854775807)".into())]);
    }

    #[test]
    fn guards_from_requires_and_branches_discharge_obligations() {
        assert_all("(defn f [a : i64 b : i64] -> i64 (:requires (< a 1000) (> a 0)) (if (= b 0) 0 (/ (+ a 1) b)))", "proved");
        assert_all("(defn f [xs : (Vec i64)] -> i64 (if (empty? xs) 0 (get xs 0)))", "proved");
        assert_all("(defn f [xs : (Vec i64)] -> Bool (or (empty? xs) (> (get xs 0) 0)))", "proved");
    }

    #[test]
    fn bounds_failures_are_reported() {
        let Some(v) = verdicts("(defn f [xs : (Vec i64)] -> i64 (get xs 1))") else { return };
        assert_eq!(v.len(), 1);
        assert!(v[0].2.starts_with("failed (xs ["), "{:?}", v);
    }

    #[test]
    fn closure_bodies_are_checked_for_every_element() {
        let Some(v) = verdicts("(defn f [xs : (Vec i64)] -> (Vec i64) (map (fn [x] (* x x)) xs))") else { return };
        assert_eq!(v.len(), 1);
        assert!(v[0].2.starts_with("failed (xs ["), "{:?}", v);
        assert_all(
            "(defn f [xs : (Vec i64)] -> (Vec i64) (:requires (all? (fn [x] (and (< x 1000) (> x -1000))) xs)) (map (fn [x] (* x x)) xs))",
            "proved",
        );
    }

    #[test]
    fn a_failing_operation_on_a_value_with_no_encoding_still_has_an_obligation() {
        // A vector of functions has no SMT encoding. The `get` can still fail
        // at run time, so it must not vanish from the VCs.
        let Some(v) = verdicts("(defn f [gs : (Vec (Fn [i64] i64))] -> i64 ((get gs 5) 1))") else { return };
        assert!(v.iter().any(|(_, k, r)| k == "bounds" && r == "unsupported"), "{:?}", v);
        let Some(v) = verdicts("(defn f [gs : (Vec (Fn [i64] i64)) n : i64] -> (Vec i64) (map (fn [g] (/ 1 n)) gs))") else { return };
        assert!(v.iter().any(|(_, k, r)| k == "div-zero" && r.starts_with("failed")), "{:?}", v);
    }

    #[test]
    fn nested_vectors_are_encoded() {
        assert_all(
            "(defn f [xs : (Vec (Vec i64))] -> i64 (:requires (> (len xs) 0)) (:ensures (= result (len xs))) (len xs))
             (defn at [xs : (Vec (Vec (Vec Str))) i : i64] -> i64 (:requires (<= 0 i) (< i (len xs))) (:ensures (>= result 0))
               (len (get xs i)))
             (defn firsts [xs : (Vec (Vec i64))] -> (Vec i64) (:requires (all? (fn [x] (> (len x) 0)) xs))
               (:ensures (= (len result) (len xs))) (map (fn [x] (get x 0)) xs))
             (defn halves [xs : (Vec (Vec i64)) n : i64] -> Bool (:ensures result)
               (:requires (all? (fn [x] (< (len x) n)) (slice xs 0 (/ (len xs) 2)))
                          (all? (fn [x] (< (len x) n)) (slice xs (/ (len xs) 2) (len xs))))
               (all? (fn [x] (< (len x) n)) xs))
             (defn strs [xs : (Vec Str) s : Str] -> Bool (:ensures result)
               (:requires (all? (fn [x] (= x s)) (slice xs 0 (/ (len xs) 2)))
                          (all? (fn [x] (= x s)) (slice xs (/ (len xs) 2) (len xs))))
               (all? (fn [x] (= x s)) xs))
             (defn same [] -> Bool (:ensures result) (= [(slice [1 2 3] 0 2) []] [[1 2] (rest [7])]))",
            "proved",
        );
    }

    #[test]
    fn elements_outside_a_nested_vector_do_not_tell_it_apart() {
        // At run time these are equal. The arrays differ past the end.
        let Some(v) = verdicts("(defn f [] -> Bool (:ensures result) (not (= [(slice [1 2 3] 0 2)] [[1 2]])))") else { return };
        let ens = v.iter().find(|(_, k, _)| k == "ensures :clause 0").expect("an ensures VC");
        assert_ne!(ens.2, "proved");
    }

    #[test]
    fn a_counterexample_shows_nested_vectors() {
        let Some(v) = verdicts("(defn f [xs : (Vec (Vec i64))] -> Bool (:requires (= xs [[1 2] [] [3]])) (:ensures result) false)") else {
            return;
        };
        assert_eq!(v, [("f".into(), "ensures :clause 0".into(), "failed (xs [[1 2] [] [3]])".into())]);
    }

    #[test]
    fn records_are_encoded() {
        let decls = "(record Order [id : i64 qty : i64 tags : (Vec Str)])
             (record Box [top : Order rest : (Vec Order)])
             (record Bag [items : (Vec i64) n : i64])";
        for src in [
            "(defn clear [o : Order] -> Order (:ensures (= (Order.qty result) 0) (= (Order.tags result) (Order.tags o)) (= result (Order.with o :qty 0)))
               (Order.with o :qty 0))",
            "(defn make [n : i64] -> Order (:ensures (= (Order.id result) n) (= result (Order :id n :qty 1 :tags [\"a\"]))) (Order :id n :qty 1 :tags [\"a\"]))",
            "(defn copy [o : Order] -> Order (:ensures (= result o)) (Order :id (Order.id o) :qty (Order.qty o) :tags (Order.tags o)))",
            // Equal at run time, though the arrays differ past the end.
            "(defn same [o : Order] -> Bool (:ensures result) (= (Order.with o :tags (slice [\"a\" \"b\"] 0 1)) (Order.with o :tags [\"a\"])))",
            "(defn deep [b : Box] -> Bool (:ensures result) (= (Box.with b :rest (rest (cons (Box.top b) (Box.rest b)))) b))",
            "(defn push [o : Order os : (Vec Order)] -> (Vec Order) (:requires (all? (fn [x] (>= (Order.qty x) 0)) (cons o os)))
               (:ensures (all? (fn [x] (>= (Order.qty x) 0)) result)) (cons o os))",
            "(defn halves [os : (Vec Order)] -> Bool (:ensures result)
               (:requires (all? (fn [x] (>= (Order.qty x) 0)) (slice os 0 (/ (len os) 2)))
                          (all? (fn [x] (>= (Order.qty x) 0)) (slice os (/ (len os) 2) (len os))))
               (all? (fn [x] (>= (Order.qty x) 0)) os))",
            "(defn ids [os : (Vec Order)] -> (Vec i64) (:requires (sorted? (map Order.id os))) (:ensures (sorted? result) (= (len result) (len os))) (map Order.id os))",
            // Every field is in the range of its type.
            "(defn pred [b : Box] -> i64 (:requires (> (Order.qty (Box.top b)) 0)) (- (Order.qty (Box.top b)) 1))",
            "(defn first [b : Box] -> i64 (:requires (not (empty? (Box.rest b)))) (mod (Order.id (get (Box.rest b) 0)) 7))",
            // The vector in a field keeps how it was made, also through an `if`.
            "(defn rot [b : Bag] -> Bag (:ensures (perm? (Bag.items result) (Bag.items b)))
               (if (empty? (Bag.items b)) b (Bag.with b :items (concat (rest (Bag.items b)) [(get (Bag.items b) 0)]))))",
            "(defn held [xs : (Vec i64) c : Bool] -> (Vec i64) (:ensures (perm? result xs))
               (Bag.items (if c (Bag :items (concat xs []) :n 0) (Bag :items xs :n 1))))",
        ] {
            assert_all(&format!("{} {}", decls, src), "proved");
        }
    }

    #[test]
    fn wrong_claims_about_records_are_not_proved() {
        let decls = "(record Order [id : i64 qty : i64 tags : (Vec Str)]) (record Bag [items : (Vec i64) n : i64])";
        for claim in [
            // False at run time. `=` of SMT-LIB would tell the arrays apart.
            "(not (= (Order.with o :tags (slice [\"a\" \"b\"] 0 1)) (Order.with o :tags [\"a\"])))",
            "(not (= [(Order.with o :tags (slice [\"a\" \"b\"] 0 1))] [(Order.with o :tags [\"a\"])]))",
            "(= (Order.with o :id 1) o)",
            "(= (Order.id o) (Order.qty o))",
            "(= (Order.id (Order.with o :id 1)) (Order.id o))",
            "(perm? (Bag.items b) (Bag.items (Bag.with b :items (cons 1 (Bag.items b)))))",
            "(>= (Order.id (Order.with o :qty 5)) 0)",
        ] {
            let src = format!("{} (defn f [o : Order b : Bag] -> Bool (:ensures result) {})", decls, claim);
            let Some(v) = verdicts(&src) else { return };
            let ens = v.iter().find(|(_, k, _)| k == "ensures :clause 0").expect("an ensures VC");
            assert!(!ens.2.starts_with("proved") && !ens.2.contains("rejected"), "{}: {:?}", claim, v);
        }
    }

    const ENUMS: &str = "(enum Acct (Open [balance : i64]) (Closed []))
        (enum Cmd (Deposit [amount : i64]) (Withdraw [amount : i64]) (Close []))
        (enum Tag (Ints [v : (Vec i64)]) (Name [s : Str]))
        (enum Span (Range [lo : i64 hi : i64]) (Empty []))
        (record Box [a : Acct n : i64])
        (defn ok? [s : Acct] -> Bool
          (:ensures (= result (match s (Acct.Open [:balance b] (>= b 0)) (Acct.Closed [] true))))
          (match s (Acct.Open [:balance b] (>= b 0)) (Acct.Closed [] true)))";

    #[test]
    fn enums_and_matches_are_encoded() {
        for src in [
            // The balance stays at zero or above (§5.5 of M4_DESIGN).
            "(defn step [s : Acct c : Cmd] -> Acct (:requires (ok? s)) (:ensures (ok? result))
               (match s
                 (Acct.Open [:balance b]
                   (match c
                     (Cmd.Deposit [:amount a] (if (and (>= a 0) (<= a 1000) (<= b 1000000)) (Acct.Open :balance (+ b a)) s))
                     (Cmd.Withdraw [:amount a] (if (and (>= a 0) (<= a b)) (Acct.Open :balance (- b a)) s))
                     (Cmd.Close [] (Acct.Closed))))
                 (Acct.Closed [] s)))",
            // Each arm knows which constructor made the value.
            "(defn f [s : Acct] -> Bool (:ensures result) (match s (Acct.Open [] (not (= s (Acct.Closed)))) (Acct.Closed [] (= s (Acct.Closed)))))",
            "(defn f [n : i64] -> i64 (:ensures (= result n)) (match (Acct.Open :balance n) (Acct.Open [:balance b] b) (Acct.Closed [] 0)))",
            "(defn f [s : Acct] -> Bool (:ensures result) (= s s))",
            // Each name an arm binds is its own field, also beside another of
            // the same type.
            "(defn f [a : i64 b : i64] -> Bool (:ensures result)
               (match (Span.Range :lo a :hi b) (Span.Range [:lo x :hi y] (and (= x a) (= y b))) (Span.Empty [] false)))",
            "(defn f [s : Span] -> i64 (:requires (match s (Span.Range [:lo x :hi y] (< x y)) (Span.Empty [] true))) (:ensures (= result 1))
               (match s (Span.Range [:lo x :hi y] (if (< x y) 1 0)) (Span.Empty [] 1)))",
            "(defn f [n : i64] -> Bool (:ensures result) (not (= (Acct.Open :balance n) (Acct.Closed))))",
            // A field of an enum is in the range of its type.
            "(defn f [s : Acct] -> i64 (match s (Acct.Open [:balance b] (if (> b 0) (- b 1) 0)) (Acct.Closed [] 0)))",
            // Equal at run time, though the arrays differ past the end.
            "(defn f [] -> Bool (:ensures result) (= (Tag.Ints :v (slice [1 2] 0 1)) (Tag.Ints :v [1])))",
            "(defn f [t : Tag] -> i64 (:ensures (>= result 0))
               (match t (Tag.Ints [:v v] (if (empty? v) 0 (len (rest v)))) (Tag.Name [:s s] 0)))",
            // A record matched, inside another.
            "(defn f [x : Box] -> Bool (:requires (ok? (Box.a x))) (:ensures result) (match x (Box [:a a] (ok? a))))",
            // A call of `ok?` inside the `fn` of `all?` would not be followed,
            // with i64 too (M4_DESIGN §11), so the match is written out.
            "(defn f [xs : (Vec Acct)] -> Bool
               (:requires (all? (fn [s] (match s (Acct.Open [:balance b] (>= b 0)) (Acct.Closed [] true))) xs) (not (empty? xs)))
               (:ensures result) (ok? (get xs 0)))",
            // The arm that cannot run proves nothing false and fails nothing.
            "(defn f [n : i64] -> i64 (:ensures (= result 1)) (match (Acct.Closed) (Acct.Open [] (/ 1 0)) (Acct.Closed [] 1)))",
        ] {
            assert_all(&format!("{} {}", ENUMS, src), "proved");
        }
    }

    #[test]
    fn wrong_claims_about_enums_are_not_proved() {
        for claim in [
            "(not (= (Tag.Ints :v (slice [1 2] 0 1)) (Tag.Ints :v [1])))",
            "(= s (Acct.Closed))",
            "(match s (Acct.Open [:balance b] (>= b 0)) (Acct.Closed [] true))",
            "(match s (Acct.Open [] false) (Acct.Closed [] true))",
            "(match s (Acct.Open [] true) (Acct.Closed [] false))",
            "(match c (Cmd.Deposit [:amount a] (= a 0)) (Cmd.Withdraw [] true) (Cmd.Close [] true))",
            "(match c (Cmd.Deposit [] true) (Cmd.Withdraw [:amount a] (>= a 0)) (Cmd.Close [] true))",
            "(= (Tag.Name :s \"a\") (Tag.Name :s \"b\"))",
            "(= (Cmd.Deposit :amount 1) (Cmd.Withdraw :amount 1))",
        ] {
            let src = format!("{} (defn f [s : Acct c : Cmd] -> Bool (:ensures result) {})", ENUMS, claim);
            let Some(v) = verdicts(&src) else { return };
            let ens = v.iter().find(|(f, k, _)| f == "f" && k == "ensures :clause 0").expect("an ensures VC");
            assert!(!ens.2.starts_with("proved") && !ens.2.contains("rejected"), "{}: {:?}", claim, v);
        }
        // Without its check of the balance, `step` is wrong, and the
        // counterexample is a program's own text.
        let src = format!(
            "{} (defn step [s : Acct c : Cmd] -> Acct (:requires (ok? s)) (:ensures (ok? result))
               (match s (Acct.Open [:balance b] (match c (Cmd.Deposit [] s) (Cmd.Withdraw [:amount a] (Acct.Open :balance (- b (if (> a 0) a 0)))) (Cmd.Close [] s)))
                        (Acct.Closed [] s)))",
            ENUMS
        );
        let Some(v) = verdicts(&src) else { return };
        let ens = v.iter().find(|(f, k, _)| f == "step" && k == "ensures :clause 0").expect("an ensures VC");
        assert!(ens.2.starts_with("failed (s (Acct.Open :balance ") && ens.2.contains(" c (Cmd.Withdraw :amount "), "{:?}", v);
    }

    #[test]
    fn a_counterexample_shows_enums() {
        let src = format!(
            "{} (defn f [x : Box t : Tag] -> Bool (:requires (= x (Box :a (Acct.Closed) :n 2)) (= t (Tag.Ints :v [3]))) (:ensures result) false)",
            ENUMS
        );
        let Some(v) = verdicts(&src) else { return };
        let want = "failed (x (Box :a (Acct.Closed) :n 2) t (Tag.Ints :v [3]))";
        assert_eq!(
            v.iter().filter(|(f, ..)| f == "f").cloned().collect::<Vec<_>>(),
            [("f".into(), "ensures :clause 0".into(), want.into())]
        );
    }

    #[test]
    fn a_counterexample_shows_records() {
        let src = "(record Order [id : i64 tags : (Vec Str)]) (record Box [top : Order rest : (Vec Order)])
            (defn f [b : Box] -> Bool (:requires (= b (Box :top (Order :id -3 :tags [\"a\"]) :rest [(Order :id 1 :tags [])]))) (:ensures result) false)";
        let Some(v) = verdicts(src) else { return };
        let want = "failed (b (Box :top (Order :id -3 :tags [\"a\"]) :rest [(Order :id 1 :tags [])]))";
        assert_eq!(v, [("f".into(), "ensures :clause 0".into(), want.into())]);
    }

    #[test]
    fn a_script_declares_only_the_sorts_it_uses() {
        let nested = |src: &str| {
            let obs = obligations(src);
            let Goal::Script(s) = &obs[0].goal else { panic!("{:?}", obs) };
            s.lines().filter_map(|l| l.strip_prefix("(declare-datatype VV")).map(|l| l[..2].to_string()).collect::<Vec<_>>()
        };
        assert!(nested("(defn f [a : i64 xs : (Vec Str)] -> i64 (+ a 1))").is_empty());
        assert_eq!(nested("(defn f [a : i64 xs : (Vec (Vec (Vec Bool)))] -> i64 (+ a 1))"), ["B ", "VB"]);
        let decls = "(record A [bs : (Vec B)]) (record B [n : i64])";
        let records = |src: &str| {
            let obs = obligations(&format!("{} {}", decls, src));
            let Goal::Script(s) = &obs[0].goal else { panic!("{:?}", obs) };
            s.lines()
                .filter_map(|l| l.strip_prefix("(declare-datatype "))
                .skip(3)
                .map(|l| l.split(' ').next().unwrap().to_string())
                .collect::<Vec<_>>()
        };
        assert_eq!(records("(defn f [a : i64] -> i64 (+ a 1))"), Vec::<String>::new());
        assert_eq!(records("(defn f [a : i64 r : A] -> i64 (+ a 1))"), ["R%.B", "VR%.B", "R%.A"]);
    }

    #[test]
    fn a_function_value_that_escapes_is_checked_for_any_call() {
        let app = "(defn app [g : (Fn [i64] i64) x : i64] -> i64 (g x))";
        let bad = "(fn [y : i64] (mod 1 y))";
        let has_div = |src: &str, want: &str| {
            let Some(v) = verdicts(&format!("{} {}", app, src)) else { return };
            let div: Vec<_> = v.iter().filter(|x| x.1 == "div-zero").map(|x| x.2.as_str()).collect();
            assert!(!div.is_empty() && div.iter().any(|r| r.starts_with(want)), "{}: {:?}", src, v);
            assert!(want != "proved" || div.iter().all(|r| *r == "proved"), "{}: {:?}", src, v);
        };
        for body in [
            "(app BAD x)",
            "(let [g BAD] (app g x))",
            "(let [g BAD] (do (g 1) (app g x)))",
            "(let [g BAD] (do (app g x) (let [g (fn [y : i64] y)] (g x))))",
            "((if (> x 0) BAD (fn [y : i64] y)) x)",
            "((let [g BAD] g) x)",
            "(app (let [g BAD] g) x)",
            "(app (let [a 1] BAD) x)",
            "(let [g BAD] (do ((fn [g : i64] g) 1) (app g x)))",
            "(let [g BAD] (do (let [g 1] g) (app g x)))",
            "(let [g BAD h g] (app h x))",
            "(do [BAD] x)",
            "(app (fn [z : i64] (app BAD z)) x)",
        ] {
            has_div(&format!("(defn f [x : i64] -> i64 {})", body.replace("BAD", bad)), "failed");
        }
        has_div(&format!("(defn f [] -> (Fn [i64] i64) {})", bad), "failed");
        has_div(&format!("(defn f [x : i64] -> i64 (:ensures (= (app {} x) 0)) 0)", bad), "failed");
        // A call in an escaping lambda that would never return shows nothing.
        let never = "(defn never [y : i64] -> i64 (:ensures false) (never y))";
        has_div(&format!("{} (defn f [x : i64] -> i64 (do (app (fn [y : i64] (never y)) x) (mod 1 x)))", never), "failed");
        for (ps, body) in [("", "(app2 mod x 0)"), ("", "(let [g mod] (app2 g x 0))")] {
            let app2 = format!("(defn app2 [g : (Fn [i64 i64] i64) a : i64 b : i64] -> i64 (g a b)) {}", ps);
            has_div(&format!("{} (defn f [x : i64] -> i64 {})", app2, body), "unsupported");
        }
        // What is known of the captured values still holds, and a function
        // that is only called is checked with the arguments of its calls.
        has_div("(defn f [x : i64] -> i64 (if (> x 0) (app (fn [y : i64] (mod y x)) x) x))", "proved");
        has_div(&format!("(defn f [] -> i64 (let [g {}] (do (map g [3]) (g 3))))", bad), "proved");
        has_div("(defn f [] -> i64 (let [g mod] (g 5 3)))", "proved");
    }

    #[test]
    fn fold_says_nothing_about_the_length_of_its_result() {
        // Folding an empty vector returns the initial value, here of length 1.
        let src = "(defn f [] -> Bool (or (= (len (fold (fn [acc x] acc) [1] (range 0))) 0) (= 1 (/ 1 0))))";
        let Some(v) = verdicts(src) else { return };
        let div = v.iter().find(|(_, k, _)| k == "div-zero").expect("a div-zero VC");
        assert!(div.2.starts_with("failed"), "{:?}", v);
    }

    #[test]
    fn facts_about_a_measure_stay_in_its_own_vcs() {
        let src = "(defn f [x : i64] -> i64 (:ensures (> result 5)) (:decreases (fold (fn [a b] a) x [1]))
                     (if (<= x 0) 0 (+ 1 (f (- x 1)))))";
        let asserts_fold = |o: &Obligation| {
            let Goal::Script(s) = &o.goal else { panic!("{:?}", o) };
            s.lines().any(|l| l.starts_with("(assert") && l.contains("|fold "))
        };
        let obs = obligations(src);
        let (measure, others): (Vec<_>, Vec<_>) = obs.iter().partition(|o| matches!(o.kind, VcKind::Decreases { .. }));
        assert!(measure.len() == 1 && asserts_fold(measure[0]));
        assert!(others.iter().any(|o| o.kind == VcKind::Ensures { index: 0 }));
        assert!(!others.into_iter().any(asserts_fold));
    }

    #[test]
    fn calls_check_requires_and_assume_ensures() {
        let src = "(defn pos [x : i64] -> i64 (:requires (> x 0) (< x 1000)) (:ensures (> result x)) (+ x 1))
                   (defn ok [] -> i64 (:ensures (> result 5)) (pos 5))
                   (defn bad [] -> i64 (pos 0))";
        let Some(v) = verdicts(src) else { return };
        let get = |f: &str, k: &str| v.iter().find(|(a, b, _)| a == f && b == k).map(|x| x.2.clone()).unwrap();
        assert_eq!(get("pos", "overflow"), "proved");
        assert_eq!(get("pos", "ensures :clause 0"), "proved");
        assert_eq!(get("ok", "requires :callee pos :clause 0"), "proved");
        assert_eq!(get("ok", "ensures :clause 0"), "proved");
        assert_eq!(get("ok", "requires :callee pos :clause 1"), "proved");
        assert_eq!(get("bad", "requires :callee pos :clause 0"), "failed ()");
    }

    #[test]
    fn perm_is_proved_through_vector_operations() {
        assert_all("(defn id [xs : (Vec i64)] -> (Vec i64) (:ensures (perm? result xs)) xs)", "proved");
        assert_all("(defn swap [a : (Vec i64) b : (Vec i64)] -> (Vec i64) (:ensures (perm? result (concat a b))) (concat b a))", "proved");
        assert_all(
            "(defn halves [xs : (Vec i64)] -> (Vec i64) (:ensures (perm? result xs))
               (let [h (/ (len xs) 2)] (concat (slice xs h (len xs)) (slice xs 0 h))))",
            "proved",
        );
        assert_all(
            "(defn rot [xs : (Vec i64)] -> (Vec i64) (:ensures (perm? result xs)) (if (empty? xs) xs (concat (rest xs) [(get xs 0)])))",
            "proved",
        );
        assert_all(
            "(defn id [xs : (Vec i64)] -> (Vec i64) (:ensures (perm? result xs)) xs)
             (defn use [xs : (Vec i64)] -> Bool (:ensures result) (perm? (cons 1 (id xs)) (cons 1 xs)))",
            "proved",
        );
    }

    #[test]
    fn wrong_perm_is_never_proved() {
        // Against a literal Z3 finds no model for the counts and says unknown.
        for (body, want) in
            [("(cons 0 xs)", "failed (xs ["), ("(rest xs)", "failed (xs ["), ("(concat xs xs)", "failed (xs ["), ("[1 2]", "unknown")]
        {
            let src = format!("(defn f [xs : (Vec i64)] -> (Vec i64) (:requires (> (len xs) 0)) (:ensures (perm? result xs)) {})", body);
            let Some(v) = verdicts(&src) else { return };
            let ens: Vec<&String> = v.iter().filter(|x| x.1 == "ensures :clause 0").map(|x| &x.2).collect();
            assert!(ens.len() == 1 && ens[0].starts_with(want), "{} -> {:?}", body, v);
        }
    }

    /// `perm?` counts values of any type without vectors (M4-4), each type
    /// with counts of its own.
    #[test]
    fn perm_counts_every_type_without_vectors() {
        let decls = "(record O [k : i64 q : i64]) (enum E (A [o : O]) (B [s : Str]) (C []))\n";
        for (ty, x) in [("i64", "1"), ("Bool", "true"), ("Str", "\"a\""), ("O", "(O :k 1 :q 2)"), ("E", "(E.A :o (O :k 1 :q 2))")] {
            let v = format!("(Vec {})", ty);
            for body in ["(concat (rest xs) [(get xs 0)])", "(let [h (/ (len xs) 2)] (concat (slice xs h (len xs)) (slice xs 0 h)))"] {
                let src = format!(
                    "{d}(defn f [xs : {v}] -> {v} (:requires (> (len xs) 0)) (:ensures (perm? result xs) (perm? (cons {x} result) (cons {x} xs))) {b})",
                    d = decls,
                    v = v,
                    x = x,
                    b = body
                );
                assert_all(&src, "proved");
            }
            for (body, want) in [("(cons (get xs 0) xs)", "failed (xs ["), ("(rest xs)", "failed (xs [")] {
                let src =
                    format!("{}(defn f [xs : {v}] -> {v} (:requires (> (len xs) 0)) (:ensures (perm? result xs)) {})", decls, body, v = v);
                let Some(v) = verdicts(&src) else { return };
                let ens: Vec<&String> = v.iter().filter(|x| x.1 == "ensures :clause 0").map(|x| &x.2).collect();
                assert!(ens.len() == 1 && ens[0].starts_with(want), "{} -> {:?}", src, v);
            }
        }
        // A field the key does not cover still counts: the same keys with
        // another quantity are not a permutation. Z3 finds no model here
        // (unknown); counts that compared only keys would prove it.
        let src = format!(
            "{}(defn f [xs : (Vec O)] -> (Vec O) (:requires (> (len xs) 0) (> (O.q (get xs 0)) 0)) (:ensures (perm? result xs))
               (cons (O :k (O.k (get xs 0)) :q 0) (rest xs)))",
            decls
        );
        let Some(v) = verdicts(&src) else { return };
        assert!(v.iter().any(|x| x.1 == "ensures :clause 0" && !x.2.starts_with("proved")), "{:?}", v);
        // Two element types in one function, each with counts of its own.
        assert_all(
            &format!(
                "{}(defn f [xs : (Vec O) ks : (Vec i64)] -> Bool (:ensures result)
                   (and (perm? (concat xs xs) (concat xs xs)) (perm? (rest (cons 0 ks)) ks)))",
                decls
            ),
            "proved",
        );
    }

    #[test]
    fn obligations_know_their_clause_and_call_site() {
        let src = "(defn h [xs : (Vec i64)] -> i64 (:requires (> (get xs 0) 0)) (:ensures (> result (get xs 0))) (+ (get xs 0) 1))
                   (defn g [] -> i64 (h [5]))";
        let (f, s) = parse_all_spanned(src).unwrap();
        let m = lower(&f, &s).unwrap();
        let obs = generate(&m, &crate::types::check(&m).unwrap());
        let sites: Vec<(String, Site)> = obs.iter().map(|o| (o.kind.to_sexp(), o.site)).collect();
        assert_eq!(
            sites,
            [
                ("bounds".into(), Site::Requires(0)),
                ("bounds".into(), Site::Body),
                ("overflow".into(), Site::Body),
                ("bounds".into(), Site::Ensures(0)),
                ("ensures :clause 0".into(), Site::Ensures(0)),
                ("requires :callee h :clause 0".into(), Site::Body),
            ]
        );
        let ExprKind::Call(..) = &m.fns[1].body[0].kind else { panic!() };
        assert_eq!(obs[5].expr, m.fns[1].body[0].id);
    }
}
