//! Whether an implementation conforms to a spec file (M3-2, D35), and the
//! measurement of its harness (D38).
//!
//! The judged module is the fixed code of the spec, the implementation, and
//! one probe for each obligation, a function that carries the contract of
//! the spec and only calls the implementation:
//!
//! ```text
//! (defn PROBE PARAMS -> RET (:requires SPEC...) (:ensures SPEC...) (f ARGS...))
//! ```
//!
//! The VCs of a probe say that the contract of the implementation refines
//! that of the spec. A probe is also a call from outside that meets the
//! requires of the spec, so an obligation the harness never calls is judged
//! like the others. Only what the harness, the obligations and the probes
//! reach is judged, and all of it must be proved.
//!
//! One run checks the contracts of the spec again, against a wrong proof
//! (D34, D44). There the fixed code calls the probes, so each call across
//! the boundary is checked by the text a human approved. The clauses of the
//! implementation are not checked: the agent chooses how many there are and
//! what they cost, and its inner calls need not meet the requires of the
//! spec.

use std::collections::HashMap;

use crate::ast::{self, Clause, ExprKind, FnDecl, FnIdx, Module};
use crate::contracts::{Checks, ClauseLevels, Level};
use crate::diag::{Diag, ErrorKind};
use crate::sexp::{quote_str, Pos, Sexp, SpanTree};
use crate::types::TypeInfo;
use crate::vc::{Obligation, Site, VcKind};
use crate::verify::{self, Status, VcResult};

/// The forms of one file, with their positions.
pub struct Source<'a> {
    pub forms: &'a [Sexp],
    pub spans: &'a [SpanTree],
}

/// Added to the lines of the spec in a joined module, so a position there
/// also tells its file. No file has this many lines.
const SPEC_LINES: usize = 1 << 40;

fn in_spec(sp: &SpanTree) -> SpanTree {
    SpanTree { at: Pos { line: sp.at.line + SPEC_LINES, col: sp.at.col }, kids: sp.kids.iter().map(in_spec).collect() }
}

/// One reason an implementation does not conform.
#[derive(Debug)]
pub struct Issue {
    pub kind: &'static str,
    pub func: Option<String>,
    /// `requires` or `ensures`, and the number of the clause.
    pub clause: Option<(&'static str, usize)>,
    /// In a joined module: its line tells the file (`SPEC_LINES`).
    at: Option<Pos>,
    /// More keys, already S-expression text: ` :msg "..."`.
    pub detail: String,
}

impl Issue {
    fn new(kind: &'static str, at: Pos, func: &str, msg: impl AsRef<str>) -> Issue {
        Issue { kind, func: Some(func.to_string()), clause: None, at: Some(at), detail: format!(" :msg {}", quote_str(msg.as_ref())) }
    }

    /// An issue that no place in either file explains.
    pub fn general(kind: &'static str, detail: String) -> Issue {
        Issue { kind, func: None, clause: None, at: None, detail }
    }

    /// An error in a joined module.
    pub fn of_diag(d: &Diag) -> Issue {
        Issue { kind: d.kind.as_str(), func: None, clause: None, at: d.at, detail: format!(" :msg {}", quote_str(&d.msg)) }
    }

    pub fn to_sexp(&self) -> String {
        let mut s = format!("(issue :kind {}", self.kind);
        if let Some(f) = &self.func {
            s += &format!(" :fn {}", f);
        }
        if let Some((name, index)) = self.clause {
            s += &format!(" :clause ({} {})", name, index);
        }
        if let Some(p) = self.at {
            let (file, line) = if p.line >= SPEC_LINES { ("spec", p.line - SPEC_LINES) } else { ("impl", p.line) };
            s += &format!(" :file {} :at (line {} col {})", file, line, p.col);
        }
        s + &self.detail + ")"
    }
}

fn defined_name(form: &Sexp) -> Option<&str> {
    match form {
        Sexp::List(items) => match items.get(1) {
            Some(Sexp::Sym(name)) => Some(name),
            _ => None,
        },
        _ => None,
    }
}

/// The implementation, then each function of the spec it does not define.
/// `spec` must be valid, so an error here is in the implementation.
pub fn join(spec: &Source<'_>, imp: &Source<'_>) -> Result<Module, Diag> {
    let mut forms = imp.forms.to_vec();
    let mut spans = imp.spans.to_vec();
    // The types of the spec are what a human approved, like its fixed code.
    for (form, sp) in imp.forms.iter().zip(imp.spans) {
        if let Some(name) = defined_name(form) {
            if spec.forms.iter().any(|s| ast::is_type_form(s) && defined_name(s) == Some(name)) {
                return Err(Diag::new(ErrorKind::Type, sp.at, format!("the spec defines the type {}; give yours another name", name)));
            }
        }
    }
    for (form, sp) in spec.forms.iter().zip(spec.spans) {
        if !imp.forms.iter().any(|f| defined_name(f) == defined_name(form)) {
            forms.push(form.clone());
            spans.push(in_spec(sp));
        }
    }
    // Before an undefined name or a type, which are not errors of loading.
    if let Some((form, sp)) = imp.forms.iter().zip(imp.spans).find(|(f, _)| no_body(f)) {
        let name = defined_name(form).unwrap_or_default();
        return Err(Diag::new(ErrorKind::Syntax, sp.at, format!("defn {} has no body", name)));
    }
    // As a spec, because obligations the implementation lacks are here too.
    ast::lower_spec(&forms, &spans)
}

/// The program that shows whether the spec rules out a wrong implementation
/// (D52): `bad` runs under the harness it brings itself, an input that makes
/// it go wrong, in place of the harness of the spec. `joined` is `join` of
/// the two, and `spec` must be valid.
pub fn wrong(spec: &Module, spec_source: &Source<'_>, bad: &Source<'_>, joined: &Module) -> Result<Judged, Vec<Issue>> {
    // First with the harness still in its own file, so a position tells it.
    let mut errors = crate::effects::check(joined).1;
    errors.extend(crate::types::check(joined).err().into_iter().flatten());
    if !errors.is_empty() {
        return Err(errors.iter().map(Issue::of_diag).collect());
    }
    let is_main = |form: &Sexp| defined_name(form) == Some("main");
    let Some(own) = bad.forms.iter().position(is_main) else {
        let msg = quote_str("define main as a call that shows the wrong result");
        return Err(vec![Issue { func: Some("main".into()), ..Issue::general("missing", format!(" :msg {}", msg)) }]);
    };
    // The harness takes the place of the spec's, so its calls are checked
    // like those of fixed code.
    let (mut spec_forms, mut spec_spans) = (spec_source.forms.to_vec(), spec_source.spans.to_vec());
    let (mut forms, mut spans) = (bad.forms.to_vec(), bad.spans.to_vec());
    let place = spec_forms.iter().position(is_main).expect("a valid spec has a harness");
    spec_forms[place] = forms.remove(own);
    spec_spans[place] = spans.remove(own);
    let (spec_source, bad) = (Source { forms: &spec_forms, spans: &spec_spans }, Source { forms: &forms, spans: &spans });
    let joined = join(&spec_source, &bad).map_err(|d| vec![Issue::of_diag(&d)])?;
    let issues = interface(spec, &joined);
    if !issues.is_empty() {
        return Err(issues);
    }
    Judged::new(spec, &spec_source, &bad)
}

/// Whether a complete `(defn NAME PARAMS -> RET CLAUSE...)` ends there.
fn no_body(form: &Sexp) -> bool {
    let Sexp::List(items) = form else { return false };
    let clause = |x: &Sexp| matches!(x, Sexp::List(v) if matches!(v.first(), Some(Sexp::Kw(_))));
    matches!(items.first(), Some(Sexp::Sym(s)) if s == "defn") && items.len() >= 5 && items[5..].iter().all(clause)
}

/// Lowers a judged module. The body of each probe calls the implementation
/// even where a parameter has the name of the obligation.
fn lower(forms: &[Sexp], spans: &[SpanTree], probes: &HashMap<String, FnDecl>) -> Result<Module, Diag> {
    let mut m = ast::lower(forms, spans)?;
    for (name, d) in probes {
        let f = m.index[&d.name];
        match m.fns[m.index[name]].body.last_mut().map(|e| &mut e.kind) {
            Some(ExprKind::Call(head, _)) => head.kind = ExprKind::Global(f),
            _ => unreachable!("the body of a probe is a call"),
        }
    }
    Ok(m)
}

fn signature(d: &FnDecl) -> String {
    let ps: Vec<String> = d.params.iter().map(|p| format!("{} : {}", p.name, p.ty.to_sexp())).collect();
    format!("[{}] -> {}", ps.join(" "), d.ret.to_sexp())
}

/// Compares names, signatures and effects. `joined` is from `join`.
pub fn interface(spec: &Module, joined: &Module) -> Vec<Issue> {
    let mut out = Vec::new();
    for s in &spec.fns {
        let found = joined.get(&s.name).filter(|d| d.at.line < SPEC_LINES);
        let at = Pos { line: s.at.line + SPEC_LINES, col: s.at.col };
        let Some(d) = found else {
            if s.is_obligation() {
                out.push(Issue::new("missing", at, &s.name, format!("define {} as {}", s.name, signature(s))));
            }
            continue;
        };
        if !s.is_obligation() {
            out.push(Issue::new("name", d.at, &d.name, "the spec defines this function; give yours another name"));
            continue;
        }
        if signature(s) != signature(d) {
            let mut issue = Issue::new("signature", d.at, &d.name, "the signature differs from the spec");
            issue.detail += &format!(" :spec {} :impl {}", quote_str(&signature(s)), quote_str(&signature(d)));
            out.push(issue);
        }
        let allowed = s.spec.effects.clone().unwrap_or_default();
        let declares = format!("declare (:effects {}) or fewer, as the spec does", ast::effects_sexp(&allowed));
        match &d.spec.effects {
            Some(effects) if effects.is_subset(&allowed) => {}
            _ => out.push(Issue::new("effects", d.at, &d.name, declares)),
        }
        if d.spec.budget.is_some() {
            out.push(Issue::new("budget", d.at, &d.name, "only the harness has a budget"));
        }
    }
    out
}

/// What is proved, run and measured.
pub struct Judged {
    pub module: Module,
    info: TypeInfo,
    /// For each probe by name: the obligation in the spec.
    probes: HashMap<String, FnDecl>,
}

/// The name of the probe of `f`. No symbol in a source file has a space, so
/// nothing else can have it or refer to it.
fn probe_name(f: &str) -> String {
    format!("probe of {}", f)
}

/// The probe of one obligation, at the positions of its form in the spec.
fn probe(form: &Sexp, sp: &SpanTree, d: &FnDecl) -> (Sexp, SpanTree) {
    let Sexp::List(items) = form else { unreachable!("lower accepts only lists") };
    let sp = in_spec(sp);
    let sym = |s: &str| Sexp::Sym(s.to_string());
    let (mut out, mut kids) = (Vec::new(), Vec::new());
    for (i, (item, kid)) in items.iter().zip(&sp.kids).enumerate() {
        let contract = |v: &[Sexp]| matches!(v.first(), Some(Sexp::Kw(k)) if k == "requires" || k == "ensures");
        match item {
            _ if i == 1 => out.push(sym(&probe_name(&d.name))),
            Sexp::List(v) if i >= 5 && !contract(v) => continue,
            _ => out.push(item.clone()),
        }
        kids.push(kid.clone());
    }
    let call: Vec<Sexp> = std::iter::once(sym(&d.name)).chain(d.params.iter().map(|p| sym(&p.name))).collect();
    let leaf = SpanTree { at: sp.at, kids: Vec::new() };
    kids.push(SpanTree { at: sp.at, kids: vec![leaf; call.len()] });
    out.push(Sexp::List(call));
    (Sexp::List(out), SpanTree { at: sp.at, kids })
}

/// Everything `d` names, in its measure too: a pruned module must still
/// resolve it.
fn named(d: &FnDecl) -> Vec<FnIdx> {
    let mut out = d.callees();
    let mut stack: Vec<_> = d.spec.decreases.iter().map(|c| &c.expr).collect();
    while let Some(e) = stack.pop() {
        if let ExprKind::Global(f) = e.kind {
            out.push(f);
        }
        stack.extend(e.children());
    }
    out
}

impl Judged {
    /// Builds the judged module. `interface` must have found nothing.
    pub fn new(spec: &Module, spec_source: &Source<'_>, imp: &Source<'_>) -> Result<Judged, Vec<Issue>> {
        let one = |d: Diag| vec![Issue::of_diag(&d)];
        let mut forms = imp.forms.to_vec();
        let mut spans = imp.spans.to_vec();
        let mut probes = HashMap::new();
        for (form, sp) in spec_source.forms.iter().zip(spec_source.spans) {
            let obligation = spec.fns.iter().find(|d| d.is_obligation() && d.source == *form);
            let (form, sp) = match obligation {
                Some(d) => {
                    probes.insert(probe_name(&d.name), d.clone());
                    probe(form, sp, d)
                }
                None => (form.clone(), in_spec(sp)),
            };
            forms.push(form);
            spans.push(sp);
        }
        let all = lower(&forms, &spans, &probes).map_err(one)?;
        // Types and effects hold for the whole file, used or not.
        let mut errors = crate::effects::check(&all).1;
        if let Err(es) = crate::types::check(&all) {
            errors.extend(es);
        }
        if !errors.is_empty() {
            return Err(errors.iter().map(Issue::of_diag).collect());
        }
        // A probe calls its obligation, so the probes and main are the roots.
        let mut stack: Vec<FnIdx> =
            (0..all.fns.len()).filter(|&f| all.fns[f].name == "main" || probes.contains_key(&all.fns[f].name)).collect();
        let mut reached = vec![false; all.fns.len()];
        while let Some(f) = stack.pop() {
            if !std::mem::replace(&mut reached[f], true) {
                stack.extend(named(&all.fns[f]));
            }
        }
        // Every type stays: a declaration does nothing by itself.
        let mut reached = reached.into_iter();
        let keep: Vec<bool> = forms.iter().map(|f| ast::is_type_form(f) || reached.next().expect("one function per defn")).collect();
        let kept = |i: &usize| keep[*i];
        let forms: Vec<Sexp> = (0..forms.len()).filter(kept).map(|i| forms[i].clone()).collect();
        let spans: Vec<SpanTree> = (0..spans.len()).filter(kept).map(|i| spans[i].clone()).collect();
        let module = lower(&forms, &spans, &probes).map_err(one)?;
        let info = crate::types::check(&module).map_err(|es| es.iter().map(Issue::of_diag).collect::<Vec<_>>())?;
        Ok(Judged { module, info, probes })
    }

    /// Whether a VC of a probe follows from a clause being in both files
    /// with the same text. Both mean the same thing, because the parameters
    /// have the same names and the implementation cannot redefine what the
    /// spec names. The solver might not see it: it takes each call of a
    /// function as a new value.
    fn same_text(&self, ob: &Obligation) -> bool {
        let Some(s) = self.probes.get(&ob.fn_name) else { return false };
        let Some(i) = self.module.get(&s.name) else { return false };
        let has = |clauses: &[Clause], c: &Clause| clauses.iter().any(|x| x.src == c.src);
        match (&ob.kind, ob.site) {
            (VcKind::Requires { callee, index }, Site::Body) if *callee == s.name => has(&s.spec.requires, &i.spec.requires[*index]),
            (_, Site::Ensures(index)) => has(&i.spec.ensures, &s.spec.ensures[index]),
            _ => false,
        }
    }

    /// The VCs to prove, and those `same_text` settles.
    pub fn obligations(&self) -> (Vec<Obligation>, Vec<VcResult>) {
        let (same, open): (Vec<_>, Vec<_>) = crate::vc::generate(&self.module, &self.info).into_iter().partition(|ob| self.same_text(ob));
        (open, same.into_iter().map(|ob| VcResult { ob, status: Status::Proved, ns: 0, cached: false }).collect())
    }

    /// The level of each clause and every reason the proofs fall short.
    /// `results` are those of all VCs from `obligations`.
    pub fn proofs(&self, results: &[VcResult]) -> (ClauseLevels, Vec<Issue>) {
        let mut out: Vec<Issue> = results.iter().filter(|r| r.status != Status::Proved).map(|r| self.unproved(r)).collect();
        let levels = verify::levels(&self.module, results);
        let termination = verify::termination(&self.module, results);
        for (f, d) in self.module.fns.iter().enumerate().filter(|(_, d)| !self.probes.contains_key(&d.name)) {
            let requires = d.spec.requires.iter().zip(&levels.requires[f]).enumerate().map(|(i, x)| ("requires", i, x));
            let ensures = d.spec.ensures.iter().zip(&levels.ensures[f]).enumerate().map(|(i, x)| ("ensures", i, x));
            for (name, index, (clause, level)) in requires.chain(ensures) {
                if *level != Level::Proved {
                    let why = match name {
                        "requires" => "not proved at every call; a function with requires may not be a value or be called inside a lambda",
                        _ => "not proved, so it would need a check at run time",
                    };
                    let issue = Issue::new("level", clause.expr.at, &d.name, why);
                    out.push(Issue { clause: Some((name, index)), ..issue });
                }
            }
            if termination[f] == Some(false) {
                let why = match &d.spec.decreases {
                    None => "this function is recursive; add (:decreases E)",
                    Some(_) => "its :decreases, or that of a recursive function it reaches, is not proved",
                };
                out.push(Issue::new("termination", d.at, &d.name, why));
            }
        }
        (levels, out)
    }

    /// What the checked run runs, and the clauses it checks (D44).
    pub fn checked(&self) -> (Module, Checks) {
        let mut m = self.module.clone();
        let mut probe_of = HashMap::new();
        for (name, d) in &self.probes {
            probe_of.insert(m.index[&d.name], m.index[name]);
            // Errors and traces name the obligation.
            m.fns[m.index[name]].name.clone_from(&d.name);
        }
        // A probe has the positions of the spec too, like the fixed code.
        let of_spec = |d: &FnDecl| d.at.line >= SPEC_LINES;
        for (f, d) in m.fns.iter_mut().enumerate() {
            // The body of a probe is the call of the implementation.
            if of_spec(d) && !probe_of.values().any(|p| *p == f) {
                d.body.iter_mut().for_each(|e| e.for_each_global(&mut |g| *g = *probe_of.get(g).unwrap_or(g)));
            }
        }
        let pick = |n: fn(&FnDecl) -> usize| m.fns.iter().map(|d| vec![of_spec(d); n(d)]).collect();
        let checks = Checks { requires: pick(|d| d.spec.requires.len()), ensures: pick(|d| d.spec.ensures.len()) };
        (m, checks)
    }

    fn unproved(&self, r: &VcResult) -> Issue {
        let vc = format!(" :vc ({}) {}", r.ob.kind.to_sexp(), r.status_sexp());
        let Some(s) = self.probes.get(&r.ob.fn_name) else {
            return Issue { kind: "proof", func: Some(r.ob.fn_name.clone()), clause: None, at: Some(r.ob.at), detail: vc };
        };
        let (clause, at, msg) = match (&r.ob.kind, r.ob.site) {
            (VcKind::Requires { callee, index }, Site::Body) if *callee == s.name => {
                let at = self.module.get(callee).map_or(r.ob.at, |d| d.spec.requires[*index].expr.at);
                (Some(("requires", *index)), at, "the requires of the spec do not imply this one")
            }
            (_, Site::Requires(index)) => (Some(("requires", index)), r.ob.at, "this clause of the spec may fail to evaluate"),
            (VcKind::Ensures { index }, _) => {
                (Some(("ensures", *index)), r.ob.at, "the ensures of the implementation do not imply this one")
            }
            (_, Site::Ensures(index)) => (Some(("ensures", index)), r.ob.at, "this clause of the spec may fail to evaluate"),
            _ => (None, r.ob.at, "the call of the implementation is not proved"),
        };
        let issue = Issue::new("refinement", at, &s.name, msg);
        Issue { clause, detail: issue.detail.clone() + &vc, ..issue }
    }
}

/// The program timed next to the harness, on the same machine and threads,
/// so a budget is judged against how fast that machine is (D48). It is
/// fixed: changing it, or the runtime under it, changes every budget.
pub const CALIBRATION: &str = include_str!("calibration.wrt");

/// The median time of `CALIBRATION` on the machine the budgets were set on
/// (24 cores, all threads). A budget of N ms means N ms there. It is the
/// median of five `conform` runs on msort at a load average under 3.
pub const CALIBRATION_REFERENCE_NS: u128 = 38_225_000;

/// How the harness is measured (D38).
pub struct Protocol {
    /// A measurement counts only if the load average is at most this
    /// before and after it.
    pub load_max: f64,
    /// Measurements to try, the first one included.
    pub attempts: u64,
}

/// One measurement: the sorted wall times of the harness and of the
/// calibration, and the load average around it where the system reports one.
pub struct Attempt {
    pub wall: Vec<u128>,
    pub calibration: Vec<u128>,
    pub load: [Option<f64>; 2],
}

fn median(sorted: &[u128]) -> u128 {
    sorted[sorted.len() / 2]
}

impl Attempt {
    /// As `bench` takes it.
    pub fn median(&self) -> u128 {
        median(&self.wall)
    }

    fn valid(&self, p: &Protocol) -> bool {
        self.load.iter().all(|l| l.is_some_and(|l| l <= p.load_max))
    }

    fn to_sexp(&self, p: &Protocol) -> String {
        let load = self.load.map(|l| l.map_or("unavailable".into(), |l| format!("{:.2}", l)));
        let wall: Vec<String> = self.wall.iter().map(|ns| crate::profile::ms(*ns)).collect();
        format!(
            "(attempt :valid {} :median-ms {} :calibration-ms {} :load-before {} :load-after {} :wall-ms ({}))",
            self.valid(p),
            crate::profile::ms(self.median()),
            crate::profile::ms(median(&self.calibration)),
            load[0],
            load[1],
            wall.join(" ")
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Budget {
    Ok,
    Exceeded,
    /// No measurement counts.
    Inconclusive,
}

/// Calls `time` until a measurement counts, `wait`ing in between. Only the
/// load decides that, never the times, so a slow run is not retried. `time`
/// returns the wall times of the harness and of the calibration.
pub fn measure<E>(
    p: &Protocol,
    mut load: impl FnMut() -> Option<f64>,
    mut wait: impl FnMut(),
    mut time: impl FnMut() -> Result<(Vec<u128>, Vec<u128>), E>,
) -> Result<Vec<Attempt>, E> {
    let mut out: Vec<Attempt> = Vec::new();
    for i in 0..p.attempts {
        if i > 0 {
            wait();
        }
        let before = load();
        let (mut wall, mut calibration) = time()?;
        wall.sort_unstable();
        calibration.sort_unstable();
        out.push(Attempt { wall, calibration, load: [before, load()] });
        if out.last().is_some_and(|a| a.valid(p)) {
            break;
        }
    }
    Ok(out)
}

/// Judges the budget by the measurement that counts, and describes all. A
/// budget of `wall_ms` on the machine where the calibration took
/// `reference_ns` is scaled by how long it took in that measurement (D48).
pub fn judge_budget(p: &Protocol, wall_ms: f64, reference_ns: u128, attempts: &[Attempt]) -> (Budget, String) {
    let valid = attempts.iter().find(|a| a.valid(p));
    let (budget, found) = match valid {
        None => (Budget::Inconclusive, String::new()),
        Some(a) => {
            let (ns, calibration) = (a.median(), median(&a.calibration));
            let limit_ms = wall_ms * calibration as f64 / reference_ns as f64;
            let over = ns as f64 / 1e6 - limit_ms;
            let found = format!(
                " :calibration-ms {} :limit-ms {:.3} :median-ms {}",
                crate::profile::ms(calibration),
                limit_ms,
                crate::profile::ms(ns)
            );
            if over > 0.0 {
                (Budget::Exceeded, format!("{} :over-ms {:.3}", found, over))
            } else {
                (Budget::Ok, found)
            }
        }
    };
    let status = match budget {
        Budget::Ok => "ok",
        Budget::Exceeded => "exceeded",
        Budget::Inconclusive => "inconclusive",
    };
    let rows: String = attempts.iter().map(|a| format!("\n    {}", a.to_sexp(p))).collect();
    let head = format!("(budget :status {} :wall-ms {} :reference-ms {}", status, wall_ms, crate::profile::ms(reference_ns));
    (budget, format!("{}{} :load-max {} :attempts ({}))", head, found, p.load_max, rows))
}

#[cfg(test)]
mod tests {
    use super::*;

    const MS: u128 = 1_000_000;

    /// Measures with the given load averages, in the order they are read,
    /// and wall times in ms, one per attempt, while the calibration takes
    /// as long as on the reference machine. Returns the verdict, the
    /// attempts made and the waits.
    fn judged(loads: &[Option<f64>], walls: &[u128], limit_ms: f64) -> (Budget, usize, usize) {
        let p = Protocol { load_max: 6.0, attempts: 3 };
        let (mut loads, mut walls, mut waits) = (loads.iter(), walls.iter(), 0);
        let attempts = measure::<()>(
            &p,
            || *loads.next().expect("a load for each read"),
            || waits += 1,
            || Ok((vec![walls.next().expect("a time for each attempt") * MS], vec![50 * MS])),
        )
        .expect("time never fails here");
        (judge_budget(&p, limit_ms, 50 * MS, &attempts).0, attempts.len(), waits)
    }

    /// A machine that runs the calibration in twice the time has twice the
    /// budget, and one that runs it in half has half.
    #[test]
    fn the_budget_scales_with_the_calibration() {
        let p = Protocol { load_max: 6.0, attempts: 1 };
        let at = |harness_ms: u128, calibration_ms: Vec<u128>| {
            let walls = vec![harness_ms * MS; 3];
            let attempt = Attempt { wall: walls, calibration: calibration_ms.iter().map(|c| c * MS).collect(), load: [Some(1.0); 2] };
            judge_budget(&p, 400.0, 50 * MS, &[attempt])
        };
        assert_eq!(at(790, vec![99, 100, 101]).0, Budget::Ok);
        assert_eq!(at(810, vec![99, 100, 101]).0, Budget::Exceeded);
        assert_eq!(at(190, vec![25, 25, 25]).0, Budget::Ok);
        assert_eq!(at(210, vec![25, 25, 25]).0, Budget::Exceeded);
        // The median, so one slow run of the calibration does not decide.
        assert_eq!(at(450, vec![50, 50, 900]).0, Budget::Exceeded);
        let (_, text) = at(790, vec![99, 100, 101]);
        assert!(
            text.contains(":wall-ms 400 :reference-ms 50.000 :calibration-ms 100.000 :limit-ms 800.000 :median-ms 790.000"),
            "{}",
            text
        );
    }

    #[test]
    fn the_first_measurement_under_the_load_limit_decides() {
        let l = Some;
        assert_eq!(judged(&[l(1.0), l(6.0)], &[10], 10.0), (Budget::Ok, 1, 0));
        // Over the budget is a result. Trying again would pick a fast run.
        assert_eq!(judged(&[l(1.0), l(1.0)], &[11], 10.0), (Budget::Exceeded, 1, 0));
        assert_eq!(judged(&[l(9.0), l(1.0), l(1.0), l(6.1), l(1.0), l(1.0)], &[5, 5, 11], 10.0), (Budget::Exceeded, 3, 2));
        assert_eq!(judged(&[l(9.0), l(9.0), l(1.0), l(1.0)], &[99, 5], 10.0), (Budget::Ok, 2, 1));
    }

    #[test]
    fn without_a_measurement_that_counts_the_budget_is_not_judged() {
        assert_eq!(judged(&[Some(7.0); 6], &[5, 5, 5], 10.0), (Budget::Inconclusive, 3, 2));
        assert_eq!(judged(&[Some(7.0); 6], &[99, 99, 99], 10.0), (Budget::Inconclusive, 3, 2));
        assert_eq!(judged(&[None; 6], &[5, 5, 5], 10.0), (Budget::Inconclusive, 3, 2));
        assert_eq!(judged(&[Some(f64::NAN); 6], &[5, 5, 5], 10.0), (Budget::Inconclusive, 3, 2));
    }

    /// The checked run of an implementation, as if every proof had passed.
    fn checked_run(spec: &str, imp: &str) -> Result<String, String> {
        let parse = |src: &str| crate::sexp::parse_all_spanned(src).expect("the test source parses");
        let ((sf, ss), (f, s)) = (parse(spec), parse(imp));
        let module = ast::lower_spec(&sf, &ss).expect("a valid spec");
        let judged = Judged::new(&module, &Source { forms: &sf, spans: &ss }, &Source { forms: &f, spans: &s }).expect("well typed");
        let (m, checks) = judged.checked();
        let prog = crate::ir::Program::new(&m, &checks);
        let mut it = crate::rt::Interp::new(&prog, false);
        it.call_main().map(|v| prog.show(&v)).map_err(|e| e.to_sexp())
    }

    const SPEC: &str = "(defn g [x : i64] -> i64 (:effects []) (:requires (< x 9)) (:ensures (< result 9)) x)
        (defn f [x : i64] -> i64 (:effects []) (:requires (> x 0)) (:ensures (> result x)))
        (defn main [] -> i64 (:effects []) (:budget (wall-ms 1)) BODY)";

    #[test]
    fn the_checked_run_checks_the_text_of_the_spec() {
        let run = |body: &str, imp: &str| checked_run(&SPEC.replace("BODY", body), imp);
        // The implementation has no clauses of its own here, so only those
        // of the spec can fail.
        let right = "(defn f [x : i64] -> i64 (:effects []) (+ x 1))";
        let wrong = "(defn f [x : i64] -> i64 (:effects []) x)";
        assert_eq!(run("(f 1)", right), Ok("2".into()));
        let failed = |r: Result<String, String>, want: &str| {
            let e = r.expect_err(want);
            assert!(e.contains(want) && !e.contains("probe of"), "{}", e);
        };
        for body in [
            "(f 1)",
            "(let [h f] (h 1))",
            "(get (map (fn [x] (do (f x))) [1]) 0)",
            "(if (and true (or false (= (f 1) 1))) 1 2)",
            "(len [(f 1)])",
        ] {
            failed(run(body, wrong), "ensures failed in f: (> result x)");
        }
        failed(run("(f 0)", right), "requires failed in f: (> x 0)");
        // Fixed code is checked whoever calls it.
        failed(run("(g 9)", right), "requires failed in g: (< x 9)");
        failed(run("(f 9)", "(defn f [x : i64] -> i64 (:effects []) (+ 1 (g x)))"), "requires failed in g: (< x 9)");
    }

    #[test]
    fn the_checked_run_leaves_out_the_clauses_of_the_implementation() {
        let run = |imp: &str| checked_run(&SPEC.replace("BODY", "(f 2)"), imp);
        // Its inner calls need not meet the requires of the spec.
        assert_eq!(run("(defn f [x : i64] -> i64 (:effects []) (:ensures (> result x)) (if (< x 0) 5 (f (- x 1))))"), Ok("5".into()));
        let helper = "(defn h [x : i64] -> i64 (:requires false) x) (defn f [x : i64] -> i64 (:effects []) (:ensures false) (+ 1 (h x)))";
        assert_eq!(run(helper), Ok("3".into()));
    }

    #[test]
    fn a_failed_run_ends_the_measurement() {
        let p = Protocol { load_max: 6.0, attempts: 3 };
        assert_eq!(measure(&p, || Some(1.0), || panic!("no retry"), || Err("boom")).err(), Some("boom"));
    }
}
