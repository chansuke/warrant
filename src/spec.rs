//! Spec files (M3-1, D33-D35). A spec file `X.spec.wrt` holds the
//! obligations an implementation must meet (a `defn` without a body) and the
//! fixed code a human wrote (a `defn` with a body: the harness `main` and the
//! functions that build its input).
//!
//! These checks find defects of the spec itself, which a human fixes, so
//! each one is a `spec` error (exit 2), not a failure of a program.

use crate::ast::{Expr, ExprKind, FnDecl, Module, Type};
use crate::diag::{Diag, ErrorKind};
use crate::sexp::Pos;
use crate::verify::{Status, VcResult};

/// Whether `path` names a spec file: `.spec.wrt`, or `.spec.wisp` for the
/// Wisp view.
pub fn is_spec_path(path: &str) -> bool {
    path.ends_with(".spec.wrt") || path.ends_with(".spec.wisp")
}

fn spec_error(at: crate::sexp::Pos, msg: impl Into<String>) -> Diag {
    Diag::new(ErrorKind::Spec, at, msg)
}

/// Checks that need no solver: the harness, the budgets, declared effects,
/// and what the contracts may call.
pub fn structure(m: &Module) -> Vec<Diag> {
    let mut out = Vec::new();
    let Some(first) = m.fns.first() else {
        return vec![Diag { kind: ErrorKind::Spec, at: None, msg: "an empty spec: it needs an obligation and a harness main".into() }];
    };
    if !m.fns.iter().any(FnDecl::is_obligation) {
        out.push(spec_error(first.at, "a spec needs a defn without a body for the implementation to write"));
    }
    match m.get("main") {
        None => out.push(spec_error(first.at, "a spec needs a harness: (defn main [] -> T (:budget (wall-ms N)) BODY)")),
        Some(h) if h.is_obligation() => out.push(spec_error(h.at, "the harness main needs a body")),
        Some(h) if !h.params.is_empty() => out.push(spec_error(h.at, "the harness main takes no parameters")),
        // Nothing calls main but the runtime, so its requires could only be
        // checked at run time, and conform proves every clause.
        Some(h) if !h.spec.requires.is_empty() => out.push(spec_error(h.at, "the harness main may not have requires")),
        Some(h) => match h.spec.budget.as_ref().and_then(|b| b.wall_ms) {
            Some(ms) if ms > 0.0 => {}
            Some(_) => out.push(spec_error(h.at, "the harness budget (wall-ms N) needs N > 0")),
            None => out.push(spec_error(h.at, "the harness main needs (:budget (wall-ms N))")),
        },
    }
    for d in &m.fns {
        if d.name != "main" && d.spec.budget.is_some() {
            out.push(spec_error(d.at, format!("only the harness main has a budget, not {}", d.name)));
        }
        if d.is_obligation() && d.spec.effects.is_none() {
            out.push(spec_error(d.at, format!("{} needs (:effects [...])", d.name)));
        }
        if let (true, Some(c)) = (d.is_obligation(), &d.spec.decreases) {
            out.push(spec_error(c.expr.at, format!("{} may not have :decreases; the implementation chooses its measure", d.name)));
        }
        if d.is_obligation() && has_fn(&d.ret) {
            for at in d.spec.ensures.iter().flat_map(|c| results(&c.expr)) {
                let msg = format!(
                    "the result of {} holds functions the implementation writes, so a contract may not use it; contracts may use builtins and fixed code only",
                    d.name
                );
                out.push(spec_error(at, msg));
            }
        }
        let clauses = d.spec.requires.iter().chain(&d.spec.ensures);
        for c in clauses {
            for e in globals(&c.expr) {
                let ExprKind::Global(i) = e.kind else { continue };
                if let Some(path) = reaches_obligation(m, i) {
                    out.push(spec_error(
                        e.at,
                        format!(
                            "a contract of {} reaches {} via ({}), which the implementation writes; contracts may use builtins and fixed code only",
                            d.name,
                            path.last().expect("a path ends at the obligation"),
                            path.join(" ")
                        ),
                    ));
                }
            }
        }
    }
    // No implementation could change these calls, and no VC proves the
    // requires there.
    for (d, mut at) in m.fns.iter().zip(crate::verify::call_sites(m).1) {
        if !d.spec.requires.is_empty() {
            at.sort_unstable_by_key(|p| (p.line, p.col));
            out.extend(at.into_iter().map(|p| {
                spec_error(p, format!("{} has requires, so a spec may not use it as a value or call it inside a lambda", d.name))
            }));
        }
    }
    out
}

fn has_fn(t: &Type) -> bool {
    match t {
        Type::Fn(..) => true,
        Type::Vec(e) => has_fn(e),
        Type::I64 | Type::Bool | Type::Str => false,
    }
}

/// Where `e` uses the result, or a local that hides it.
fn results(e: &Expr) -> Vec<Pos> {
    let mut out = Vec::new();
    let mut stack = vec![e];
    while let Some(x) = stack.pop() {
        if matches!(&x.kind, ExprKind::Local(n) if n == "result") {
            out.push(x.at);
        }
        stack.extend(x.children());
    }
    out.sort_unstable_by_key(|p| (p.line, p.col));
    out
}

/// The shortest chain of references from `start` to an obligation, through
/// fixed code (bodies and contracts), or `None`.
fn reaches_obligation(m: &Module, start: usize) -> Option<Vec<String>> {
    let mut prev: Vec<Option<usize>> = vec![None; m.fns.len()];
    let mut seen = vec![false; m.fns.len()];
    let mut queue = std::collections::VecDeque::from([start]);
    seen[start] = true;
    while let Some(i) = queue.pop_front() {
        if m.fns[i].is_obligation() {
            let mut path = vec![m.fns[i].name.clone()];
            let mut at = i;
            while let Some(p) = prev[at] {
                path.push(m.fns[p].name.clone());
                at = p;
            }
            path.reverse();
            return Some(path);
        }
        for j in m.fns[i].callees() {
            if !std::mem::replace(&mut seen[j], true) {
                prev[j] = Some(i);
                queue.push_back(j);
            }
        }
    }
    None
}

fn globals(e: &Expr) -> Vec<&Expr> {
    let mut out = Vec::new();
    let mut stack = vec![e];
    while let Some(x) = stack.pop() {
        if matches!(x.kind, ExprKind::Global(_)) {
            out.push(x);
        }
        stack.extend(x.children());
    }
    out
}

/// Checks that need the solver. Every VC of the spec (the fixed code and the
/// well-definedness of every contract) must be proved, and the requires of
/// each obligation must admit an input. `None` means no solver ran.
pub fn proofs(m: &Module, vcs: Option<(&[VcResult], &[VcResult])>) -> Vec<Diag> {
    let Some((vcs, vacuity)) = vcs else {
        let at = m.fns.first().map(|d| d.at);
        return vec![Diag { kind: ErrorKind::Spec, at, msg: "z3 not found on PATH; a spec is valid only once its VCs are proved".into() }];
    };
    let mut out = Vec::new();
    for r in vcs {
        let status = match &r.status {
            Status::Proved => continue,
            Status::Failed { .. } => "failed",
            Status::Unknown { .. } => "unknown",
            Status::Unsupported { .. } => "unsupported",
        };
        out.push(spec_error(r.ob.at, format!("{} VC of {} is {}; a spec needs every VC proved", r.ob.kind.name(), r.ob.fn_name, status)));
    }
    for r in vacuity {
        let msg = match &r.status {
            Status::Failed { .. } => continue,
            Status::Proved => format!("the requires of {} admit no input", r.ob.fn_name),
            Status::Unknown { reason } => {
                format!("cannot show an input satisfies the requires of {}: z3 says unknown ({})", r.ob.fn_name, reason)
            }
            Status::Unsupported { reason } => format!("cannot show an input satisfies the requires of {}: {}", r.ob.fn_name, reason),
        };
        out.push(spec_error(r.ob.at, msg));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::lower_spec;
    use crate::sexp::parse_all_spanned;

    fn structure_of(src: &str) -> Vec<String> {
        let (f, s) = parse_all_spanned(src).expect("parses");
        let m = lower_spec(&f, &s).expect("lowers");
        structure(&m).into_iter().map(|d| d.msg).collect()
    }

    const OBLIGATION: &str = "(defn f [x : i64] -> i64 (:effects []) (:ensures (> result x)))";
    const HARNESS: &str = "(defn main [] -> i64 (:effects []) (:budget (wall-ms 10)) (f 1))";

    #[test]
    fn a_spec_with_an_obligation_and_a_harness_is_well_formed() {
        assert_eq!(structure_of(&format!("{} {}", OBLIGATION, HARNESS)), Vec::<String>::new());
    }

    #[test]
    fn a_contract_may_not_use_functions_the_implementation_returns() {
        let of = |ret: &str, clause: &str| {
            structure_of(&format!("(defn f [g : (Fn [i64] i64)] -> {} (:effects []) (:ensures {})) {}", ret, clause, HARNESS))
        };
        for (ret, clause) in [("(Fn [i64] i64)", "(= (result 1) 1)"), ("(Vec (Fn [i64] i64))", "(= ((get result 0) 1) 1)")] {
            let errors = of(ret, clause);
            assert!(errors.len() == 1 && errors[0].contains("the result of f holds functions"), "{:?}", errors);
        }
        assert_eq!(of("(Fn [i64] i64)", "(= (g 1) (g 1))"), Vec::<String>::new());
        assert_eq!(of("i64", "(= result (g 1))"), Vec::<String>::new());
    }

    #[test]
    fn a_spec_calls_what_has_requires_only_where_a_vc_proves_them() {
        let of = |body: &str| {
            let f = "(defn f [x : i64] -> i64 (:effects []) (:requires (> x 0)))";
            structure_of(&format!("{} (defn main [] -> i64 (:effects []) (:budget (wall-ms 10)) {})", f, body))
        };
        assert_eq!(of("(f 1)"), Vec::<String>::new());
        for body in ["(let [g f] (g 0))", "(len (map f [0]))", "(len (map (fn [x] (f x)) [0]))"] {
            let errors = of(body);
            assert!(
                errors.len() == 1 && errors[0].contains("f has requires, so a spec may not use it as a value"),
                "{}: {:?}",
                body,
                errors
            );
        }
    }

    #[test]
    fn a_spec_needs_a_harness_with_a_positive_budget() {
        assert!(structure_of(OBLIGATION)[0].contains("needs a harness"));
        let empty = HARNESS.replace("(:budget (wall-ms 10))", "(:budget)");
        assert!(structure_of(&format!("{} {}", OBLIGATION, empty))[0].contains("needs (:budget (wall-ms N))"));
        let zero = HARNESS.replace("10", "0");
        assert!(structure_of(&format!("{} {}", OBLIGATION, zero))[0].contains("N > 0"));
    }

    #[test]
    fn a_spec_needs_an_obligation_with_declared_effects() {
        let fixed_only = "(defn main [] -> i64 (:effects []) (:budget (wall-ms 10)) 1)";
        assert!(structure_of(fixed_only)[0].contains("without a body"));
        let undeclared = OBLIGATION.replace("(:effects []) ", "");
        assert!(structure_of(&format!("{} {}", undeclared, HARNESS))[0].contains("needs (:effects"));
    }

    #[test]
    fn a_contract_may_not_refer_to_an_obligation() {
        let g = "(defn g [x : i64] -> i64 (:effects []) (:ensures (= result (f x))))";
        let found = structure_of(&format!("{} {} {}", OBLIGATION, g, HARNESS));
        assert_eq!(found.len(), 1);
        assert!(found[0].contains("reaches f via (f)"), "{:?}", found);
    }

    #[test]
    fn a_contract_may_not_reach_an_obligation_through_fixed_code() {
        let src = "(defn predicate [] -> Bool (:effects []))
                   (defn helper [] -> Bool (:effects []) (predicate))
                   (defn f [] -> i64 (:effects []) (:ensures (helper)))";
        let found = structure_of(&format!("{} {}", src, HARNESS.replace("(f 1)", "0")));
        assert_eq!(found.len(), 1, "{:?}", found);
        assert!(found[0].contains("reaches predicate via (helper predicate)"), "{:?}", found);
    }

    #[test]
    fn an_empty_spec_and_a_harness_with_requires_are_defects() {
        assert!(structure_of("")[0].contains("an empty spec"));
        let with_requires = HARNESS.replace("(:budget", "(:requires true) (:budget");
        assert!(structure_of(&format!("{} {}", OBLIGATION, with_requires))[0].contains("may not have requires"));
    }
}
