//! Discharges obligations with a solver, summarizes the outcome, and turns
//! it into the level of each contract clause.
//!
//! An `ensures` clause is proved when every obligation that came from it
//! (the clause itself and the well-definedness of its expression) is proved.
//! A `requires` clause is proved when, at every place the program calls the
//! function, an obligation for that clause was generated and proved. A
//! function passed around as a value has call sites no obligation can see,
//! a call inside a lambda is proved only where the prover applied the
//! lambda, and `main` is called by the runtime, so their preconditions stay
//! checked.

use crate::ast::{Expr, ExprId, ExprKind, FnIdx, Module};
use crate::cache::Cache;
use crate::contracts::{ClauseLevels, Level};
use crate::sexp::Pos;
use crate::solver::{Outcome, Solver};
use crate::vc::{counterexample_sexp, recursive_sites, Goal, Obligation, Site, VcKind};
use std::time::Instant;

#[derive(Clone, Debug, PartialEq)]
pub enum Status {
    Proved,
    Failed { model: Vec<(String, String)> },
    Unknown { reason: String },
    Unsupported { reason: String },
}

pub struct VcResult {
    pub ob: Obligation,
    pub status: Status,
    pub ns: u128,
    pub cached: bool,
}

impl VcResult {
    pub fn to_sexp(&self) -> String {
        let cached = if self.cached { " :cached true" } else { "" };
        format!("{} {}{} :ms {})", self.ob.head_sexp(), self.status_sexp(), cached, crate::profile::ms(self.ns))
    }

    /// `:status failed :counterexample (x 0)`
    pub fn status_sexp(&self) -> String {
        match &self.status {
            Status::Proved => ":status proved".to_string(),
            Status::Failed { model } => format!(":status failed :counterexample {}", counterexample_sexp(model)),
            Status::Unknown { reason } => format!(":status unknown :reason {}", crate::sexp::quote_str(reason)),
            Status::Unsupported { reason } => format!(":status unsupported :reason {}", crate::sexp::quote_str(reason)),
        }
    }
}

fn from_outcome(o: Outcome) -> Status {
    match o {
        Outcome::Proved => Status::Proved,
        Outcome::Failed { model } => Status::Failed { model },
        Outcome::Unknown { reason } => Status::Unknown { reason },
    }
}

fn discharge_one(ob: Obligation, solver: &dyn Solver, cache: Option<&Cache>) -> VcResult {
    let t = Instant::now();
    let mut cached = false;
    let status = match &ob.goal {
        Goal::Unsupported(reason) => Status::Unsupported { reason: reason.clone() },
        Goal::Script(s) => {
            let fp = solver.fingerprint();
            match cache.and_then(|c| c.get(&fp, s)) {
                Some(o) => {
                    cached = true;
                    from_outcome(o)
                }
                None => match solver.check(s, &ob.inputs) {
                    Ok(o) => {
                        if let Some(c) = cache {
                            c.put(&fp, s, &o);
                        }
                        from_outcome(o)
                    }
                    Err(e) => Status::Unknown { reason: format!("could not run the solver: {}", e) },
                },
            }
        }
    };
    VcResult { ob, status, ns: t.elapsed().as_nanos(), cached }
}

/// Each obligation is a self-contained script, so they are solved on
/// `jobs` threads at once. Results keep the obligations' order.
pub fn discharge(obs: Vec<Obligation>, solver: &dyn Solver, cache: Option<&Cache>, jobs: usize) -> Vec<VcResult> {
    let n = obs.len();
    let queue = std::sync::Mutex::new(obs.into_iter().enumerate());
    let mut out: Vec<Option<VcResult>> = (0..n).map(|_| None).collect();
    let results = std::sync::Mutex::new(&mut out);
    std::thread::scope(|s| {
        for _ in 0..jobs.clamp(1, n.max(1)) {
            s.spawn(|| loop {
                let Some((i, ob)) = queue.lock().expect("no worker panics while holding the queue").next() else { return };
                let r = discharge_one(ob, solver, cache);
                results.lock().expect("no worker panics while holding the results")[i] = Some(r);
            });
        }
    });
    out.into_iter().map(|r| r.expect("every obligation was taken by a worker")).collect()
}

/// Obligations shown under `:slowest`.
const SLOWEST: usize = 3;

/// `(smt :vcs N :proved P ... :issues (...))`: everything not proved is listed.
pub fn summary_sexp(results: &[VcResult], total_ns: u128) -> String {
    let count = |f: fn(&Status) -> bool| results.iter().filter(|r| f(&r.status)).count();
    let failed = count(|s| matches!(s, Status::Failed { .. }));
    let mut slow: Vec<&VcResult> = results.iter().filter(|r| !r.cached && matches!(r.ob.goal, Goal::Script(_))).collect();
    slow.sort_by_key(|a| std::cmp::Reverse(a.ns));
    let slowest: Vec<String> =
        slow.iter().take(SLOWEST).map(|r| format!("({} {} {})", r.ob.fn_name, r.ob.kind.name(), crate::profile::ms(r.ns))).collect();
    let mut reproved: Vec<&str> = slow.iter().map(|r| r.ob.fn_name.as_str()).collect();
    reproved.sort_unstable();
    reproved.dedup();
    let mut s = format!(
        "(smt :status {} :vcs {} :proved {} :failed {} :unknown {} :unsupported {} :cached {} :ms {} :reproved ({}) :slowest ({})",
        if failed > 0 { "failed" } else { "ok" },
        results.len(),
        count(|s| *s == Status::Proved),
        failed,
        count(|s| matches!(s, Status::Unknown { .. })),
        count(|s| matches!(s, Status::Unsupported { .. })),
        results.iter().filter(|r| r.cached).count(),
        crate::profile::ms(total_ns),
        reproved.join(" "),
        slowest.join(" ")
    );
    let issues: Vec<&VcResult> = results.iter().filter(|r| r.status != Status::Proved).collect();
    if !issues.is_empty() {
        s += "\n    :issues (";
        for r in issues {
            s += &format!("\n      {}", r.to_sexp());
        }
        s += ")";
    }
    s + ")"
}

pub fn any_failed(results: &[VcResult]) -> bool {
    results.iter().any(|r| matches!(r.status, Status::Failed { .. }))
}

/// Direct call sites of each function, and where it is called in a way its
/// call sites' VCs do not cover: it is used as a value, or called inside a
/// lambda. A lambda's VCs hold only where the prover applied it, and the
/// lambda can be passed on and called with other arguments.
pub fn call_sites(m: &Module) -> (Vec<Vec<ExprId>>, Vec<Vec<Pos>>) {
    let mut calls = vec![Vec::new(); m.fns.len()];
    let mut uncovered = vec![Vec::new(); m.fns.len()];
    let mut stack: Vec<(&Expr, bool)> = m.fns.iter().flat_map(|d| d.exprs()).map(|e| (e, false)).collect();
    while let Some((e, in_lambda)) = stack.pop() {
        match &e.kind {
            ExprKind::Call(head, args) if matches!(head.kind, ExprKind::Global(_)) => {
                let ExprKind::Global(f) = head.kind else { unreachable!() };
                calls[f].push(e.id);
                if in_lambda {
                    uncovered[f].push(e.at);
                }
                stack.extend(args.iter().map(|a| (a, in_lambda)));
            }
            ExprKind::Global(f) => uncovered[*f].push(e.at),
            ExprKind::Lambda(..) => stack.extend(e.children().into_iter().map(|c| (c, true))),
            _ => stack.extend(e.children().into_iter().map(|c| (c, in_lambda))),
        }
    }
    (calls, uncovered)
}

/// For each recursive function, whether it is proved to return if the
/// functions passed to it do (`None` for the others). That takes a proved
/// `decreases` VC at every recursive reference in it and in every recursive
/// function it reaches: its partners in mutual recursion, and any it calls,
/// whose `ensures` its own VCs assume. Like the other VCs, these rest on the
/// contracts that are not proved being checked at run time. The obligations
/// of a spec are taken to return.
pub fn termination(m: &Module, results: &[VcResult]) -> Vec<Option<bool>> {
    let g = m.call_graph();
    let proved = |r: &VcResult| r.status == Status::Proved;
    let decreases = |f: FnIdx| {
        let d = &m.fns[f];
        d.spec.decreases.is_some()
            && results.iter().filter(|r| r.ob.fn_name == d.name && r.ob.site == Site::Decreases).all(proved)
            && recursive_sites(m, &g, f).iter().all(|s| {
                let mut vcs = results.iter().filter(|r| r.ob.expr == s.expr && matches!(r.ob.kind, VcKind::Decreases { .. })).peekable();
                vcs.peek().is_some() && vcs.all(proved)
            })
    };
    let fine = g.all_reached(|f| !g.recursive(f) || m.fns[f].is_obligation() || decreases(f));
    fine.into_iter().enumerate().map(|(f, fine)| g.recursive(f).then_some(fine)).collect()
}

pub fn levels(m: &Module, results: &[VcResult]) -> ClauseLevels {
    let proved = |rs: &mut dyn Iterator<Item = &VcResult>| {
        let mut any = false;
        for r in rs {
            if r.status != Status::Proved {
                return false;
            }
            any = true;
        }
        any
    };
    let of_fn = |f: FnIdx| results.iter().filter(move |r| r.ob.fn_name == m.fns[f].name);
    let (calls, uncovered) = call_sites(m);
    let level = |ok: bool| if ok { Level::Proved } else { Level::RuntimeChecked };

    let ensures = (0..m.fns.len())
        .map(|f| {
            (0..m.fns[f].spec.ensures.len())
                .map(|c| {
                    let has_goal = of_fn(f).any(|r| r.ob.kind == VcKind::Ensures { index: c });
                    level(has_goal && proved(&mut of_fn(f).filter(|r| r.ob.site == Site::Ensures(c))))
                })
                .collect()
        })
        .collect();

    let requires = (0..m.fns.len())
        .map(|f| {
            let d = &m.fns[f];
            (0..d.spec.requires.len())
                .map(|c| {
                    let own_ok = of_fn(f).filter(|r| r.ob.site == Site::Requires(c)).all(|r| r.status == Status::Proved);
                    let kind = VcKind::Requires { callee: d.name.clone(), index: c };
                    let every_site = !calls[f].is_empty()
                        && calls[f].iter().all(|site| proved(&mut results.iter().filter(|r| r.ob.expr == *site && r.ob.kind == kind)));
                    level(d.name != "main" && uncovered[f].is_empty() && own_ok && every_site)
                })
                .collect()
        })
        .collect();
    ClauseLevels { requires, ensures }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::lower;
    use crate::contracts::{Checks, Mode};
    use crate::sexp::parse_all_spanned;
    use crate::solver::Z3;

    fn levels_of(src: &str) -> Option<(Module, ClauseLevels)> {
        let z3 = Z3::find_for_test(5000)?;
        let (f, s) = parse_all_spanned(src).unwrap();
        let m = lower(&f, &s).unwrap();
        let ty = crate::types::check(&m).unwrap();
        let results = discharge(crate::vc::generate(&m, &ty), &z3, None, 4);
        let l = levels(&m, &results);
        Some((m, l))
    }

    fn names(ls: &[Level]) -> Vec<&'static str> {
        ls.iter().map(|l| l.name()).collect()
    }

    #[test]
    fn msort_is_proved_entirely() {
        let Some((m, l)) = levels_of(include_str!("../examples/msort.wrt")) else { return };
        let (merge, msort, gen) = (m.index["merge"], m.index["msort"], m.index["gen"]);
        assert_eq!(names(&l.requires[merge]), ["proved", "proved"]);
        assert_eq!(names(&l.ensures[merge]), ["proved"; 4]);
        assert_eq!(names(&l.ensures[msort]), ["proved"; 3]);
        assert_eq!(names(&l.requires[gen]), ["proved"; 4]);
        assert_eq!(names(&l.ensures[gen]), ["proved"]);
    }

    /// An `all?` over a `slice` or `rest` ranges over the indices of the
    /// vector under it, so facts about the halves reach the whole vector.
    #[test]
    fn an_all_over_the_parts_proves_the_whole_and_no_more() {
        let argmax = |pick: &str, right: &str| {
            format!(
                "(defn am [xs : (Vec i64)] -> i64
                   (:requires (not (empty? xs)))
                   (:ensures (>= result 0) (< result (len xs)) (all? (fn [x] (<= x (get xs result))) xs))
                   (:decreases (len xs))
                   (let [n (len xs)]
                     (if (= n 1) 0
                       (let [mid (/ n 2) a (am (slice xs 0 mid)) b {}]
                         (if {} a b)))))",
                right, pick
            )
        };
        let good = argmax("(>= (get xs a) (get xs b))", "(+ mid (am (slice xs mid n)))");
        let Some((m, l)) = levels_of(&good) else { return };
        assert_eq!(names(&l.ensures[m.index["am"]]), ["proved"; 3]);
        // The smaller of the two, and the right half's index without its offset.
        for wrong in [
            argmax("(<= (get xs a) (get xs b))", "(+ mid (am (slice xs mid n)))"),
            argmax("(>= (get xs a) (get xs (+ mid b)))", "(am (slice xs mid n))"),
        ] {
            let Some((m, l)) = levels_of(&wrong) else { return };
            assert_ne!(names(&l.ensures[m.index["am"]])[2], "proved", "{}", wrong);
        }
        let by_rest = |pick: &str| {
            format!(
                "(defn am [xs : (Vec i64)] -> i64
                   (:requires (not (empty? xs)))
                   (:ensures (>= result 0) (< result (len xs)) (all? (fn [x] (<= x (get xs result))) xs))
                   (:decreases (len xs))
                   (if (= (len xs) 1) 0
                     (let [b (+ 1 (am (rest xs)))] {})))",
                pick
            )
        };
        let Some((m, l)) = levels_of(&by_rest("(if (>= (get xs 0) (get xs b)) 0 b)")) else { return };
        assert_eq!(names(&l.ensures[m.index["am"]]), ["proved"; 3]);
        // Never looks at the first element.
        let Some((m, l)) = levels_of(&by_rest("b")) else { return };
        assert_ne!(names(&l.ensures[m.index["am"]])[2], "proved");
    }

    #[test]
    fn a_precondition_stays_checked_when_any_caller_is_unproved() {
        let src = "(defn pos [x : i64] -> i64 (:requires (> x 0)) x)
                   (defn a [] -> i64 (pos 1))
                   (defn b [y : i64] -> i64 (pos y))";
        let Some((m, l)) = levels_of(src) else { return };
        assert_eq!(names(&l.requires[m.index["pos"]]), ["runtime-checked"]);
        let Some((m, l)) = levels_of(&src.replace("(pos y)", "(pos 2)")) else { return };
        assert_eq!(names(&l.requires[m.index["pos"]]), ["proved"]);
    }

    #[test]
    fn functions_passed_as_values_and_main_keep_their_preconditions() {
        let src = "(defn pos [x : i64] -> i64 (:requires (> x 0)) x)
                   (defn a [] -> (Vec i64) (map pos [1 2]))
                   (defn main [] -> i64 (:requires (> 1 0)) (pos 1))";
        let Some((m, l)) = levels_of(src) else { return };
        assert_eq!(names(&l.requires[m.index["pos"]]), ["runtime-checked"]);
        assert_eq!(names(&l.requires[m.index["main"]]), ["runtime-checked"]);
    }

    #[test]
    fn a_call_inside_a_closure_keeps_the_callee_precondition() {
        // The VC for (pos y) holds for y = 5 only; app calls g with -5.
        let src = "(defn pos [x : i64] -> i64 (:requires (> x 0)) x)
                   (defn app [f : (Fn [i64] i64) y : i64] -> i64 (f y))
                   (defn main [] -> i64 (let [g (fn [y] (pos y))] (do (g 5) (app g -5))))";
        let Some((m, l)) = levels_of(src) else { return };
        assert_eq!(names(&l.requires[m.index["pos"]]), ["runtime-checked"]);
    }

    #[test]
    fn modes_select_which_clauses_to_check() {
        let Some((m, l)) = levels_of(include_str!("../examples/msort.wrt")) else { return };
        assert_eq!(Checks::new(&m, Mode::Runtime, Some(&l)).count(), (14, 0));
        assert_eq!(Checks::new(&m, Mode::Auto, Some(&l)).count(), (0, 14));
        assert_eq!(Checks::new(&m, Mode::Auto, None).count(), (14, 0));
        assert_eq!(Checks::new(&m, Mode::Off, Some(&l)).count(), (0, 14));
    }
}
