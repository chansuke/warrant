//! Machine-readable profiling. Everything is emitted as S-expressions with
//! unit-suffixed keys (`wall-ms`, `incl-ms`) so agents can parse it directly.

use crate::builtin::Builtin;
use crate::sexp::quote_str;
use std::collections::HashMap;
use std::time::Instant;

#[derive(Default)]
pub struct FnStat {
    pub calls: u64,
    /// Inclusive time, counted only at the outermost active call (no double
    /// counting under recursion).
    pub incl_ns: u128,
    /// Time in the function's own body and contracts, excluding callees.
    pub self_ns: u128,
    active: u32,
}

#[derive(Default)]
pub struct ClauseStat {
    pub checks: u64,
    pub ns: u128,
}

/// A clause as `check` numbers it: function, `requires` or `ensures`, index.
pub type ClauseKey = (String, &'static str, usize);

#[derive(Default)]
pub struct Profiler {
    pub enabled: bool,
    pub fns: HashMap<String, FnStat>,
    pub calls: u64,
    pub closure_calls: u64,
    pub builtin_calls: u64,
    pub max_depth: usize,
    pub vec_allocs: u64,
    pub vec_elems: u64,
    pub contract_checks: u64,
    pub contract_ns: u128,
    pub clauses: HashMap<ClauseKey, ClauseStat>,
    /// Indexed by `Builtin as usize`.
    pub builtins: Vec<u64>,
    /// Arguments evaluated in a forked task (M2-5).
    pub forks: u64,
    /// Open calls: when each started, and its time so far outside its body.
    frames: Vec<(Instant, Span)>,
    /// The same for the code outside any open call: in a forked task, the
    /// arguments it evaluates for its caller.
    outer: Span,
}

/// What to take off, and add to, an open call's wall time to get its self
/// time.
#[derive(Default)]
struct Span {
    /// Time in its callees, and in the forks it waited on.
    callees: u128,
    /// Time its own code took in forks, on every thread.
    credit: u128,
}

impl Span {
    /// The self time of a call that took `wall_ns`.
    fn self_ns(&self, wall_ns: u128) -> u128 {
        (wall_ns + self.credit).saturating_sub(self.callees)
    }
}

/// One fork's times, for `Profiler::merge`.
pub struct ForkTimes {
    /// The open call's `callees` before the fork.
    pub before: u128,
    /// From the fork to the join.
    pub wall_ns: u128,
    /// Evaluating the earlier arguments, and the later ones in the task.
    pub mine_ns: u128,
    pub theirs_ns: u128,
}

impl Profiler {
    pub fn new(enabled: bool) -> Self {
        Profiler { enabled, builtins: vec![0; Builtin::ALL.len()], ..Default::default() }
    }

    pub fn builtin(&mut self, b: Builtin) {
        self.builtin_calls += 1;
        if self.enabled {
            self.builtins[b as usize] += 1;
        }
    }

    pub fn clause(&mut self, f: &str, which: &'static str, index: usize, ns: u128) {
        let s = self.clauses.entry((f.to_string(), which, index)).or_default();
        s.checks += 1;
        s.ns += ns;
    }

    pub fn enter(&mut self, name: &str, depth: usize) {
        self.calls += 1;
        if depth > self.max_depth {
            self.max_depth = depth;
        }
        if !self.enabled {
            return;
        }
        match self.fns.get_mut(name) {
            Some(s) => {
                s.calls += 1;
                s.active += 1;
            }
            None => {
                self.fns.insert(name.to_string(), FnStat { calls: 1, active: 1, ..Default::default() });
            }
        }
        self.frames.push((Instant::now(), Span::default()));
    }

    pub fn exit(&mut self, name: &str) {
        let Some((start, span)) = self.frames.pop() else { return };
        let ns = start.elapsed().as_nanos();
        self.span().callees += ns;
        if let Some(s) = self.fns.get_mut(name) {
            s.active -= 1;
            s.self_ns += span.self_ns(ns);
            if s.active == 0 {
                s.incl_ns += ns;
            }
        }
    }

    fn span(&mut self) -> &mut Span {
        match self.frames.last_mut() {
            Some((_, span)) => span,
            None => &mut self.outer,
        }
    }

    /// The open call's time in callees so far, for `ForkTimes::before`.
    pub fn callees(&mut self) -> u128 {
        self.span().callees
    }

    /// The profiler of a forked task. Functions open here stay open there,
    /// so a task's calls of them do not count as outermost calls again.
    pub fn fork(&self) -> Profiler {
        let mut p = Profiler::new(self.enabled);
        for (name, s) in &self.fns {
            if s.active > 0 {
                p.fns.insert(name.clone(), FnStat { active: s.active, ..Default::default() });
            }
        }
        p
    }

    /// Adds a forked task's counts and times. The open call's self time
    /// leaves out the wait for the join and takes in what its own code did
    /// on both sides, so with tasks on other threads self times and the
    /// inclusive times of callees add up CPU time.
    pub fn merge(&mut self, task: Profiler, t: &ForkTimes) {
        self.calls += task.calls;
        self.closure_calls += task.closure_calls;
        self.builtin_calls += task.builtin_calls;
        self.max_depth = self.max_depth.max(task.max_depth);
        self.vec_allocs += task.vec_allocs;
        self.vec_elems += task.vec_elems;
        self.contract_checks += task.contract_checks;
        self.contract_ns += task.contract_ns;
        self.forks += task.forks;
        for (b, n) in self.builtins.iter_mut().zip(&task.builtins) {
            *b += n;
        }
        for (k, c) in task.clauses {
            let s = self.clauses.entry(k).or_default();
            s.checks += c.checks;
            s.ns += c.ns;
        }
        for (name, t) in task.fns {
            let s = self.fns.entry(name).or_default();
            s.calls += t.calls;
            s.incl_ns += t.incl_ns;
            s.self_ns += t.self_ns;
        }
        let span = self.span();
        let mine = t.mine_ns.saturating_sub(span.callees.saturating_sub(t.before));
        let theirs = (t.theirs_ns + task.outer.credit).saturating_sub(task.outer.callees);
        span.callees = t.before + t.wall_ns;
        span.credit += mine + theirs;
    }

    pub fn vec_alloc(&mut self, elems: usize) {
        self.vec_allocs += 1;
        self.vec_elems += elems as u64;
    }
}

/// Rows shown per section of the report.
const HOT: usize = 5;

/// CPU time used so far by the threads of this process that are alive, from
/// Linux's `/proc/self/task/*/schedstat`. `None` where that is not there.
pub fn cpu_ns() -> Option<u128> {
    let mut total = None;
    for task in std::fs::read_dir("/proc/self/task").ok()? {
        // A thread that ended after it was listed has no file to read.
        let Ok(stat) = std::fs::read_to_string(task.ok()?.path().join("schedstat")) else { continue };
        total = Some(total.unwrap_or(0) + stat.split_whitespace().next()?.parse::<u128>().ok()?);
    }
    total
}

/// The load average over the last minute, from Linux's `/proc/loadavg`.
/// `None` where that is not there.
pub fn load_average() -> Option<f64> {
    std::fs::read_to_string("/proc/loadavg").ok()?.split_whitespace().next()?.parse().ok()
}

pub fn ms(ns: u128) -> String {
    format!("{:.3}", ns as f64 / 1e6)
}

pub struct RunInfo<'a> {
    pub wall_ns: u128,
    pub threads: usize,
    /// CPU time of the process's threads during the run, when the system
    /// reports it (`cpu_ns`).
    pub cpu_ns: Option<u128>,
    /// The mode and what it erased: `auto :checked 2 :erased 12 ...`.
    pub contracts: &'a str,
    /// `None` when run with `--no-typecheck`.
    pub types_ns: Option<u128>,
}

pub fn report(file: &str, status: &str, parse_ns: u128, run: &RunInfo<'_>, p: &Profiler) -> String {
    let mut s = String::from("(report\n");
    s += &format!("  (file {})\n  (status {})\n", quote_str(file), status);
    let types = match run.types_ns {
        Some(ns) => format!("(types :status ok :ms {})", ms(ns)),
        None => "(types :status skipped)".into(),
    };
    s += &format!("  (check (parse-ms {}) {} (effects :status ok))\n", ms(parse_ns), types);
    s += &format!(
        "  (run (wall-ms {}){} (threads {}) (forks {}) (contracts {})\n       (calls {}) (closure-calls {}) (builtin-calls {}) (max-depth {})\n       (vec-allocs {}) (vec-elems {}) (contract-checks {}) (contract-ms {}))\n",
        ms(run.wall_ns),
        run.cpu_ns.map(|ns| format!(" (cpu-ms {})", ms(ns))).unwrap_or_default(),
        run.threads,
        p.forks,
        run.contracts,
        p.calls,
        p.closure_calls,
        p.builtin_calls,
        p.max_depth,
        p.vec_allocs,
        p.vec_elems,
        p.contract_checks,
        ms(p.contract_ns)
    );
    let pct = |ns: u128, of: u128| if of > 0 { ns as f64 * 100.0 / of as f64 } else { 0.0 };
    let mut hot: Vec<_> = p.fns.iter().collect();
    hot.sort_by(|a, b| b.1.incl_ns.cmp(&a.1.incl_ns).then(a.0.cmp(b.0)));
    s += "  (hot";
    for (name, st) in hot.iter().take(HOT) {
        s += &format!(
            "\n    ({} :calls {} :incl-ms {} :self-ms {} :pct {:.1})",
            name,
            st.calls,
            ms(st.incl_ns),
            ms(st.self_ns),
            pct(st.incl_ns, run.wall_ns)
        );
    }
    s += ")\n  (clauses";
    let mut clauses: Vec<_> = p.clauses.iter().collect();
    clauses.sort_by(|a, b| b.1.ns.cmp(&a.1.ns).then(a.0.cmp(b.0)));
    for ((f, which, i), st) in clauses.iter().take(HOT) {
        s += &format!(
            "\n    ({} {} {} :checks {} :ms {} :pct-of-contracts {:.1})",
            f,
            which,
            i,
            st.checks,
            ms(st.ns),
            pct(st.ns, p.contract_ns)
        );
    }
    s += ")\n  (builtins";
    let mut used: Vec<(Builtin, u64)> = Builtin::ALL.iter().map(|b| (*b, p.builtins[*b as usize])).filter(|(_, n)| *n > 0).collect();
    used.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.name().cmp(b.0.name())));
    for (b, n) in used.iter().take(HOT * 2) {
        s += &format!(" ({} {})", b.name(), n);
    }
    s += "))";
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A call that spent 10 ns in a callee, then forked: 100 ns of callees
    /// and 30 of its own work before the split, and 100 and 40 after it.
    #[test]
    fn self_time_takes_in_own_work_on_both_sides_of_a_fork() {
        let mut p = Profiler::new(true);
        p.outer.callees = 10;
        let before = p.callees();
        let mut task = p.fork();
        task.outer.callees = 100;
        p.outer.callees += 100;
        p.merge(task, &ForkTimes { before, wall_ns: 140, mine_ns: 130, theirs_ns: 140 });
        assert_eq!((p.outer.callees, p.outer.credit), (150, 70));
        // Outside the fork it took 5 ns of its own and 10 in the callee.
        // Taking all 210 ns of callees off the 155 would leave none.
        assert_eq!(p.outer.self_ns(155), 75);
    }

    /// A thread can end between the listing and the read of its time.
    #[test]
    fn cpu_time_is_read_while_threads_end() {
        if cpu_ns().is_none() {
            return;
        }
        let done = std::sync::atomic::AtomicBool::new(false);
        let missing = std::thread::scope(|s| {
            for _ in 0..4 {
                s.spawn(|| {
                    while !done.load(std::sync::atomic::Ordering::Relaxed) {
                        std::thread::scope(|s| {
                            s.spawn(|| ());
                        });
                    }
                });
            }
            let missing = (0..2000).filter(|_| cpu_ns().is_none()).count();
            done.store(true, std::sync::atomic::Ordering::Relaxed);
            missing
        });
        assert_eq!(missing, 0);
    }

    /// A task that forks again hands on the credit of the inner fork.
    #[test]
    fn self_time_takes_in_own_work_of_nested_forks() {
        let mut p = Profiler::new(true);
        let mut task = p.fork();
        let mut inner = task.fork();
        inner.outer.callees = 20;
        task.merge(inner, &ForkTimes { before: 0, wall_ns: 50, mine_ns: 30, theirs_ns: 50 });
        // 30 ns of its own in each half of the inner fork, and 10 around it.
        p.merge(task, &ForkTimes { before: 0, wall_ns: 60, mine_ns: 0, theirs_ns: 60 });
        assert_eq!(p.outer.self_ns(60), 70);
    }
}
