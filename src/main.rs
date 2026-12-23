//! `warrant` CLI. Every output, including errors, is an S-expression on stdout
//! so an agent loop can parse it without scraping.
//!
//! Exit codes: 0 ok, 1 runtime/contract/effect error or failed check,
//! 2 parse/load/usage error, 3 performance budget exceeded, 101 internal error
//! (a panic). `diag::ErrorKind::exit_code` decides 1, 2 and 101.

use std::time::Instant;
use warrant::ast::{self, Module};
use warrant::cache::Cache;
use warrant::conform::{self, Issue, Judged, Protocol};
use warrant::contracts::{Checks, ClauseLevels, Level, Mode};
use warrant::diag::{Diag, ErrorKind};
use warrant::diag::{EXIT_INCONCLUSIVE, EXIT_OVER_BUDGET};
use warrant::ir::Program;
use warrant::profile::{self, ms, RunInfo};
use warrant::rt::{Interp, Pool};
use warrant::sexp::{self, quote_str, Sexp, SpanTree};
use warrant::solver::Z3;
use warrant::types::TypeInfo;
use warrant::verify::VcResult;
use warrant::{effects, spec, specdiff, types, vc, verify, wisp};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    report_panics_as_internal_errors();
    // Tree-walking recursion is deep; give it room.
    let child = std::thread::Builder::new().stack_size(1 << 30).spawn(move || real_main(args)).expect("spawn main thread");
    std::process::exit(child.join().unwrap_or(ErrorKind::Internal.exit_code()));
}

/// A panic is a bug, but stdout must still parse: print it as
/// `(error :kind internal ...)` and keep Rust's report on stderr.
fn report_panics_as_internal_errors() {
    let rust_report = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        let payload = info.payload();
        let msg =
            payload.downcast_ref::<&str>().copied().or_else(|| payload.downcast_ref::<String>().map(String::as_str)).unwrap_or("panic");
        let at = info.location().map_or(String::new(), |l| format!(" :at {}", quote_str(&format!("{}:{}", l.file(), l.line()))));
        println!("(error :kind {} :msg {}{})", ErrorKind::Internal, quote_str(msg), at);
        rust_report(info);
    }));
}

const USAGE: &str = "usage: warrant <command> FILE [options]
  run   FILE [--report] [--contracts auto|runtime|off] [--no-typecheck] [--threads N]
                                                 run (defn main [] ...)
  check FILE                                     parse, load, type-check, prove contracts with z3;
                                                 FILE ending in .spec.wrt or .spec.wisp is checked as a spec
  fmt   FILE [--to wisp|sexp]                    convert between canonical S-expr and the Wisp view
  bench FILE [-n N] [--contracts auto|runtime|off] [--no-typecheck] [--threads N] [--scaling]
                                                 time main N times; enforce (:budget (wall-ms N)) on main
                                                 --scaling: time 1, 2, 4, ... and N threads in turn;
                                                 the pools stay up together, about 2N threads
  spec-diff OLD NEW [--no-smt] [--timeout-ms N]  list spec changes; exit 1 if a contract was weakened,
                                                 or a body changed in a spec file (.spec.wrt, .spec.wisp)
  conform SPEC IMPL [--threads N] [--load-max L] [--attempts N] [--wait-s N]
                                                 judge whether IMPL conforms to the spec file SPEC: exit 0 if so,
                                                 1 if not, 3 over the budget, 4 if the load average stayed above L
                                                 (default: cores / 4) in N attempts (3), --wait-s (30) apart;
                                                 no proof cache unless --cache-dir is given
  reject SPEC BAD                                run BAD, a wrong implementation with a main that shows it: exit 0
                                                 if an ensures of the spec file SPEC rules it out, 1 if not
Proof options (check, conform, and run/bench with --contracts auto, the default):
  --timeout-ms N (per VC, default 2000)  --jobs N (default: all cores)  --no-cache
  --cache-dir D (default: $XDG_CACHE_HOME/warrant/proofs or ~/.cache/warrant/proofs)
--threads N (default: all cores, at most 1024) runs calls of pure functions in parallel; 1 runs on one thread.
--no-contracts is --contracts off. FILE ending in .wisp is read as the Wisp view; anything else as canonical S-expr (.wrt).";

/// The options each command takes. `true` marks one that takes a value.
/// `opt_value` and flag lookups read only what `check_opts` let through, so a
/// new option goes here first.
const PROOF_OPTS: &[(&str, bool)] = &[("--timeout-ms", true), ("--jobs", true), ("--no-cache", false), ("--cache-dir", true)];
const RUN_OPTS: &[(&str, bool)] =
    &[("--report", false), ("--contracts", true), ("--no-contracts", false), ("--no-typecheck", false), ("--threads", true)];
const BENCH_OPTS: &[(&str, bool)] =
    &[("-n", true), ("--contracts", true), ("--no-contracts", false), ("--no-typecheck", false), ("--threads", true), ("--scaling", false)];
const FMT_OPTS: &[(&str, bool)] = &[("--to", true)];
const CONFORM_OPTS: &[(&str, bool)] = &[("--threads", true), ("--load-max", true), ("--attempts", true), ("--wait-s", true)];
const SPEC_DIFF_OPTS: &[(&str, bool)] = &[("--no-smt", false), ("--timeout-ms", true)];

fn known_opts(cmd: &str) -> Vec<(&'static str, bool)> {
    let own: &[(&str, bool)] = match cmd {
        "run" => RUN_OPTS,
        "bench" => BENCH_OPTS,
        "fmt" => FMT_OPTS,
        "spec-diff" => SPEC_DIFF_OPTS,
        "conform" => CONFORM_OPTS,
        _ => &[],
    };
    let proof: &[(&str, bool)] = if matches!(cmd, "run" | "check" | "bench" | "conform") { PROOF_OPTS } else { &[] };
    own.iter().chain(proof).copied().collect()
}

/// Rejects an option `cmd` does not take, and a value option at the end.
fn check_opts(cmd: &str, opts: &[String]) -> Result<(), i32> {
    let known = known_opts(cmd);
    let mut i = 0;
    while i < opts.len() {
        match known.iter().find(|(name, _)| *name == opts[i]) {
            None => {
                let names: Vec<&str> = known.iter().map(|(name, _)| *name).collect();
                return Err(usage_error(&format!("unknown option {} for {}; known: {}", opts[i], cmd, names.join(" "))));
            }
            Some((name, true)) if i + 1 == opts.len() => return Err(usage_error(&format!("{} needs a value", name))),
            Some((_, takes_value)) => i += if *takes_value { 2 } else { 1 },
        }
    }
    Ok(())
}

/// Each option with its value, read the way `check_opts` reads them, so a
/// value that looks like an option (`--cache-dir --scaling`) stays a value.
fn parsed(opts: &[String]) -> Vec<(&str, Option<&str>)> {
    let tables = [PROOF_OPTS, RUN_OPTS, BENCH_OPTS, FMT_OPTS, SPEC_DIFF_OPTS, CONFORM_OPTS];
    let takes_value = |o: &str| tables.iter().flat_map(|t| t.iter()).any(|(name, v)| *name == o && *v);
    let mut out = Vec::new();
    let mut i = 0;
    while i < opts.len() {
        let value = if takes_value(&opts[i]) { opts.get(i + 1).map(String::as_str) } else { None };
        out.push((opts[i].as_str(), value));
        i += if value.is_some() { 2 } else { 1 };
    }
    out
}

fn opt_value<'a>(opts: &'a [String], key: &str) -> Option<&'a str> {
    parsed(opts).into_iter().find(|(name, _)| *name == key).and_then(|(_, v)| v)
}

fn flag(opts: &[String], key: &str) -> bool {
    parsed(opts).iter().any(|(name, v)| *name == key && v.is_none())
}

/// Prints `(error :kind K :msg M)` and returns the exit code `K` stands for.
fn error(kind: ErrorKind, msg: &str) -> i32 {
    println!("(error :kind {} :msg {})", kind, quote_str(msg));
    kind.exit_code()
}

fn usage_error(msg: &str) -> i32 {
    error(ErrorKind::Usage, msg)
}

/// A positive integer option, or its default.
fn positive(opts: &[String], key: &str, default: u64) -> Result<u64, i32> {
    match opt_value(opts, key).map(str::parse::<u64>) {
        None => Ok(default),
        Some(Ok(n)) if n > 0 => Ok(n),
        Some(_) => Err(usage_error(&format!("{} must be a positive integer", key))),
    }
}

struct Source {
    forms: Vec<Sexp>,
    spans: Vec<SpanTree>,
    parse_ns: u128,
}

fn read_forms(path: &str) -> Result<Source, i32> {
    parse_file(path).map_err(|(error, kind)| {
        println!("{}", error);
        kind.exit_code()
    })
}

/// The forms of a file, or the `(error ...)` to print and its kind.
fn parse_file(path: &str) -> Result<Source, (String, ErrorKind)> {
    let src = std::fs::read_to_string(path)
        .map_err(|e| (format!("(error :kind {} :msg {})", ErrorKind::Io, quote_str(&e.to_string())), ErrorKind::Io))?;
    let t = Instant::now();
    let r = if path.ends_with(".wisp") { wisp::parse_spanned(&src) } else { sexp::parse_all_spanned(&src) };
    let parse_ns = t.elapsed().as_nanos();
    match r {
        Ok((forms, spans)) => Ok(Source { forms, spans, parse_ns }),
        Err(e) => Err((e.to_sexp(), ErrorKind::Parse)),
    }
}

/// `spec`: read a spec file, whose `defn`s may lack a body (D33).
fn load(src: &Source, spec: bool) -> Result<Module, i32> {
    let lower = if spec { ast::lower_spec } else { ast::lower };
    lower(&src.forms, &src.spans).map_err(|d| {
        println!("{}", d.to_sexp());
        d.kind.exit_code()
    })
}

/// `(types :status ok :ms T)` or the same with `:status error :errors (...)`.
fn section(name: &str, ns: u128, errors: &[Diag]) -> String {
    let status = if errors.is_empty() { "ok" } else { "error" };
    let mut s = format!("\n  ({} :status {} :ms {}", name, status, ms(ns));
    if !errors.is_empty() {
        s += " :errors (";
        for d in errors {
            s += &format!("\n    {}", d.to_sexp());
        }
        s += ")";
    }
    s + ")"
}

/// A cached `proved` erases a run-time check, so the cache must not come with
/// the source: a cloned repository could ship forged entries (D23). The
/// default lives in the user's own cache directory instead.
#[expect(clippy::disallowed_methods, reason = "the one place warrant reads its environment")]
fn default_cache_dir() -> Option<std::path::PathBuf> {
    let base = std::env::var_os("XDG_CACHE_HOME")
        .filter(|d| std::path::Path::new(d).is_absolute())
        .map(std::path::PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| std::path::Path::new(&h).join(".cache")))?;
    Some(base.join("warrant").join("proofs"))
}

struct Prover {
    z3: Option<Z3>,
    jobs: usize,
    cache: Option<Cache>,
}

impl Prover {
    fn from_opts(opts: &[String]) -> Result<Prover, i32> {
        let timeout_ms = positive(opts, "--timeout-ms", 2000)?;
        let cores = std::thread::available_parallelism().map_or(1, |n| n.get()) as u64;
        let jobs = positive(opts, "--jobs", cores)? as usize;
        let cache = if flag(opts, "--no-cache") {
            None
        } else {
            opt_value(opts, "--cache-dir").map(std::path::PathBuf::from).or_else(default_cache_dir).map(Cache::new)
        };
        Ok(Prover { z3: Z3::find(timeout_ms), jobs, cache })
    }

    /// `None` when there is no solver to run.
    fn prove(&self, m: &Module, info: &TypeInfo) -> Option<(Vec<VcResult>, u128)> {
        let z3 = self.z3.as_ref()?;
        let t = Instant::now();
        let results = verify::discharge(vc::generate(m, info), z3, self.cache.as_ref(), self.jobs);
        Some((results, t.elapsed().as_nanos()))
    }

    /// The `vacuous` VCs of a spec's obligations (`vc::vacuity`).
    fn vacuity(&self, m: &Module, info: &TypeInfo) -> Option<Vec<VcResult>> {
        let z3 = self.z3.as_ref()?;
        Some(verify::discharge(vc::vacuity(m, info), z3, self.cache.as_ref(), self.jobs))
    }
}

const NO_Z3: &str = "z3 not found on PATH";

/// What `run` and `bench` execute, and how its contracts were chosen.
struct Prepared {
    prog: Program,
    /// `auto :checked 2 :erased 12 :verify-ms 1.3`
    contracts: String,
    types_ns: Option<u128>,
}

/// Static checks, then the contract plan. Effects are always checked;
/// `--no-typecheck` skips types, and with them the proofs `auto` relies on.
fn prepare(m: &Module, opts: &[String]) -> Result<Prepared, i32> {
    let has = |f: &str| flag(opts, f);
    let mode = match (opt_value(opts, "--contracts"), has("--no-contracts")) {
        (None, true) => Mode::Off,
        (None, false) => Mode::Auto,
        (Some(s), _) => Mode::parse(s).ok_or_else(|| usage_error(&format!("unknown --contracts {}; use auto, runtime or off", s)))?,
    };
    let mut errors = effects::check(m).1;
    let (mut typed, mut types_ns) = (None, None);
    if !has("--no-typecheck") {
        let t = Instant::now();
        match types::check(m) {
            Ok(info) => typed = Some(info),
            Err(es) => errors.extend(es),
        }
        types_ns = Some(t.elapsed().as_nanos());
    }
    if let Some(code) = errors.iter().map(|d| d.kind.exit_code()).max() {
        for d in errors {
            println!("{}", d.to_sexp());
        }
        return Err(code);
    }
    let (mut levels, mut extra) = (None, String::new());
    if mode == Mode::Auto {
        match &typed {
            None => extra = format!(" :note {}", quote_str("no proofs without type checking")),
            Some(info) => match Prover::from_opts(opts)?.prove(m, info) {
                None => extra = format!(" :note {}", quote_str(NO_Z3)),
                Some((results, ns)) => {
                    levels = Some(verify::levels(m, &results));
                    extra = format!(" :verify-ms {}", ms(ns));
                }
            },
        }
    }
    let checks = Checks::new(m, mode, levels.as_ref());
    let (checked, erased) = checks.count();
    let contracts = format!("{} :checked {} :erased {}{}", mode.name(), checked, erased, extra);
    Ok(Prepared { prog: Program::new(m, &checks), contracts, types_ns })
}

/// `:level` for one function, with a per-clause breakdown when it has clauses.
fn level_sexp(levels: Option<&ClauseLevels>, f: usize, d: &ast::FnDecl) -> String {
    if d.is_obligation() {
        return ":level obligation".into();
    }
    if d.spec.requires.is_empty() && d.spec.ensures.is_empty() {
        return ":level unspecified".into();
    }
    let Some(l) = levels else { return ":level runtime-checked".into() };
    let all: Vec<Level> = l.requires[f].iter().chain(&l.ensures[f]).copied().collect();
    let level = if all.iter().all(|x| *x == Level::Proved) { Level::Proved } else { Level::RuntimeChecked };
    let names = |ls: &[Level]| ls.iter().map(|x| x.name()).collect::<Vec<_>>().join(" ");
    format!(":level {} :clauses (requires [{}] ensures [{}])", level.name(), names(&l.requires[f]), names(&l.ensures[f]))
}

fn check(path: &str, src: &Source, m: &Module, opts: &[String]) -> i32 {
    let is_spec = spec::is_spec_path(path);
    let view = wisp::print_all(&src.forms);
    let roundtrip_ok = matches!(wisp::parse(&view), Ok(back) if back == src.forms);
    let t = Instant::now();
    let typed = types::check(m);
    let types_ns = t.elapsed().as_nanos();
    let type_errors = typed.as_ref().err().cloned().unwrap_or_default();
    let t = Instant::now();
    let (fx, effect_errors) = effects::check(m);
    let effects_ns = t.elapsed().as_nanos();
    let prover = match Prover::from_opts(opts) {
        Ok(p) => p,
        Err(c) => return c,
    };
    let proved = typed.as_ref().ok().and_then(|info| prover.prove(m, info));
    let levels = proved.as_ref().map(|(results, _)| verify::levels(m, results));

    let mut s = format!(
        "(check\n  (file {})\n  (parse-ms {})\n  (roundtrip {})\n  (fns",
        quote_str(path),
        ms(src.parse_ns),
        if roundtrip_ok { "ok" } else { "fail" }
    );
    let termination = verify::termination(m, proved.as_ref().map_or(&[], |(results, _)| results));
    for (i, d) in m.fns.iter().enumerate() {
        let declared = d.spec.effects.as_ref().map_or("undeclared".into(), ast::effects_sexp);
        s += &format!(
            "\n    ({} :effects {} :inferred {} :requires {} :ensures {} {}{})",
            d.name,
            declared,
            ast::effects_sexp(&fx.set(i)),
            d.spec.requires.len(),
            d.spec.ensures.len(),
            level_sexp(levels.as_ref(), i, d),
            match termination[i] {
                Some(true) => " :termination proved",
                Some(false) => " :termination assumed",
                None => "",
            }
        );
    }
    s += ")";
    s += &section("types", types_ns, &type_errors);
    s += &section("effects", effects_ns, &effect_errors);
    s += "\n  ";
    let mut vcs_failed = false;
    match (&typed, &proved) {
        (Err(_), _) => s += "(smt :status skipped :reason \"type errors\")",
        (Ok(_), None) => s += &format!("(smt :status unavailable :reason {})", quote_str(NO_Z3)),
        (Ok(_), Some((results, ns))) => {
            vcs_failed = verify::any_failed(results);
            s += &verify::summary_sexp(results, *ns);
        }
    }
    let fine = roundtrip_ok && type_errors.is_empty() && effect_errors.is_empty();
    if is_spec {
        let mut issues = spec::structure(m);
        if let Ok(info) = &typed {
            let vacuity = prover.vacuity(m, info);
            let vcs = proved.as_ref().map(|(r, _)| r.as_slice()).zip(vacuity.as_deref());
            issues.extend(spec::proofs(m, vcs));
        }
        s += &format!("\n  (spec :status {}", if issues.is_empty() && fine { "ok" } else { "invalid" });
        if !issues.is_empty() {
            s += " :issues (";
            for d in &issues {
                s += &format!("\n    {}", d.to_sexp());
            }
            s += ")";
        }
        s += ")";
        // Every defect of a spec is the human's to fix: exit 2 (D37).
        let ok = fine && issues.is_empty();
        s += ")";
        println!("{}", s);
        return if ok { 0 } else { ErrorKind::Spec.exit_code() };
    }
    s += ")";
    println!("{}", s);
    if fine && !vcs_failed {
        0
    } else {
        1
    }
}

/// More threads than this is a mistake: each reserves a 1 GiB stack, and
/// starting 100,000 of them did not finish in two minutes.
const MAX_THREADS: u64 = 1024;

/// The pool `--threads` asks for, all cores by default.
fn threads(opts: &[String]) -> Result<usize, i32> {
    let cores = std::thread::available_parallelism().map_or(1, |n| n.get()) as u64;
    let threads = positive(opts, "--threads", cores.min(MAX_THREADS))?;
    if threads > MAX_THREADS {
        return Err(usage_error(&format!("--threads must be at most {}", MAX_THREADS)));
    }
    Ok(threads as usize)
}

fn pool(threads: usize) -> Result<Pool, i32> {
    Pool::new(threads).map_err(|e| {
        println!("{}", e.to_sexp());
        e.kind.exit_code()
    })
}

fn run(path: &str, src: &Source, m: &Module, opts: &[String]) -> i32 {
    let p = match prepare(m, opts) {
        Ok(p) => p,
        Err(c) => return c,
    };
    let pool = match threads(opts).and_then(pool) {
        Ok(pool) => pool,
        Err(c) => return c,
    };
    let report = flag(opts, "--report");
    let mut it = Interp::new(&p.prog, report);
    let cpu0 = profile::cpu_ns();
    let t = Instant::now();
    let r = pool.call_main(&mut it);
    let wall_ns = t.elapsed().as_nanos();
    let cpu_ns = cpu0.zip(profile::cpu_ns()).map(|(a, b)| b.saturating_sub(a));
    let code = match &r {
        Ok(v) => {
            println!("(result {})", p.prog.show(v));
            0
        }
        Err(e) => {
            println!("{}", e.to_sexp());
            e.kind.exit_code()
        }
    };
    if report {
        let status = if code == 0 { "ok" } else { "error" };
        let info = RunInfo { wall_ns, threads: pool.threads(), cpu_ns, contracts: &p.contracts, types_ns: p.types_ns };
        println!("{}", profile::report(path, status, src.parse_ns, &info, &it.prof));
    }
    code
}

fn bench(path: &str, m: &Module, opts: &[String]) -> i32 {
    let n = match positive(opts, "-n", 10) {
        Ok(n) => n as usize,
        Err(c) => return c,
    };
    let p = match prepare(m, opts) {
        Ok(p) => p,
        Err(c) => return c,
    };
    let most = match threads(opts) {
        Ok(t) => t,
        Err(c) => return c,
    };
    // 1, 2, 4, ... below `most`, then `most`.
    let scaling = flag(opts, "--scaling");
    let counts: Vec<usize> = if scaling {
        std::iter::successors(Some(1), |t| Some(t * 2)).take_while(|&t| t < most).chain([most]).collect()
    } else {
        vec![most]
    };
    let mut pools = Vec::with_capacity(counts.len());
    for &t in &counts {
        match pool(t) {
            Ok(pool) => pools.push(pool),
            Err(c) => return c,
        }
    }
    // Round 0 is a warm-up. Each round runs every pool once, starting from
    // the next one each time, so drift and a first-run penalty hit all.
    // Odd rounds go backwards, so no pool always runs right after the same
    // other one.
    let mut runs: Vec<Runs> =
        pools.iter().map(|_| Runs { wall: Vec::with_capacity(n), cpu: profile::cpu_ns().map(|_| 0), forks: 0 }).collect();
    for round in 0..=n {
        for k in 0..pools.len() {
            let i = if round % 2 == 0 { (round + k) % pools.len() } else { (round + pools.len() - k) % pools.len() };
            let mut it = Interp::new(&p.prog, false);
            let cpu0 = profile::cpu_ns();
            let t = Instant::now();
            if let Err(e) = pools[i].call_main(&mut it) {
                println!("{}", e.to_sexp());
                return e.kind.exit_code();
            }
            let wall = t.elapsed().as_nanos();
            if round > 0 {
                runs[i].wall.push(wall);
                runs[i].cpu = runs[i].cpu.zip(cpu0).zip(profile::cpu_ns()).map(|((sum, a), b)| sum + b.saturating_sub(a));
                runs[i].forks = it.prof.forks;
            }
        }
    }
    for r in &mut runs {
        r.wall.sort_unstable();
    }
    let last = runs.last().expect("at least one thread count");
    let median = last.median();
    let mut s = format!("(bench\n  (file {})\n  (n {}) (threads {}) (contracts {})", quote_str(path), n, most, p.contracts);
    if !scaling {
        let times = &last.wall;
        let mean = times.iter().sum::<u128>() / n as u128;
        s += &format!("\n  (wall-ms :min {} :median {} :mean {} :max {})", ms(times[0]), ms(median), ms(mean), ms(times[n - 1]));
    } else {
        // Against this runtime on one thread, not the M1 interpreter.
        let base = runs[0].median() as f64;
        s += "\n  (scaling";
        for (t, r) in counts.iter().zip(&runs) {
            s += &format!("\n    (threads {} :median-ms {}", t, ms(r.median()));
            if let Some(cpu) = r.cpu {
                s += &format!(" :cpu-ms {}", ms(cpu / n as u128));
            }
            s += &format!(" :forks {}", r.forks);
            // A run shorter than a clock tick has no ratio.
            if *t > 1 && base > 0.0 && r.median() > 0 {
                let speedup = base / r.median() as f64;
                s += &format!(" :speedup {:.2} :efficiency {:.2}", speedup, speedup / *t as f64);
            }
            s += ")";
        }
        s += ")";
    }
    let budget = p.prog.main().and_then(|m| m.budget.as_ref()).and_then(|b| b.wall_ms);
    let mut code = 0;
    if let Some(limit) = budget {
        let over = median as f64 / 1e6 > limit;
        s += &format!("\n  (budget :wall-ms {} :median-ms {} :status {})", limit, ms(median), if over { "exceeded" } else { "ok" });
        if over {
            code = EXIT_OVER_BUDGET;
        }
    }
    s += ")";
    println!("{}", s);
    code
}

/// The timed runs of one thread count.
struct Runs {
    wall: Vec<u128>,
    /// CPU time of the process, summed over the runs; `None` where the
    /// system does not report it. Idle workers of the other pools count too.
    cpu: Option<u128>,
    /// Forks of the last timed run; a pool forks the same calls every run.
    forks: u64,
}

impl Runs {
    /// Of `wall` once sorted.
    fn median(&self) -> u128 {
        self.wall[self.wall.len() / 2]
    }
}

fn spec_diff(old_path: &str, new_path: &str, opts: &[String]) -> i32 {
    let mut modules = Vec::new();
    for path in [old_path, new_path] {
        match read_forms(path).and_then(|src| load(&src, spec::is_spec_path(path))) {
            Ok(m) => modules.push(m),
            Err(c) => return c,
        }
    }
    let timeout_ms = match positive(opts, "--timeout-ms", 2000) {
        Ok(t) => t,
        Err(c) => return c,
    };
    let z3 = if flag(opts, "--no-smt") { None } else { Z3::find(timeout_ms) };
    let diff = if [old_path, new_path].into_iter().any(spec::is_spec_path) { specdiff::diff_specs } else { specdiff::diff };
    let d = diff(&modules[0], &modules[1], z3.as_ref().map(|z| z as &dyn warrant::solver::Solver));
    println!("{}", d.to_sexp(old_path, new_path));
    if d.weakened() {
        1
    } else {
        0
    }
}

/// Prints `(error ... :file PATH)` for an error in one of two files.
fn file_error(error: &str, path: &str, kind: ErrorKind) -> i32 {
    println!("{} :file {})", error.strip_suffix(')').unwrap_or(error), quote_str(path));
    kind.exit_code()
}

/// Every defect of a spec file that no solver is needed to find.
fn spec_defects(src: &Source, m: &Module, typed: Result<&TypeInfo, &Vec<Diag>>) -> Vec<Diag> {
    let mut out = Vec::new();
    if !matches!(wisp::parse(&wisp::print_all(&src.forms)), Ok(back) if back == src.forms) {
        out.push(Diag { kind: ErrorKind::Spec, at: None, msg: "the spec does not round-trip through Wisp".into() });
    }
    out.extend(typed.err().into_iter().flatten().cloned());
    out.extend(effects::check(m).1);
    out.extend(spec::structure(m));
    out
}

/// What `conform` takes from its options, read before any work is done.
struct ConformOpts {
    prover: Prover,
    protocol: Protocol,
    wait: std::time::Duration,
    threads: usize,
}

impl ConformOpts {
    fn parse(opts: &[String]) -> Result<ConformOpts, i32> {
        let mut prover = Prover::from_opts(opts)?;
        if opt_value(opts, "--cache-dir").is_none() {
            // An agent can write to the user's cache (D39).
            prover.cache = None;
        }
        let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
        let load_max = match opt_value(opts, "--load-max").map(str::parse::<f64>) {
            None => cores as f64 / 4.0,
            Some(Ok(l)) if l.is_finite() => l,
            Some(_) => return Err(usage_error("--load-max must be a number")),
        };
        let wait_s = match opt_value(opts, "--wait-s").map(str::parse::<u32>) {
            None => 30,
            Some(Ok(s)) => s,
            Some(Err(_)) => return Err(usage_error("--wait-s must be a whole number of seconds")),
        };
        let protocol = Protocol { load_max, attempts: positive(opts, "--attempts", 3)? };
        Ok(ConformOpts { prover, protocol, wait: std::time::Duration::from_secs(wait_s.into()), threads: threads(opts)? })
    }
}

/// Timed runs of the harness in each measurement, after one warm-up (D38).
const CONFORM_RUNS: usize = 10;

/// The calibration program, which is part of the binary and always loads.
fn calibration_module() -> Module {
    let (forms, spans) = sexp::parse_all_spanned(conform::CALIBRATION).expect("the calibration parses");
    ast::lower(&forms, &spans).expect("the calibration loads")
}

/// Judges IMPL in the order of D37; a stage that fails ends it.
fn conform(spec_path: &str, impl_path: &str, opts: &[String]) -> i32 {
    let o = match ConformOpts::parse(opts) {
        Ok(o) => o,
        Err(c) => return c,
    };
    if !spec::is_spec_path(spec_path) {
        return usage_error("SPEC must end in .spec.wrt or .spec.wisp");
    }
    let mut sources = Vec::new();
    for path in [spec_path, impl_path] {
        match parse_file(path) {
            Ok(src) => sources.push(src),
            Err((e, kind)) => return file_error(&e, path, kind),
        }
    }
    let (spec_src, impl_src) = (&sources[0], &sources[1]);
    let spec_forms = conform::Source { forms: &spec_src.forms, spans: &spec_src.spans };
    let impl_forms = conform::Source { forms: &impl_src.forms, spans: &impl_src.spans };
    let report = |status: &str, issues: &[Issue], rest: &str| {
        let mut s = format!("(conform :status {}\n  (files {} {})", status, quote_str(spec_path), quote_str(impl_path));
        if !issues.is_empty() {
            s += "\n  :issues (";
            for i in issues {
                s += &format!("\n    {}", i.to_sexp());
            }
            s += ")";
        }
        println!("{}{})", s, rest);
    };
    let failed = |issues: &[Issue], rest: &str| {
        report("failed", issues, rest);
        ErrorKind::Contract.exit_code()
    };

    let spec_module = match ast::lower_spec(&spec_src.forms, &spec_src.spans) {
        Ok(m) => m,
        Err(d) => {
            // Whatever its kind, a defect of the spec is the human's (D37).
            file_error(&d.to_sexp(), spec_path, d.kind);
            return ErrorKind::Spec.exit_code();
        }
    };
    let joined = conform::join(&spec_forms, &impl_forms);
    if let Err(d) = &joined {
        if d.kind.exit_code() == ErrorKind::Load.exit_code() {
            return file_error(&d.to_sexp(), impl_path, d.kind);
        }
    }
    let typed = types::check(&spec_module);
    let mut defects = spec_defects(spec_src, &spec_module, typed.as_ref());
    if let (true, Ok(info)) = (defects.is_empty(), &typed) {
        // Without z3 the spec is not at fault, so that is judged below.
        if let Some(((vcs, _), vacuity)) = o.prover.prove(&spec_module, info).zip(o.prover.vacuity(&spec_module, info)) {
            defects.extend(spec::proofs(&spec_module, Some((&vcs, &vacuity))));
        }
    }
    if !defects.is_empty() {
        for d in &defects {
            file_error(&d.to_sexp(), spec_path, d.kind);
        }
        return ErrorKind::Spec.exit_code();
    }
    let Some(z3) = &o.prover.z3 else {
        return failed(&[Issue::general("solver", format!(" :msg {}", quote_str(NO_Z3)))], "");
    };

    let joined = match joined {
        Ok(m) => m,
        Err(d) => return failed(&[Issue::of_diag(&d)], ""),
    };
    let issues = conform::interface(&spec_module, &joined);
    if !issues.is_empty() {
        return failed(&issues, "");
    }
    let judged = match Judged::new(&spec_module, &spec_forms, &impl_forms) {
        Ok(j) => j,
        Err(issues) => return failed(&issues, ""),
    };
    let (open, mut results) = judged.obligations();
    let (same_text, vcs) = (results.len(), open.len());
    let t = Instant::now();
    results.extend(verify::discharge(open, z3, o.prover.cache.as_ref(), o.prover.jobs));
    let proofs = format!("\n  (proofs :vcs {} :same-text {} :ms {})", vcs, same_text, ms(t.elapsed().as_nanos()));
    let (levels, issues) = judged.proofs(&results);
    if !issues.is_empty() {
        return failed(&issues, &proofs);
    }

    let pool = match pool(o.threads) {
        Ok(p) => p,
        Err(c) => return c,
    };
    let run_failed = |e: &warrant::diag::RtError| failed(&[Issue::general("run", format!(" :error {}", e.to_sexp()))], &proofs);
    // Once with the contracts of the spec checked, against a wrong proof.
    let (module, checks) = judged.checked();
    let checked = Program::new(&module, &checks);
    if let Err(e) = pool.call_main(&mut Interp::new(&checked, false)) {
        return run_failed(&e);
    }
    let prog = Program::new(&judged.module, &Checks::new(&judged.module, Mode::Auto, Some(&levels)));
    let calibration = calibration_module();
    let calibration = Program::new(&calibration, &Checks::new(&calibration, Mode::Off, None));
    // In turns, so a change in the machine's speed reaches both (D48).
    let time = || {
        let (mut wall, mut cal) = (Vec::with_capacity(CONFORM_RUNS), Vec::with_capacity(CONFORM_RUNS));
        for round in 0..=CONFORM_RUNS {
            for (p, out) in [(&calibration, &mut cal), (&prog, &mut wall)] {
                let mut it = Interp::new(p, false);
                let t = Instant::now();
                pool.call_main(&mut it)?;
                if round > 0 {
                    out.push(t.elapsed().as_nanos());
                }
            }
        }
        Ok((wall, cal))
    };
    #[expect(clippy::disallowed_methods, reason = "D38 waits for the load average to fall, and nothing signals that")]
    let wait = || std::thread::sleep(o.wait);
    let attempts = match conform::measure(&o.protocol, profile::load_average, wait, time) {
        Ok(a) => a,
        Err(e) => return run_failed(&e),
    };
    let limit = judged.module.get("main").and_then(|d| d.spec.budget.as_ref()).and_then(|b| b.wall_ms);
    let (budget, measured) =
        conform::judge_budget(&o.protocol, limit.expect("a valid spec has a budget"), conform::CALIBRATION_REFERENCE_NS, &attempts);
    let rest = format!("{}\n  (threads {}) (runs {})\n  {}", proofs, pool.threads(), CONFORM_RUNS, measured);
    let (status, code) = match budget {
        conform::Budget::Ok => ("ok", 0),
        conform::Budget::Exceeded => ("over-budget", EXIT_OVER_BUDGET),
        conform::Budget::Inconclusive => ("inconclusive", EXIT_INCONCLUSIVE),
    };
    report(status, &[], &rest);
    code
}

/// Runs a wrong implementation and tells whether the spec rules it out
/// (D52): 0 only when an `ensures` of an obligation is false. A failed proof
/// would show less, as a right implementation can fail one too.
fn reject(spec_path: &str, bad_path: &str, _opts: &[String]) -> i32 {
    if !spec::is_spec_path(spec_path) {
        return usage_error("SPEC must end in .spec.wrt or .spec.wisp");
    }
    let mut sources = Vec::new();
    for path in [spec_path, bad_path] {
        match parse_file(path) {
            Ok(src) => sources.push(src),
            Err((e, kind)) => return file_error(&e, path, kind),
        }
    }
    let (spec_src, bad_src) = (&sources[0], &sources[1]);
    let spec_forms = conform::Source { forms: &spec_src.forms, spans: &spec_src.spans };
    let bad_forms = conform::Source { forms: &bad_src.forms, spans: &bad_src.spans };
    let report = |status: &str, rest: &str| {
        println!("(reject :status {}\n  (files {} {}){})", status, quote_str(spec_path), quote_str(bad_path), rest);
    };
    let unclear = |issues: &[Issue]| {
        let issues: String = issues.iter().map(|i| format!("\n    {}", i.to_sexp())).collect();
        report("unclear", &format!("\n  :issues ({})", issues));
        ErrorKind::Contract.exit_code()
    };

    let spec_module = match ast::lower_spec(&spec_src.forms, &spec_src.spans) {
        Ok(m) => m,
        Err(d) => {
            file_error(&d.to_sexp(), spec_path, d.kind);
            return ErrorKind::Spec.exit_code();
        }
    };
    let defects = spec_defects(spec_src, &spec_module, types::check(&spec_module).as_ref());
    if !defects.is_empty() {
        for d in &defects {
            file_error(&d.to_sexp(), spec_path, d.kind);
        }
        return ErrorKind::Spec.exit_code();
    }
    let joined = match conform::join(&spec_forms, &bad_forms) {
        Ok(m) => m,
        Err(d) if d.kind.exit_code() == ErrorKind::Load.exit_code() => return file_error(&d.to_sexp(), bad_path, d.kind),
        Err(d) => return unclear(&[Issue::of_diag(&d)]),
    };
    let judged = match conform::wrong(&spec_module, &spec_forms, &bad_forms, &joined) {
        Ok(j) => j,
        Err(issues) => return unclear(&issues),
    };
    let (module, checks) = judged.checked();
    let prog = Program::new(&module, &checks);
    let pool = match pool(1) {
        Ok(p) => p,
        Err(c) => return c,
    };
    let error = match pool.call_main(&mut Interp::new(&prog, false)) {
        Ok(v) => {
            report("admitted", &format!("\n  (result {})", prog.show(&v)));
            return ErrorKind::Contract.exit_code();
        }
        Err(e) => e,
    };
    match &error.clause {
        Some((f, "ensures", index)) if spec_module.get(f).is_some_and(ast::FnDecl::is_obligation) => {
            report(&format!("rejected :fn {} :clause (ensures {})", f, index), &format!("\n  {}", error.to_sexp()));
            0
        }
        _ => unclear(&[Issue::general("run", format!(" :error {}", error.to_sexp()))]),
    }
}

/// A command on two files, with its options.
type OnTwoFiles = fn(&str, &str, &[String]) -> i32;

fn real_main(args: Vec<String>) -> i32 {
    if args.len() < 3 {
        eprintln!("{}", USAGE);
        return ErrorKind::Usage.exit_code();
    }
    let on_two_files: Option<OnTwoFiles> = match args[1].as_str() {
        "spec-diff" => Some(spec_diff),
        "conform" => Some(conform),
        "reject" => Some(reject),
        _ => None,
    };
    if let Some(command) = on_two_files {
        let Some(second) = args.get(3) else {
            eprintln!("{}", USAGE);
            return ErrorKind::Usage.exit_code();
        };
        if let Err(c) = check_opts(&args[1], &args[4..]) {
            return c;
        }
        return command(&args[2], second, &args[4..]);
    }
    let (cmd, path, opts) = (args[1].as_str(), args[2].as_str(), &args[3..]);
    if !matches!(cmd, "run" | "check" | "bench" | "fmt") {
        eprintln!("{}", USAGE);
        return ErrorKind::Usage.exit_code();
    }
    if let Err(c) = check_opts(cmd, opts) {
        return c;
    }
    let src = match read_forms(path) {
        Ok(x) => x,
        Err(c) => return c,
    };
    if cmd == "fmt" {
        let default_to = if path.ends_with(".wisp") { "sexp" } else { "wisp" };
        match opt_value(opts, "--to").unwrap_or(default_to) {
            "wisp" => print!("{}", wisp::print_all(&src.forms)),
            "sexp" => print!("{}", sexp::pretty_all(&src.forms)),
            other => return usage_error(&format!("unknown --to {}", other)),
        }
        return 0;
    }
    let m = match load(&src, cmd == "check" && spec::is_spec_path(path)) {
        Ok(m) => m,
        Err(c) => return c,
    };
    match cmd {
        "run" => run(path, &src, &m, opts),
        "check" => check(path, &src, &m, opts),
        _ => bench(path, &m, opts),
    }
}
