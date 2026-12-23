//! Drives the real `warrant` binary: output shape and exit codes.
#![expect(clippy::disallowed_methods, reason = "these tests start the warrant binary")]

use std::process::Command;
use warrant::sexp::Sexp;

struct Out {
    code: i32,
    stdout: String,
}

fn warrant(args: &[&str]) -> Out {
    output(Command::new(env!("CARGO_BIN_EXE_warrant")).args(args))
}

/// Runs `cmd`, which starts `warrant`. Every test goes through here, so each
/// one also checks that all of stdout parses.
fn output(cmd: &mut Command) -> Out {
    let o = cmd.output().expect("run warrant");
    let stdout = String::from_utf8_lossy(&o.stdout).into_owned();
    if let Err(e) = warrant::sexp::parse_output(&stdout) {
        panic!("{:?}: stdout is not S-expressions ({}): {}", cmd, e.to_sexp(), stdout);
    }
    Out { code: o.status.code().unwrap_or(-1), stdout }
}

/// Writes `src` to a fresh file under the target temp dir and returns its path.
fn source(name: &str, src: &str) -> String {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("cli");
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(name);
    std::fs::write(&p, src).unwrap();
    p.to_string_lossy().into_owned()
}

const ILL_TYPED: &str = "(defn f [x : i64] -> i64\n  (if (< x 0) x true))\n(defn main [] -> i64 (f 1))\n";

#[test]
fn check_reports_type_errors_with_positions() {
    let o = warrant(&["check", &source("ill_typed.wrt", ILL_TYPED)]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.stdout.contains("(types :status error"), "{}", o.stdout);
    assert!(
        o.stdout.contains("(error :kind type :at (line 2 col 3) :msg \"if branches differ: then is i64, else is Bool\")"),
        "{}",
        o.stdout
    );
}

#[test]
fn run_refuses_ill_typed_programs_unless_told_not_to_check() {
    let path = source("ill_typed_run.wrt", ILL_TYPED);
    let o = warrant(&["run", &path]);
    assert_eq!((o.code, o.stdout.trim_start().starts_with("(error :kind type")), (1, true), "{}", o.stdout);
    let o = warrant(&["run", &path, "--no-typecheck"]);
    assert_eq!((o.code, o.stdout.trim()), (0, "(result true)"));
}

#[test]
fn effect_leak_is_rejected_by_check_and_before_run() {
    let want = "(error :kind effect :at (line 9 col 7) :msg \"`add` declares (:effects []) but performs io via (log print)\")";
    let o = warrant(&["check", "examples/effect_leak.wrt"]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.stdout.contains("(log :effects undeclared :inferred [io]"), "{}", o.stdout);
    assert!(o.stdout.contains(want), "{}", o.stdout);
    let o = warrant(&["run", "examples/effect_leak.wrt", "--no-typecheck"]);
    assert_eq!((o.code, o.stdout.trim()), (1, want));
}

fn have_z3() -> bool {
    warrant::solver::Z3::find_for_test(2000).is_some()
}

/// A counterexample is in Warrant's syntax: z3 writes `"` as `""` and other
/// characters as `\\u{..}`, and prints a backslash as it is.
#[test]
fn a_string_in_a_counterexample_is_a_warrant_string() {
    if !have_z3() {
        return;
    }
    for (i, lit) in [r#""\\""#, r#""a\"b(""#, r#""\n\t;é""#, r#""\\u{41}""#].into_iter().enumerate() {
        let src = format!("(defn f [s : Str] -> Str (:effects []) (:ensures (not (= s {}))) s)\n", lit);
        let o = warrant(&["check", &source(&format!("string_model_{}.wrt", i), &src), "--no-cache"]);
        assert!(o.code == 1 && o.stdout.contains(&format!(":counterexample (s {})", lit)), "{}: {}", lit, o.stdout);
    }
    let src = r#"(defn f [v : (Vec Str)] -> i64 (:effects []) (:requires (= (len v) 1)) (:ensures (not (= (get v 0) "\\"))) 0)"#;
    let o = warrant(&["check", &source("string_model_vec.wrt", src), "--no-cache"]);
    assert!(o.stdout.contains(r#":counterexample (v ["\\"])"#), "{}", o.stdout);
}

#[test]
fn examples_pass_check() {
    if !have_z3() {
        return;
    }
    for ex in ["examples/msort.wrt", "examples/msort.wisp", "examples/sum_sq_ok.wrt"] {
        let o = warrant(&["check", ex]);
        assert_eq!(o.code, 0, "{}: {}", ex, o.stdout);
        assert!(o.stdout.contains("(types :status ok"), "{}: {}", ex, o.stdout);
        assert!(o.stdout.contains(":failed 0 :unknown 0"), "{}: {}", ex, o.stdout);
    }
}

#[test]
fn check_rejects_sum_sq_overflow_with_a_counterexample_before_running() {
    if !have_z3() {
        return;
    }
    let o = warrant(&["check", "examples/sum_sq.wrt"]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    let line = o.stdout.lines().find(|l| l.contains(":kind overflow :at (line 7 col 26)")).unwrap_or_else(|| panic!("{}", o.stdout));
    assert!(line.contains(":status failed :counterexample (xs ["), "{}", line);
}

#[test]
fn msort_proves_every_clause() {
    if !have_z3() {
        return;
    }
    let o = warrant(&["check", "examples/msort.wrt"]);
    assert!(o.stdout.contains(":proved 39 :failed 0 :unknown 0 :unsupported 0"), "{}", o.stdout);
    let merge = ":level proved :clauses (requires [proved proved] ensures [proved proved proved proved]) :termination assumed)";
    assert!(o.stdout.contains(merge), "{}", o.stdout);
    assert!(o.stdout.contains("(gen :effects [] :inferred [] :requires 4 :ensures 1 :level proved"), "{}", o.stdout);
}

/// `check` on `src`: its exit code, the functions whose termination it
/// proved, those it assumed, and its whole output.
fn termination(name: &str, src: &str) -> (i32, Vec<String>, Vec<String>, String) {
    let o = warrant(&["check", &source(name, src), "--no-cache"]);
    let named = |tail: &str| {
        let rows = o.stdout.lines().map(str::trim).filter(|l| l.trim_end_matches(')').ends_with(tail));
        rows.filter_map(|l| l.strip_prefix('(')?.split(' ').next().map(String::from)).collect::<Vec<_>>()
    };
    let (proved, assumed) = (named(":termination proved"), named(":termination assumed"));
    (o.code, proved, assumed, o.stdout)
}

#[test]
fn decreases_proves_termination() {
    if !have_z3() {
        return;
    }
    let msort = std::fs::read_to_string("examples/msort.wrt").unwrap();
    let measured = msort
        .replace("(:requires (sorted? a) (sorted? b))", "(:requires (sorted? a) (sorted? b)) (:decreases (+ (len a) (len b)))")
        .replace("(:ensures (sorted? result) (perm? result xs)", "(:decreases (len xs)) (:ensures (sorted? result) (perm? result xs)");
    let mutual = "(defn even [n : i64] -> Bool (:requires (>= n 0)) (:decreases n) (if (= n 0) true (odd (- n 1))))
                  (defn odd [n : i64] -> Bool (:requires (>= n 0)) (:decreases n) (if (= n 0) false (even (- n 1))))";
    // The inner call of a nested recursion has returned when the outer one
    // is made, so its ensures may show that the outer measure decreases.
    let nested = "(defn f [n : i64] -> i64 (:requires (>= n 0)) (:ensures (>= result 0) (<= result n)) (:decreases n)
                    (if (= n 0) 0 (f (f (- n 1)))))";
    let own_lambda = "(defn f [xs : (Vec i64)] -> i64 (:decreases (len (map (fn [x] x) xs))) (if (empty? xs) 0 (f (rest xs))))";
    let in_ensures = "(defn f [n : i64] -> i64 (:requires (>= n 0)) (:ensures (or (= n 0) (>= (f (- n 1)) 0))) (:decreases n) 0)";
    for (name, src, want) in [
        ("term-msort.wrt", measured.as_str(), &["merge", "msort"][..]),
        ("term-mutual.wrt", mutual, &["even", "odd"]),
        ("term-nested.wrt", nested, &["f"]),
        ("term-lambda.wrt", own_lambda, &["f"]),
        ("term-ensures.wrt", in_ensures, &["f"]),
    ] {
        let (_, proved, assumed, out) = termination(name, src);
        assert_eq!((proved.as_slice(), assumed.len()), (want.iter().map(|s| s.to_string()).collect::<Vec<_>>().as_slice(), 0), "{}", out);
    }
    let (code, _, assumed, out) = termination("term-none.wrt", &msort);
    assert_eq!((code, assumed), (0, vec!["merge".to_string(), "msort".into()]), "{}", out);
}

/// Each program has a function that never returns, or one that is outside
/// what `:decreases` can prove. None may be reported as proved.
#[test]
fn termination_is_not_proved_for_functions_that_may_not_return() {
    if !have_z3() {
        return;
    }
    let cases: &[(&str, &str, i32, &str)] = &[
        ("self", "(defn f [x : i64] -> i64 (:requires (>= x 0)) (:decreases x) (f x))", 1, ":kind decreases :callee f"),
        // This one returns, but D36 wants a measure that stays at 0 or more.
        (
            "negative",
            "(defn f [x : i64] -> i64 (:requires (> x -1000)) (:decreases x) (if (> x -999) (f (- x 1)) 0))",
            1,
            ":kind decreases :callee f",
        ),
        // The ensures of the call itself would contradict x != 0.
        (
            "own-ensures",
            "(defn f [x : i64] -> i64 (:ensures (= result x) (= x 0)) (:decreases x) (if (= x 0) 0 (f x)))",
            1,
            ":kind decreases :callee f",
        ),
        // h never returns, so nothing contradicts its ensures.
        (
            "helper-in-measure",
            "(defn h [x : i64] -> i64 (:ensures false) (h x))
             (defn f [x : i64] -> i64 (:decreases (h x)) (f x))",
            0,
            "names a function",
        ),
        (
            "function-parameter-in-measure",
            "(defn h [x : i64] -> i64 (:ensures false) (h x))
             (defn f [g : (Fn [i64] i64) x : i64] -> i64 (:decreases (g x)) (f (fn [y] (h y)) x))",
            0,
            "names a function",
        ),
        (
            "calls-one-that-loops",
            "(defn g [] -> i64 (:ensures false) (g))
             (defn f [x : i64] -> i64 (:decreases x) (do (g) (f x)))",
            0,
            ":termination assumed",
        ),
        (
            "other-of-the-component",
            "(defn f [x : i64] -> i64 (:decreases x) (if (<= x 0) 0 (g (- x 1))))
             (defn g [x : i64] -> i64 (:decreases x) (if (> x 100) (f (- x 1)) (g x)))",
            1,
            ":kind decreases :callee g",
        ),
        (
            "partner-without-measure",
            "(defn f [x : i64] -> i64 (:decreases x) (g x))
             (defn g [x : i64] -> i64 (f x))",
            0,
            "g has no :decreases",
        ),
        ("as-a-value", "(defn f [x : i64] -> i64 (:decreases x) (let [g f] (g x)))", 0, "used as a value"),
        ("in-a-map", "(defn f [x : i64] -> i64 (:decreases x) (len (map f [x])))", 0, "used as a value"),
        ("in-a-lambda", "(defn f [x : i64] -> i64 (:decreases x) ((fn [y] (f y)) x))", 0, "inside a lambda"),
        // A lambda nothing applies here is never executed symbolically.
        (
            "in-a-lambda-passed-on",
            "(defn app [g : (Fn [i64] i64) x : i64] -> i64 (g x))
             (defn f [x : i64] -> i64 (:decreases x) (app (fn [y] (f y)) x))",
            0,
            "inside a lambda",
        ),
        ("in-requires", "(defn f [x : i64] -> Bool (:requires (f x)) (:decreases x) true)", 1, "in a requires clause"),
        (
            "contradictory-measure",
            "(defn f [] -> i64
               (:decreases (len (map (fn [x] (fold (fn [acc y] acc) false [x])) (range 9223372036854775807))))
               (f))",
            1,
            ":kind decreases",
        ),
        ("partial-measure", "(defn f [xs : (Vec i64)] -> i64 (:decreases (get xs 0)) (if (> (get xs 0) 0) (f [0]) 0))", 1, ":kind bounds"),
    ];
    for (name, src, code, want) in cases {
        let (got, proved, assumed, out) = termination(&format!("loops-{}.wrt", name), src);
        assert!(proved.is_empty(), "{}: {}", name, out);
        assert!(assumed.contains(&"f".to_string()), "{}: {}", name, out);
        assert_eq!(got, *code, "{}: {}", name, out);
        assert!(out.contains(want), "{}: no {:?} in {}", name, want, out);
        assert!(!out.contains(":reason \"\""), "{}: {}", name, out);
        assert!(out.matches("a recursive").count() <= 1, "{}: {}", name, out);
    }
}

/// Facts that hold only where code runs, or only of real vectors, must not
/// contradict each other elsewhere: `auto` would erase every check there.
#[test]
fn contradictory_facts_do_not_erase_checks() {
    let bad = "(let [bad (rest (range 0))] (do (perm? (OP) (OP2)) 0))";
    let cons = bad.replace("(OP)", "(cons 1 bad)").replace("(OP2)", "(cons 2 bad)");
    let concat = bad.replace("(OP)", "(concat bad [1])").replace("(OP2)", "(concat bad [2])");
    let perm = |clause: &str, body: &str| {
        format!("(defn main [] -> (Vec i64) {} (:ensures (and (perm? result result) false)) (do {} [1]))", clause, body)
    };
    let huge = "(len (map (fn [x] (fold (fn [acc y] acc) false [x])) (range 9223372036854775807)))";
    let wrapper = "(defn r [n : i64] -> (Vec i64) (:requires (>= n 0)) (:ensures (= (len result) n)) (range n))";
    let cases = [
        ("cons-body", perm("", &format!("(if false {} 0)", cons)), "contract"),
        ("concat-body", perm("", &format!("(if false {} 0)", concat)), "contract"),
        ("cons-measure", perm(&format!("(:decreases (if false {} 0))", cons), "0"), "contract"),
        (
            "nested-map",
            "(defn h [x : (Vec i64)] -> i64 (:requires false) 1)
             (defn main [] -> i64 (:ensures (= result 2)) (do (map (fn [x] (h x)) (rest [[1]])) 1))"
                .to_string(),
            "contract",
        ),
        // The same over a vector with no SMT encoding.
        (
            "map-of-functions",
            "(defn h [x : i64] -> i64 (:requires false) 1)
             (defn main [] -> i64 (:ensures (= result 2)) (do (map (fn [g] (h (g 1))) (rest [(fn [y : i64] y)])) 1))"
                .to_string(),
            "contract",
        ),
        (
            "huge-in-callee-ensures",
            format!("(defn f [] -> i64 (:ensures (>= {} 0)) 1) (defn main [] -> i64 (:ensures (= result 2)) (f))", huge),
            "contract",
        ),
        (
            "huge-call-in-callee-ensures",
            format!(
                "{} (defn f [] -> i64 (:ensures (>= (len (r 9223372036854775807)) 0)) 1)
                 (defn main [] -> i64 (:ensures (= result 2)) (f))",
                wrapper
            ),
            "contract",
        ),
        (
            "huge-call-in-own-ensures",
            format!("{} (defn main [] -> i64 (:ensures (>= (len (r 9223372036854775807)) 0) (= result 2)) 1)", wrapper),
            "contract",
        ),
    ];
    for (name, src, kind) in cases {
        let o = warrant(&["run", &source(&format!("facts-{}.wrt", name), &src), "--no-cache", "--timeout-ms", "5000"]);
        let forms = warrant::sexp::parse_output(&o.stdout).unwrap();
        assert_eq!(forms.iter().filter_map(error_kind).collect::<Vec<_>>(), [kind], "{}: {}", name, o.stdout);
    }
}

/// Each closure keeps the scope it was made in, which holds the closures
/// before it. Copying those scopes doubles the work with each closure.
#[test]
fn many_closures_in_scope_do_not_blow_up() {
    let binds: String = (0..200).map(|i| format!("g{} (fn [] 0) ", i)).collect();
    for (name, src) in [
        ("closures-body.wrt", format!("(defn main [] -> i64 (let [{}] (g199)))", binds)),
        ("closures-measure.wrt", format!("(defn main [] -> i64 (:decreases (let [{}] (g199))) 0)", binds)),
    ] {
        let o = warrant(&["run", &source(name, &src), "--no-cache"]);
        assert_eq!((o.code, o.stdout.trim()), (0, "(result 0)"), "{}", name);
    }
}

/// A function that calls a function it is given returns if that one does.
/// The one that does not return here is `g`, and it is not proved.
#[test]
fn termination_is_relative_to_function_arguments() {
    if !have_z3() {
        return;
    }
    let src = "(defn f [k : (Fn [] i64) n : i64] -> i64 (:decreases n) (if (> n 0) (f k (- n 1)) (k)))
               (defn g [] -> i64 (:decreases 0) (f g 1))
               (defn main [] -> i64 (g))";
    let (code, proved, assumed, out) = termination("term-callback.wrt", src);
    assert_eq!((code, proved, assumed), (0, vec!["f".to_string()], vec!["g".to_string()]), "{}", out);
    assert!(out.contains("a recursive function used as a value"), "{}", out);
}

/// Nothing runs a measure, so a name in it is not a call, and it has no
/// effects. One that cannot be used is reported even without recursion.
#[test]
fn a_measure_is_not_part_of_the_program_that_runs() {
    if !have_z3() {
        return;
    }
    let ghost = "(defn task [] -> i64 (:effects []))
                 (defn main [] -> i64 (:effects []) (:budget (wall-ms 10)) (:decreases (main)) (task))";
    let (code, proved, assumed, out) = termination("ghost.spec.wrt", ghost);
    assert_eq!((code, proved.len(), assumed.len()), (2, 0, 0), "{}", out);
    assert!(out.contains("(vc :fn main :kind measure") && out.contains("measure VC of main is unsupported"), "{}", out);

    let effects = "(defn f [n : i64] -> i64 (:effects []) (:decreases ((fn [g] (g n)) (fn [x] x))) (if (> n 0) (f (- n 1)) 0))
                   (defn main [] -> i64 (:effects []) (f 2))";
    let (code, proved, _, out) = termination("measure-effects.wrt", effects);
    assert_eq!((code, proved), (0, vec!["f".to_string()]), "{}", out);
    assert_eq!(warrant(&["run", &source("measure-effects-run.wrt", effects)]).stdout.trim(), "(result 0)");

    // `k` in the first two is bound in the measure and holds data; the rest
    // also use the parameter.
    for (measure, ok) in [
        ("(let [k n] k)", true),
        ("((fn [k] k) n)", true),
        ("(let [n (k n) k n] k)", false),
        ("(let [k (k n)] k)", false),
        ("(do (let [k n] k) (k n))", false),
    ] {
        let src = format!("(defn f [k : (Fn [i64] i64) n : i64] -> i64 (:decreases {}) (if (> n 0) (f k (- n 1)) 0))", measure);
        let (_, proved, _, out) = termination("shadow.wrt", &src);
        assert_eq!(proved.len(), ok as usize, "{}: {}", measure, out);
        assert_eq!(out.contains("names a function"), !ok, "{}: {}", measure, out);
    }
}

/// Without z3 there is no VC at all, which proves nothing.
#[test]
fn termination_is_assumed_without_z3() {
    let src = source("term-no-z3.wrt", "(defn f [x : i64] -> i64 (:requires (>= x 0)) (:decreases x) (if (= x 0) 0 (f (- x 1))))");
    let o = output(Command::new(env!("CARGO_BIN_EXE_warrant")).args(["check", &src, "--no-cache"]).env("PATH", ""));
    assert!(o.stdout.contains("(smt :status unavailable") && o.stdout.contains(":termination assumed"), "{}", o.stdout);
}

/// Nothing evaluates a measure, so what it would assume must not reach any
/// other VC: `auto` would erase a check on its strength.
#[test]
fn a_measure_adds_no_facts_to_other_vcs() {
    if !have_z3() {
        return;
    }
    let with = |clause: &str| {
        format!(
            "(defn h [x : i64] -> i64 (:requires (> x 0)) (:ensures (> result 100)) (if (> x 0) 101 0))
             (defn f [x : i64] -> i64 {} (:ensures (> result 5)) (if (<= x 0) 0 (do (f (- x 1)) x)))
             (defn main [] -> i64 (f 0))",
            clause
        )
    };
    for clause in ["(:decreases x)", "(:decreases (h x))", "(:decreases (fold (fn [a b] a) x [1]))"] {
        let src = source("measure_facts.wrt", &with(clause));
        let o = warrant(&["check", &src, "--no-cache"]);
        assert_eq!(o.code, 1, "{}", o.stdout);
        assert!(o.stdout.contains("(vc :fn f :kind ensures :clause 0"), "{}", o.stdout);
        let o = warrant(&["run", &src, "--no-cache"]);
        assert_eq!(o.code, 1, "{}", o.stdout);
        assert!(o.stdout.contains("(error :kind contract"), "{}", o.stdout);
    }
}

#[test]
fn decreases_takes_one_i64_over_the_parameters() {
    let f = |clause: &str| format!("(defn f [x : i64] -> i64 {} x)\n(defn main [] -> i64 (f 1))\n", clause);
    for (clause, code, want) in [
        ("(:decreases)", 2, "write the measure as (:decreases E)"),
        ("(:decreases x x)", 2, "write the measure as (:decreases E)"),
        ("(:decreases x) (:decreases x)", 2, "more than one :decreases"),
        ("(:decreases result)", exit_class("unbound"), "unbound symbol `result`"),
        ("(:decreases (> x 0))", 1, "a :decreases measure must be an i64: expected i64, got Bool"),
    ] {
        let o = warrant(&["run", &source("decreases-form.wrt", &f(clause))]);
        assert_eq!(o.code, code, "{}", o.stdout);
        assert!(o.stdout.contains(want), "{}", o.stdout);
    }
    // It is never evaluated: this one would divide by zero.
    let o = warrant(&["run", &source("decreases-run.wrt", &f("(:decreases (/ x 0))")), "--contracts", "runtime"]);
    assert_eq!((o.code, o.stdout.trim()), (0, "(result 1)"));
}

/// The `(smt ...)` line's `:cached` count and `:reproved` list.
fn smt_cache_line(out: &str) -> (usize, String) {
    let line = out.lines().find(|l| l.trim_start().starts_with("(smt")).unwrap_or_else(|| panic!("{}", out));
    let cached = line.split(":cached ").nth(1).and_then(|r| r.split(' ').next()).unwrap().parse().unwrap();
    let reproved = line.split(":reproved (").nth(1).and_then(|r| r.split(')').next()).unwrap().to_string();
    (cached, reproved)
}

#[test]
fn cache_reproves_only_what_an_edit_can_affect() {
    if !have_z3() {
        return;
    }
    let base = std::fs::read_to_string("examples/msort.wrt").unwrap();
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("cache-{}", std::process::id()));
    let cache = dir.to_string_lossy().into_owned();
    let check = |name: &str, src: &str| {
        let o = warrant(&["check", &source(name, src), "--cache-dir", &cache]);
        assert_eq!(o.code, 0, "{}", o.stdout);
        smt_cache_line(&o.stdout)
    };
    assert_eq!(check("c0.wrt", &base), (0, "gen main merge msort".into()));
    assert_eq!(check("c1.wrt", &base), (39, "".into()));

    let body_edit = base.replace("(* i 7919)", "(* i 7917)");
    let (_, reproved) = check("c2.wrt", &body_edit);
    assert_eq!(reproved, "gen", "a body edit re-proves only that function");

    let contract_edit = base.replace("(:ensures (= (len result) n))", "(:ensures (>= (len result) n) (<= (len result) n))");
    let (_, reproved) = check("c3.wrt", &contract_edit);
    assert_eq!(reproved, "gen main", "a contract edit also re-proves the callers");
}

#[test]
fn auto_erases_proved_clauses_and_keeps_the_rest() {
    if !have_z3() {
        return;
    }
    let o = warrant(&["run", "examples/msort.wrt", "--report"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert!(o.stdout.contains("(contracts auto :checked 0 :erased 14"), "{}", o.stdout);
    // Holds for gen's output but not for every input, so it cannot be proved.
    let base = std::fs::read_to_string("examples/msort.wrt").unwrap();
    let unproved = source(
        "auto_unproved.wrt",
        &base.replace(
            "(perm? result xs) (= (len result) (len xs))",
            "(perm? result xs) (= (len result) (len xs)) (all? (fn [x] (>= x 0)) result)",
        ),
    );
    let o = warrant(&["run", &unproved, "--report"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert!(o.stdout.contains("(contracts auto :checked 1 :erased 14"), "{}", o.stdout);
    for (mode, want) in [("runtime", "runtime :checked 14 :erased 0"), ("off", "off :checked 0 :erased 14")] {
        let o = warrant(&["bench", "examples/msort.wrt", "-n", "1", "--contracts", mode]);
        assert!(o.stdout.contains(&format!("(contracts {})", want)), "{}", o.stdout);
    }
    let o = warrant(&["bench", "examples/msort.wrt", "--contracts", "sometimes"]);
    assert_eq!(o.code, 2, "{}", o.stdout);
}

/// `(g 5)` meets the requires of `pos`, and `app` calls `g` with -5, which
/// does not. `check` must say so, and `auto` must stop the call.
const CLOSURE_CALL: &str = "(defn pos [x : i64] -> i64 (:effects []) (:requires (> x 0)) (:ensures (> result 0)) x)
(defn app [f : (Fn [i64] i64) y : i64] -> i64 (:effects []) (f y))
(defn main [] -> i64 (:effects [])
  (let [g (fn [y] (pos y))] (do (g 5) (app g -5))))
";

#[test]
fn auto_keeps_the_precondition_of_a_function_called_from_a_closure() {
    if !have_z3() {
        return;
    }
    let path = source("closure_call.wrt", CLOSURE_CALL);
    let o = warrant(&["check", &path, "--no-cache"]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.stdout.contains("(vc :fn main :kind requires :callee pos :clause 0 :at (line 4 col 19) :status failed"), "{}", o.stdout);
    let o = warrant(&["run", &path, "--no-cache"]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.stdout.contains("requires failed in pos: (> x 0)"), "{}", o.stdout);
    // The check stays even where every VC is proved: a lambda is enough.
    let guarded = CLOSURE_CALL.replace("(pos y))]", "(if (> y 0) (pos y) 0))]");
    let o = warrant(&["check", &source("closure_guarded.wrt", &guarded), "--no-cache"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert!(o.stdout.contains("(pos :effects [] :inferred [] :requires 1 :ensures 1 :level runtime-checked"), "{}", o.stdout);
}

#[test]
fn auto_still_catches_an_ensures_it_could_not_prove() {
    if !have_z3() {
        return;
    }
    let src = "(defn bad-sort [xs : (Vec i64)] -> (Vec i64)\n  (:ensures (sorted? result))\n  (cons 99 xs))\n(defn main [] -> (Vec i64) (bad-sort [3 1 2]))\n";
    let o = warrant(&["run", &source("bad_sort.wrt", src), "--no-cache"]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.stdout.starts_with("(error :kind contract :msg \"ensures failed in bad-sort"), "{}", o.stdout);
}

#[test]
fn spec_diff_blocks_weakened_contracts_and_lists_body_changes() {
    let base = std::fs::read_to_string("examples/msort.wrt").unwrap();
    let old = source("sd_old.wrt", &base);
    let body_only = source("sd_body.wrt", &base.replace("(* i 7919)", "(* i 7917)"));
    let o = warrant(&["spec-diff", &old, &body_only, "--no-smt"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert!(o.stdout.contains("(spec)\n  (impl\n    (gen :body changed))\n  (status ok))"), "{}", o.stdout);

    let dropped = source("sd_weak.wrt", &base.replace("(:ensures (sorted? result) (perm? result xs)", "(:ensures (perm? result xs)"));
    let o = warrant(&["spec-diff", &old, &dropped]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.stdout.contains("(msort :clause ensures :change removed :verdict weakened :old (sorted? result))"), "{}", o.stdout);
    assert!(o.stdout.contains("(status weakened)"), "{}", o.stdout);

    let o = warrant(&["spec-diff", &old]);
    assert_eq!(o.code, 2);
}

/// Everything in a spec file is what a human approved, so a changed body
/// there (the harness, or fixed code a contract calls) weakens the spec.
#[test]
fn spec_diff_compares_spec_files() {
    let base = std::fs::read_to_string("examples/msort.spec.wrt").unwrap();
    let old = source("sd_old.spec.wrt", &base);
    let diff = |name: &str, new: &str, opts: &[&str]| {
        assert_ne!(new, base, "{}: the edit changed nothing", name);
        let new = source(name, new);
        warrant(&[&["spec-diff", old.as_str(), new.as_str()], opts].concat())
    };

    let o = warrant(&["spec-diff", &old, &old]);
    assert_eq!((o.code, o.stdout.contains("(spec)\n  (impl)\n  (status ok))")), (0, true), "{}", o.stdout);

    let o = diff("sd_dropped.spec.wrt", &base.replace("(sorted? result) ", ""), &[]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.stdout.contains("(msort :clause ensures :change removed :verdict weakened :old (sorted? result))"), "{}", o.stdout);

    // A smaller input makes the same budget easier to meet.
    let o = diff("sd_harness.spec.wrt", &base.replace("(gen 100000 42)", "(gen 10 42)"), &["--no-smt"]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.stdout.contains("(spec\n    (main :clause body :change changed :verdict weakened))\n  (impl)"), "{}", o.stdout);

    let o = diff("sd_comment.spec.wrt", &format!("; a comment\n{}", base), &[]);
    assert_eq!(o.code, 0, "{}", o.stdout);

    // The Wisp view of a spec is a spec file too.
    let wisp = source("sd_old.spec.wisp", &warrant_text(&["fmt", &old, "--to", "wisp"]));
    let o = warrant(&["spec-diff", &old, &wisp]);
    assert_eq!((o.code, o.stdout.contains("(status ok)")), (0, true), "{}", o.stdout);

    // Any other file still needs its bodies.
    let o = warrant(&["spec-diff", &old, &source("sd_not_a_spec.wrt", &base)]);
    assert_eq!((o.code, o.stdout.contains("defn msort has no body")), (2, true), "{}", o.stdout);
}

/// The stdout of a command that prints a program in the Wisp view, which is
/// not an S-expression.
fn warrant_text(args: &[&str]) -> String {
    let o = Command::new(env!("CARGO_BIN_EXE_warrant")).args(args).output().expect("run warrant");
    assert!(o.status.success(), "{:?}", args);
    String::from_utf8(o.stdout).unwrap()
}

#[test]
fn absurdly_deep_input_is_a_parse_error_not_a_crash() {
    let n = 1_000_000;
    let src = format!("(defn main [] -> i64 {}0{})", "(+ 1 ".repeat(n), ")".repeat(n + 1));
    let path = source("deep.wrt", &src);
    for args in [vec!["check", &path, "--no-cache"], vec!["run", &path, "--no-cache"], vec!["fmt", &path]] {
        let (cmd, o) = (args[0], warrant(&args));
        assert_eq!(o.code, 2, "{}: {}", cmd, o.stdout);
        assert!(o.stdout.contains("nesting deeper than 1000 levels"), "{}", o.stdout);
    }
}

#[test]
fn names_and_strings_with_smt_escape_characters_are_not_proved_wrongly() {
    if !have_z3() {
        return;
    }
    let cases = [
        ("pipe.wrt", "(defn f [a|b : i64 a_b : i64] -> i64 (:ensures (= result a_b)) a|b)\n(defn main [] -> i64 (f 1 2))\n"),
        ("bslash.wrt", "(defn f [] -> Str (:ensures (= result \"A\")) \"\\\\u{41}\")\n(defn main [] -> Str (f))\n"),
    ];
    for (name, src) in cases {
        let path = source(name, src);
        let o = warrant(&["check", &path, "--no-cache"]);
        assert_eq!(o.code, 1, "{}", o.stdout);
        assert!(o.stdout.contains(":kind ensures :clause 0") && o.stdout.contains(":status failed"), "{}", o.stdout);
        let o = warrant(&["run", &path, "--no-cache"]);
        assert_eq!(o.code, 1, "{}", o.stdout);
        assert!(o.stdout.starts_with("(error :kind contract"), "{}", o.stdout);
    }
}

#[test]
fn a_proof_cache_shipped_with_the_source_is_not_trusted() {
    if !have_z3() {
        return;
    }
    let root = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("planted-{}", std::process::id()));
    let (repo, home) = (root.join("repo"), root.join("home"));
    for d in [&repo, &home] {
        let _ = std::fs::remove_dir_all(d);
        std::fs::create_dir_all(d).unwrap();
    }
    std::fs::write(repo.join("p.wrt"), "(defn f [x : i64] -> i64 (:ensures (> result 0)) x)\n(defn main [] -> i64 (f -5))\n").unwrap();
    let run = || {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_warrant"));
        let o = output(cmd.args(["run", "p.wrt"]).current_dir(&repo).env("HOME", &home).env("XDG_CACHE_HOME", home.join("cache")));
        (Some(o.code), o.stdout)
    };
    assert_eq!(run().0, Some(1));
    let user_cache = home.join("cache/warrant/proofs");
    assert!(std::fs::read_dir(&user_cache).is_ok_and(|mut d| d.next().is_some()), "proofs go to the user cache");
    let planted = repo.join(".warrant/cache");
    std::fs::create_dir_all(&planted).unwrap();
    for e in std::fs::read_dir(&user_cache).unwrap() {
        let e = e.unwrap();
        std::fs::copy(e.path(), planted.join(e.file_name())).unwrap();
        let text = std::fs::read_to_string(e.path()).unwrap();
        let forged = text.replacen(":status failed", ":status proved :was failed", 1);
        std::fs::write(planted.join(e.file_name()), forged).unwrap();
    }
    std::fs::remove_dir_all(&user_cache).unwrap();
    let (code, out) = run();
    assert_eq!(code, Some(1), "{}", out);
    assert!(out.starts_with("(error :kind contract"), "{}", out);
}

#[test]
fn report_breaks_time_down_by_function_clause_and_builtin() {
    let num = |line: &str, key: &str| -> f64 { line.split(key).nth(1).unwrap().split([' ', ')']).next().unwrap().parse().unwrap() };
    // On several threads `:self-ms` adds up every thread's time while
    // `:incl-ms` stays the wall time of the outermost call, so only one
    // thread keeps self within incl. The counts do not depend on threads.
    for threads in ["1", "4"] {
        let o = warrant(&["run", "examples/msort.wrt", "--report", "--contracts", "runtime", "--threads", threads]);
        assert_eq!(o.code, 0, "{}", o.stdout);
        let msort = o.stdout.lines().find(|l| l.trim_start().starts_with("(msort :calls")).expect("msort in hot");
        assert!(msort.contains(":calls 3999 "), "{}", msort);
        if threads == "1" {
            assert!(num(msort, ":self-ms ") <= num(msort, ":incl-ms "), "{}", msort);
            assert!(o.stdout.contains("(threads 1) (forks 0)"), "{}", o.stdout);
        } else {
            assert!(o.stdout.contains("(threads 4) (forks "), "{}", o.stdout);
            assert!(!o.stdout.contains("(forks 0)"), "{}", o.stdout);
        }
        // Clause numbers match `check`: perm? is merge's ensures 1.
        assert!(o.stdout.contains("(merge ensures 1 :checks 21587 "), "{}", o.stdout);
        assert!(o.stdout.contains("(perm? 25586)"), "{}", o.stdout);
        assert!(!o.stdout.contains("until M1"), "{}", o.stdout);
    }
}

/// On several threads, a function's own work in forked arguments counts as
/// its self time, on both sides of the split. Nearly all the work here is
/// `main`'s own `range`, so the ratio does not depend on how fast `w` is or
/// on which thread runs the task. The arithmetic is tested in `profile.rs`.
#[test]
fn forked_arguments_count_in_self_time() {
    let num = |line: &str, key: &str| -> f64 { line.split(key).nth(1).unwrap().split([' ', ')']).next().unwrap().parse().unwrap() };
    for (name, args) in [
        ("forked_self_after.wrt", "(w 10) (w 10) (len (range 10000000))"),
        ("forked_self_before.wrt", "(len (range 10000000)) (w 10) (w 10)"),
    ] {
        let src = source(
            name,
            &format!(
                "(defn ones [n : i64] -> (Vec i64) (if (= n 0) [] (cons 1 (ones (- n 1)))))
                 (defn w [n : i64] -> i64 (len (ones n)))
                 (defn main [] -> i64 (+ {}))\n",
                args
            ),
        );
        let o = warrant(&["run", &src, "--report", "--threads", "4"]);
        assert_eq!(o.code, 0, "{}", o.stdout);
        assert!(o.stdout.contains("(forks 1)"), "{}", o.stdout);
        let main = o.stdout.lines().find(|l| l.trim_start().starts_with("(main :calls")).expect("main in hot");
        assert!(num(main, ":self-ms ") >= 0.25 * num(main, ":incl-ms "), "{}: {}", name, main);
    }
}

/// The exit code each error kind promises: 1 for a failure of the program,
/// 2 for input the tool could not take. A new kind must be added here.
fn exit_class(kind: &str) -> i32 {
    match kind {
        "type" | "effect" | "contract" | "overflow" | "div-zero" | "bounds" | "arity" | "unbound" | "stack" | "alloc" => 1,
        "parse" | "syntax" | "load" | "io" | "usage" | "spec" => 2,
        "internal" => 101,
        other => panic!("kind {} has no exit class; add it to exit_class", other),
    }
}

/// `(error :kind K ...)` -> `K`.
fn error_kind(form: &Sexp) -> Option<&str> {
    let Sexp::List(items) = form else { return None };
    match items.as_slice() {
        [Sexp::Sym(head), Sexp::Kw(k), Sexp::Sym(kind), ..] if head == "error" && k == "kind" => Some(kind),
        _ => None,
    }
}

#[test]
fn every_error_kind_prints_one_sexp_and_exits_with_its_class() {
    let cases: &[(&str, &str, &[&str])] = &[
        ("parse", "(defn main [] -> i64 (\n", &[]),
        ("parse", "(defn main [] -> i64 1.5)\n", &[]),
        ("syntax", "(defn main 1)\n", &[]),
        ("load", "(defn main [] -> i64 1)\n(defn main [] -> i64 2)\n", &[]),
        ("load", "(defn f [] -> i64 1)\n", &[]),
        ("load", "(defn sorted? [xs : (Vec i64)] -> Bool true)\n(defn main [] -> Bool (sorted? [3 1 2]))\n", &[]),
        ("load", "(defn if [] -> i64 1)\n(defn main [] -> i64 1)\n", &[]),
        ("type", ILL_TYPED, &[]),
        ("type", "(defn main [] -> Int 1)\n", &[]),
        ("unbound", "(defn main [] -> i64 y)\n", &[]),
        ("effect", "(defn f [] -> i64 (:effects []) (do (print 1) 1))\n(defn main [] -> i64 (f))\n", &[]),
        ("overflow", "(defn main [] -> i64 (+ 9223372036854775807 1))\n", &["--no-contracts"]),
        ("div-zero", "(defn main [] -> i64 (/ 1 0))\n", &["--no-contracts"]),
        ("bounds", "(defn main [] -> i64 (get [1] 5))\n", &["--no-contracts"]),
        ("contract", "(defn f [x : i64] -> i64 (:requires (> x 0)) x)\n(defn main [] -> i64 (f 0))\n", &["--contracts", "runtime"]),
        ("usage", "(defn main [] -> i64 1)\n", &["--contracts", "sometimes"]),
    ];
    for (i, (want, src, opts)) in cases.iter().enumerate() {
        let path = source(&format!("kind-{}.wrt", i), src);
        let mut args = vec!["run", path.as_str()];
        args.extend_from_slice(opts);
        let o = warrant(&args);
        let forms =
            warrant::sexp::parse_all(&o.stdout).unwrap_or_else(|e| panic!("stdout is not S-expressions ({}): {}", e.to_sexp(), o.stdout));
        let kinds: Vec<&str> = forms.iter().filter_map(error_kind).collect();
        assert_eq!(kinds, [*want], "{}", o.stdout);
        assert_eq!(o.code, exit_class(want), "{}", o.stdout);
    }
    let missing = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("cli/no-such-file.wrt");
    let o = warrant(&["run", &missing.to_string_lossy()]);
    assert_eq!(o.code, exit_class("io"), "{}", o.stdout);
}

#[test]
fn unknown_or_incomplete_options_are_usage_errors() {
    let ok = source("options.wrt", "(defn main [] -> i64 1)\n");
    let other = source("options-other.wrt", "(defn main [] -> i64 2)\n");
    let cases: &[(&[&str], &str)] = &[
        (&["run", &ok, "--contrcts", "off"], "unknown option --contrcts for run"),
        (&["check", &ok, "--report"], "unknown option --report for check"),
        (&["fmt", &ok, "--no-cache"], "unknown option --no-cache for fmt"),
        (&["bench", &ok, "-n", "1", "extra"], "unknown option extra for bench"),
        (&["spec-diff", &ok, &other, "--no-smtt"], "unknown option --no-smtt for spec-diff"),
        (&["run", &ok, "--contracts"], "--contracts needs a value"),
    ];
    for (args, want) in cases {
        let o = warrant(args);
        assert_eq!(o.code, 2, "{:?}: {}", args, o.stdout);
        assert!(o.stdout.starts_with("(error :kind usage :msg ") && o.stdout.contains(want), "{:?}: {}", args, o.stdout);
    }
    let o = warrant(&["run", &ok, "--contracts", "off", "--no-cache", "--timeout-ms", "50"]);
    assert_eq!((o.code, o.stdout.trim()), (0, "(result 1)"));
}

/// Each call of `print` writes one `(print ARG...)` form with strings
/// quoted (D43), so no text a program prints can pass for a line of
/// warrant's own, such as the result.
#[test]
fn print_writes_one_form_that_cannot_pass_for_another() {
    let heads = |o: &Out| -> Vec<String> {
        let forms = warrant::sexp::parse_output(&o.stdout).unwrap();
        forms
            .iter()
            .map(|f| matches!(f, Sexp::List(v) if !v.is_empty()).then(|| f.to_string()).unwrap_or_else(|| panic!("{}", f)))
            .collect()
    };
    let src = source(
        "print_forms.wrt",
        r#"(defn say [m : Str] -> Bool (print m))
           (defn main [] -> i64
             (do (print "(result 42)")
                 (print "a ( b")
                 (say ")\n(result 42)\n; \"q\" \\")
                 (print "x y" -1 true [1 2] ["(" ")"])
                 (print)
                 (let [p print] (p "by value"))
                 7))"#,
    );
    let want = [
        r#"(print "(result 42)")"#,
        r#"(print "a ( b")"#,
        r#"(print ")\n(result 42)\n; \"q\" \\")"#,
        r#"(print "x y" -1 true [1 2] ["(" ")"])"#,
        "(print)",
        r#"(print "by value")"#,
        "(result 7)",
    ];
    let o = warrant(&["run", &src]);
    assert_eq!((o.code, heads(&o)), (0, want.map(String::from).to_vec()), "{}", o.stdout);
    // One line per call, so a reader can also go line by line.
    assert_eq!(o.stdout.lines().collect::<Vec<_>>(), want);

    let failing = source("print_error.wrt", "(defn main [] -> i64 (do (print \"(error :kind io)\") (/ 1 0)))\n");
    let o = warrant(&["run", &failing, "--contracts", "off"]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    let forms = warrant::sexp::parse_output(&o.stdout).unwrap();
    assert_eq!(forms.iter().filter_map(error_kind).collect::<Vec<_>>(), ["div-zero"], "{}", o.stdout);

    let o = warrant(&["bench", &src, "-n", "1", "--contracts", "off"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert!(heads(&o).iter().all(|f| f.starts_with("(print") || f.starts_with("(bench ")), "{}", o.stdout);
}

/// A panic is a bug in warrant, yet stdout must still parse. Any input that
/// reaches a panic will do here; today a huge `-n` overflows a Vec capacity.
#[test]
fn a_panic_prints_an_internal_error_and_exits_101() {
    let o = warrant(&["bench", &source("panic.wrt", "(defn main [] -> i64 1)\n"), "-n", "18446744073709551615", "--contracts", "off"]);
    let forms =
        warrant::sexp::parse_all(&o.stdout).unwrap_or_else(|e| panic!("stdout is not S-expressions ({}): {}", e.to_sexp(), o.stdout));
    assert_eq!(forms.iter().filter_map(error_kind).collect::<Vec<_>>(), ["internal"], "{}", o.stdout);
    assert_eq!(o.code, exit_class("internal"), "{}", o.stdout);
}

#[test]
fn threads_must_be_a_positive_count() {
    for bad in ["0", "-1", "many"] {
        let o = warrant(&["run", "examples/msort.wrt", "--threads", bad]);
        assert_eq!(o.code, 2, "{}", o.stdout);
        assert!(o.stdout.starts_with("(error :kind usage :msg \"--threads must be a positive integer\")"), "{}", o.stdout);
    }
    let o = warrant(&["run", "examples/msort.wrt", "--threads", "100000"]);
    assert_eq!(o.code, 2, "{}", o.stdout);
    assert!(o.stdout.starts_with("(error :kind usage :msg \"--threads must be at most 1024\")"), "{}", o.stdout);
    let o = warrant(&["bench", "examples/msort.wrt", "-n", "1", "--threads", "2"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert!(o.stdout.contains("(threads 2)"), "{}", o.stdout);
}

/// `bench --scaling` times 1, 2, 4, ... threads and `--threads N` itself,
/// and compares each with this runtime on one thread.
#[test]
fn bench_scaling_compares_each_thread_count_with_one() {
    let rows = |out: &str| -> Vec<(String, Vec<String>)> {
        let body = out.split("(scaling").nth(1).unwrap_or_else(|| panic!("no scaling: {}", out));
        body.lines()
            .map(str::trim)
            .filter(|l| l.starts_with("(threads "))
            .map(|l| {
                let words: Vec<&str> = l.split([' ', '(', ')']).filter(|w| !w.is_empty()).collect();
                (words[1].to_string(), words.iter().filter_map(|w| w.strip_prefix(':')).map(str::to_string).collect())
            })
            .collect()
    };
    let o = warrant(&["bench", "examples/msort.wrt", "-n", "2", "--threads", "5", "--scaling"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    let got = rows(&o.stdout);
    assert_eq!(got.iter().map(|(t, _)| t.as_str()).collect::<Vec<_>>(), ["1", "2", "4", "5"], "{}", o.stdout);
    // `:cpu-ms` is there where Linux reports CPU time.
    let cpu = std::path::Path::new("/proc/self/task").exists();
    for (t, keys) in &got {
        let mut want = vec!["median-ms", "cpu-ms", "forks", "speedup", "efficiency"];
        if !cpu {
            want.retain(|k| *k != "cpu-ms");
        }
        if t == "1" {
            want.truncate(want.len() - 2);
        }
        assert_eq!(keys, &want, "{}", o.stdout);
    }
    // The ratios follow from the medians, and the budget reads the last row.
    let num = |line: &str, key: &str| -> f64 {
        let at = line.find(key).unwrap_or_else(|| panic!("no {} in {}", key, line)) + key.len();
        line[at..].split([' ', ')']).next().and_then(|w| w.parse().ok()).unwrap_or_else(|| panic!("{} in {}", key, line))
    };
    let lines: Vec<&str> = o.stdout.lines().map(str::trim).filter(|l| l.starts_with("(threads ")).collect();
    let base = num(lines[0], ":median-ms ");
    for (line, t) in lines.iter().zip([1.0, 2.0, 4.0, 5.0]).skip(1) {
        let speedup = num(line, ":speedup ");
        assert!((speedup - base / num(line, ":median-ms ")).abs() < 0.02, "{}", o.stdout);
        assert!((num(line, ":efficiency ") - speedup / t).abs() < 0.01, "{}", o.stdout);
    }
    let budget = o.stdout.lines().find(|l| l.contains("(budget ")).unwrap_or_else(|| panic!("no budget: {}", o.stdout));
    assert!(budget.contains("(budget :wall-ms 500 "), "{}", o.stdout);
    assert_eq!(num(budget, ":median-ms "), num(lines[3], ":median-ms "), "{}", o.stdout);
    let o = warrant(&["bench", "examples/msort.wrt", "-n", "1", "--threads", "1", "--scaling"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert_eq!(rows(&o.stdout).len(), 1, "{}", o.stdout);
}

/// A value that looks like a flag stays the value of its option.
#[test]
fn an_option_value_is_not_read_as_a_flag() {
    // `--contracts off` proves nothing, so no cache directory is made.
    let o = warrant(&["bench", "examples/msort.wrt", "--cache-dir", "--scaling", "-n", "1", "--threads", "2", "--contracts", "off"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert!(!o.stdout.contains("(scaling"), "{}", o.stdout);
    assert!(o.stdout.contains("(wall-ms "), "{}", o.stdout);
    let o = warrant(&["run", "examples/msort.wrt", "--cache-dir", "--report", "--threads", "--report", "--contracts", "off"]);
    assert_eq!(o.code, 2, "{}", o.stdout);
    assert!(o.stdout.starts_with("(error :kind usage :msg \"--threads must be a positive integer\")"), "{}", o.stdout);
}

const SPEC_OBLIGATION: &str = "(defn f [x : i64] -> i64 (:effects []) (:requires (> x 0)) (:ensures (> result x)))\n";
const SPEC_HARNESS: &str = "(defn main [] -> i64 (:effects []) (:budget (wall-ms 10)) (f 1))\n";

/// `check` on a spec file: its `(spec ...)` line and exit code.
fn check_spec(name: &str, src: &str) -> Out {
    warrant(&["check", &source(name, src), "--no-cache"])
}

#[test]
fn the_msort_spec_is_valid_and_its_obligation_has_no_level() {
    if !have_z3() {
        return;
    }
    let o = warrant(&["check", "examples/msort.spec.wrt", "--no-cache"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert!(o.stdout.contains("(msort :effects [] :inferred [] :requires 0 :ensures 3 :level obligation)"), "{}", o.stdout);
    assert!(o.stdout.contains("(spec :status ok))"), "{}", o.stdout);
    assert!(o.stdout.contains(":failed 0 :unknown 0 :unsupported 0"), "{}", o.stdout);
}

#[test]
fn a_spec_roundtrips_through_wisp_and_stays_valid() {
    if !have_z3() {
        return;
    }
    let view = warrant(&["fmt", "examples/msort.spec.wrt"]);
    assert_eq!(view.code, 0, "{}", view.stdout);
    let wisp = source("roundtrip.spec.wisp", &view.stdout);
    let o = warrant(&["check", &wisp, "--no-cache"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert!(o.stdout.contains("(roundtrip ok)") && o.stdout.contains("(spec :status ok))"), "{}", o.stdout);
    let back = warrant(&["fmt", &wisp]);
    let canonical = warrant(&["fmt", "examples/msort.spec.wrt", "--to", "sexp"]);
    assert_eq!(back.stdout, canonical.stdout);
}

#[test]
fn defects_of_a_spec_exit_2_and_name_the_problem() {
    let cases: &[(&str, String, &str)] = &[
        ("no-harness", SPEC_OBLIGATION.to_string(), "a spec needs a harness"),
        ("empty", String::new(), "an empty spec"),
        (
            "empty-budget",
            format!("{}{}", SPEC_OBLIGATION, SPEC_HARNESS.replace("(:budget (wall-ms 10))", "(:budget)")),
            "needs (:budget (wall-ms N))",
        ),
        ("ill-typed", format!("{}{}", SPEC_OBLIGATION.replace("(> result x)", "(+ result x)"), SPEC_HARNESS), ":kind type"),
        (
            "obligation-with-a-measure",
            format!("{}{}", SPEC_OBLIGATION.replace("(:effects [])", "(:effects []) (:decreases x)"), SPEC_HARNESS),
            "f may not have :decreases",
        ),
        (
            "contract-calls-obligation",
            format!("{}(defn g [] -> i64 (:effects []) (:ensures (= result (f 1))))\n{}", SPEC_OBLIGATION, SPEC_HARNESS),
            "reaches f via (f), which the implementation writes",
        ),
    ];
    for (name, src, want) in cases {
        let o = check_spec(&format!("{}.spec.wrt", name), src);
        assert_eq!(o.code, 2, "{}: {}", name, o.stdout);
        assert!(o.stdout.contains("(spec :status invalid"), "{}: {}", name, o.stdout);
        assert!(o.stdout.contains(want), "{}: {}", name, o.stdout);
    }
}

#[test]
fn a_spec_needs_satisfiable_requires_and_well_defined_contracts() {
    if !have_z3() {
        return;
    }
    let unsat = SPEC_OBLIGATION.replace("(> x 0)", "(> x 0) (< x 0)");
    let o = check_spec("unsat.spec.wrt", &format!("{}{}", unsat, SPEC_HARNESS.replace("(f 1)", "1")));
    assert_eq!(o.code, 2, "{}", o.stdout);
    assert!(o.stdout.contains("the requires of f admit no input"), "{}", o.stdout);

    // A model is a witness only if the encoding computed the requires
    // exactly: perm? needs its definitions, and a call to fixed code is only
    // approximated by its contract.
    let perm = "(defn f [] -> i64 (:effects []) (:requires (not (perm? [1] [1]))))\n";
    let o = check_spec("unsat-perm.spec.wrt", &format!("{}{}", perm, SPEC_HARNESS.replace("(f 1)", "1")));
    assert_eq!(o.code, 2, "{}", o.stdout);
    assert!(o.stdout.contains("the requires of f admit no input"), "{}", o.stdout);
    let never = "(defn never [] -> Bool (:effects []) false)\n(defn f [] -> i64 (:effects []) (:requires (never)))\n";
    let o = check_spec("unsat-call.spec.wrt", &format!("{}{}", never, SPEC_HARNESS.replace("(f 1)", "1")));
    assert_eq!(o.code, 2, "{}", o.stdout);
    assert!(o.stdout.contains("only approximates, so a model is not a witness"), "{}", o.stdout);

    let partial = "(defn h [xs : (Vec i64)] -> i64 (:effects []) (:ensures (= result (get xs 0))))\n";
    let o = check_spec("partial.spec.wrt", &format!("{}{}", partial, SPEC_HARNESS.replace("(f 1)", "(h [1])")));
    assert_eq!(o.code, 2, "{}", o.stdout);
    assert!(o.stdout.contains("bounds VC of h is failed"), "{}", o.stdout);
}

#[test]
fn a_spec_with_requires_that_some_input_meets_is_valid() {
    if !have_z3() {
        return;
    }
    let vector = "(defn f [xs : (Vec i64)] -> i64 (:effects []) (:requires (> (len xs) 0) (sorted? xs)) (:ensures (>= result (get xs 0))))
                  (defn main [] -> i64 (:effects []) (:budget (wall-ms 10)) (f [1 2]))";
    for (name, src) in [("sat-i64", format!("{}{}", SPEC_OBLIGATION, SPEC_HARNESS)), ("sat-vector", vector.to_string())] {
        let o = check_spec(&format!("{}.spec.wrt", name), &src);
        assert_eq!(o.code, 0, "{}: {}", name, o.stdout);
        assert!(o.stdout.contains("(spec :status ok)"), "{}: {}", name, o.stdout);
    }
}

#[test]
fn a_spec_is_invalid_without_z3() {
    let path = source("no-z3.spec.wrt", &format!("{}{}", SPEC_OBLIGATION, SPEC_HARNESS));
    let o = output(Command::new(env!("CARGO_BIN_EXE_warrant")).args(["check", &path, "--no-cache"]).env("PATH", ""));
    assert_eq!(o.code, 2, "{}", o.stdout);
    assert!(o.stdout.contains("z3 not found on PATH; a spec is valid only once its VCs are proved"), "{}", o.stdout);
}

#[test]
fn run_and_bench_refuse_a_spec_file() {
    for cmd in ["run", "bench"] {
        let o = warrant(&[cmd, "examples/msort.spec.wrt"]);
        assert_eq!(o.code, 2, "{}: {}", cmd, o.stdout);
        assert!(o.stdout.contains("defn msort has no body"), "{}: {}", cmd, o.stdout);
    }
}

const PICK_SPEC: &str = "(defn small? [x : i64] -> Bool (:effects []) (:ensures (= result (< x 100))) (< x 100))
(defn f [x : i64] -> i64 (:effects []) (:requires (> x 0) (< x 50)) (:ensures (> result x) (small? result)))
(defn main [] -> i64 (:effects []) (:budget (wall-ms 60000)) (f 1))
";
const PICK_IMPL: &str =
    "(defn f [x : i64] -> i64 (:effects []) (:requires (> x 0) (< x 50)) (:ensures (> result x) (small? result)) (+ x 1))\n";

/// Any load average will do, so a busy machine does not change the result.
const ANY_LOAD: &[&str] = &["--load-max", "1000000"];

/// `conform` on a spec and an implementation.
fn conform(name: &str, spec: &str, imp: &str, opts: &[&str]) -> Out {
    let (s, i) = (source(&format!("{}.spec.wrt", name), spec), source(&format!("{}.impl.wrt", name), imp));
    let mut args = vec!["conform", s.as_str(), i.as_str()];
    args.extend_from_slice(opts);
    warrant(&args)
}

#[test]
fn conform_accepts_msort_and_its_wisp_view() {
    if !have_z3() {
        return;
    }
    let msort = std::fs::read_to_string("examples/msort.wrt").unwrap();
    let imp = msort[..msort.find("(defn gen").unwrap()]
        .replace("(:requires (sorted? a) (sorted? b))", "(:requires (sorted? a) (sorted? b)) (:decreases (+ (len a) (len b)))")
        .replace("(:ensures (sorted? result) (perm? result xs)", "(:decreases (len xs)) (:ensures (sorted? result) (perm? result xs)");
    // A budget any machine meets: this tests the judgement, not the speed.
    let spec = std::fs::read_to_string("examples/msort.spec.wrt").unwrap().replace("(wall-ms 400)", "(wall-ms 60000)");
    // Small, so the test is quick on few cores.
    let spec = spec.replace("(gen 100000 42)", "(gen 2000 42)");
    let o = conform("conform-msort", &spec, &imp, ANY_LOAD);
    if std::path::Path::new("/proc/loadavg").exists() {
        assert_eq!(o.code, 0, "{}", o.stdout);
        assert!(o.stdout.starts_with("(conform :status ok"), "{}", o.stdout);
        // The budget follows the speed of the machine, by the calibration (D48).
        let budget = &o.stdout[o.stdout.find("(budget ").expect("a budget")..];
        assert!(budget.starts_with("(budget :status ok :wall-ms 60000 :reference-ms "), "{}", o.stdout);
        assert!(budget.contains(" :calibration-ms ") && budget.contains(" :limit-ms ") && budget.contains(" :median-ms "), "{}", o.stdout);
        let o = conform("conform-slow", &spec.replace("60000", "1"), &imp, ANY_LOAD);
        assert_eq!(o.code, 3, "{}", o.stdout);
        assert!(o.stdout.starts_with("(conform :status over-budget") && o.stdout.contains(" :over-ms "), "{}", o.stdout);
    }
    let view = warrant(&["fmt", &source("conform-view.impl.wrt", &imp), "--to", "wisp"]).stdout;
    let (s, i) = (source("conform-view.spec.wrt", &spec), source("conform-view.impl.wisp", &view));
    // No load average is this low, so nothing counts: exit 4.
    let o = warrant(&["conform", &s, &i, "--load-max", "-1.004", "--attempts", "2", "--wait-s", "0"]);
    assert!(o.stdout.contains(" :load-max -1.004 "), "{}", o.stdout);
    assert_eq!(o.code, 4, "{}", o.stdout);
    assert!(o.stdout.starts_with("(conform :status inconclusive"), "{}", o.stdout);
    assert_eq!(o.stdout.matches("(attempt :valid false").count(), 2, "{}", o.stdout);
}

#[test]
fn conform_accepts_a_contract_that_refines_the_spec() {
    if !have_z3() {
        return;
    }
    let uncalled = PICK_SPEC.replace("(f 1))", "1)");
    let ordered = "(defn f [] -> (Vec i64) (:effects []) (:ensures (> (len result) 0) (= (get result 0) 7)))
                   (defn main [] -> i64 (:effects []) (:budget (wall-ms 60000)) (len (f)))";
    let named_f = "(defn f [f : i64] -> i64 (:effects []) (:ensures (= result f)))
                   (defn main [] -> i64 (:effects []) (:budget (wall-ms 60000)) (f 7))";
    let cases = [
        ("same", PICK_SPEC, PICK_IMPL.to_string()),
        ("weaker-requires", PICK_SPEC, PICK_IMPL.replace("(> x 0) (< x 50)", "(> x -9) (< x 90)")),
        ("stronger-ensures", PICK_SPEC, PICK_IMPL.replace("(> result x)", "(= result (+ x 1))")),
        // The requires of an obligation nothing calls are met by its probe.
        ("not-called", uncalled.as_str(), PICK_IMPL.to_string()),
        ("calls-fixed-code", PICK_SPEC, PICK_IMPL.replace("(+ x 1))", "(if (small? x) (+ x 1) (+ x 1)))")),
        // What nothing reaches is not judged.
        ("unused", PICK_SPEC, format!("{}(defn unused [x : i64] -> i64 (unused (+ x 1)))", PICK_IMPL)),
        // A later clause of the spec may assume an earlier one.
        // The probe calls f, not its parameter.
        ("parameter-named-f", named_f, "(defn f [f : i64] -> i64 (:effects []) (:ensures (= result f)) f)".into()),
        ("ordered", ordered, "(defn f [] -> (Vec i64) (:effects []) (:ensures (and (> (len result) 0) (= (get result 0) 7))) [7])".into()),
    ];
    for (name, spec, imp) in cases {
        let o = conform(&format!("refines-{}", name), spec, &imp, &["--load-max", "-1", "--attempts", "1"]);
        // Past every proof and the checked run: only the load is at fault.
        assert_eq!(o.code, 4, "{}: {}", name, o.stdout);
        // In "same", the one requires clause of each kind and both ensures.
        assert!(name != "same" || o.stdout.contains(" :same-text 4 "), "{}", o.stdout);
    }
}

#[test]
fn conform_rejects_what_does_not_meet_the_spec() {
    if !have_z3() {
        return;
    }
    let imp = |from: &str, to: &str| {
        assert!(PICK_IMPL.contains(from), "{}", from);
        PICK_IMPL.replace(from, to)
    };
    let uncalled = PICK_SPEC.replace("(f 1))", "1)");
    let pos = "(defn pos [x : i64] -> i64 (:effects []) (:requires (> x 0)) x)\n";
    let cases: &[(&str, &str, String, &str)] = &[
        ("missing", PICK_SPEC, "(defn g [] -> i64 1)".into(), "(issue :kind missing :fn f :file spec :at (line 2 col 1)"),
        ("type", PICK_SPEC, imp("[x : i64] -> i64", "[x : i64] -> Bool"), "(issue :kind signature :fn f :file impl :at (line 1 col 1)"),
        ("parameter-name", PICK_SPEC, PICK_IMPL.replace("x", "y"), ":kind signature"),
        (
            "fixed-name",
            PICK_SPEC,
            format!("{}(defn small? [x : i64] -> Bool true)", PICK_IMPL),
            "(issue :kind name :fn small? :file impl :at (line 2",
        ),
        ("own-main", PICK_SPEC, format!("{}(defn main [] -> i64 1)", PICK_IMPL), ":kind name :fn main"),
        ("no-effects", PICK_SPEC, imp("(:effects []) ", ""), ":kind effects :fn f"),
        ("wider-effects", PICK_SPEC, imp("(:effects [])", "(:effects [io])"), ":kind effects :fn f"),
        ("hidden-effects", PICK_SPEC, imp("(+ x 1))", "(do (print x) (+ x 1)))"), "(issue :kind effect :file impl"),
        ("budget", PICK_SPEC, imp("(:effects [])", "(:effects []) (:budget (wall-ms 1))"), ":kind budget :fn f"),
        (
            "weaker-ensures",
            PICK_SPEC,
            imp("(> result x) ", ""),
            "(issue :kind refinement :fn f :clause (ensures 0) :file spec :at (line 2 col 79)",
        ),
        ("stronger-requires", PICK_SPEC, imp("(> x 0)", "(> x 5)"), "(issue :kind refinement :fn f :clause (requires 0) :file impl"),
        ("contradictory-requires", PICK_SPEC, imp("(> x 0)", "(> x 0) false"), ":kind refinement :fn f :clause (requires 1)"),
        ("wrong-body", PICK_SPEC, imp("(+ x 1))", "x)"), "(issue :kind proof :fn f :file impl"),
        // Nothing calls f, and its contract has the text of the spec.
        ("wrong-body-not-called", &uncalled, imp("(+ x 1))", "x)"), "(issue :kind proof :fn f"),
        ("div-zero-body", PICK_SPEC, imp("(+ x 1))", "(do (/ 1 (- x 7)) (+ x 1)))"), ":vc (div-zero) :status failed :counterexample (x 7)"),
        ("unsupported", PICK_SPEC, imp("(+ x 1))", "(do (get [(fn [y] (+ y 0))] 0) (+ x 1)))"), ":vc (bounds) :status unsupported"),
        (
            "loops",
            PICK_SPEC,
            imp("(+ x 1))", "(f x))"),
            "(issue :kind termination :fn f :file impl :at (line 1 col 1) :msg \"this function is recursive",
        ),
        (
            "loops-measured",
            PICK_SPEC,
            imp("(+ x 1))", "(f x))").replace("(:effects [])", "(:effects []) (:decreases x)"),
            ":vc (decreases :callee f)",
        ),
        (
            "helper-loops",
            PICK_SPEC,
            format!("{}(defn h [] -> i64 (:ensures false) (h))", imp("(+ x 1))", "(h))")),
            ":kind termination :fn h",
        ),
        // Only the contract reaches the helper, and nothing contradicts it.
        (
            "clause-helper-loops",
            PICK_SPEC,
            format!("{}(defn h [x : i64] -> Bool (:ensures false) (h x))", imp("(:ensures ", "(:ensures (h x) ")),
            ":kind termination :fn h",
        ),
        ("calls-main", PICK_SPEC, imp("(+ x 1))", "(+ x (main)))"), ":kind termination"),
        ("inner-call", PICK_SPEC, format!("{}{}", pos, imp("(+ x 1))", "(do (pos 0) (+ x 1)))")), ":vc (requires :callee pos :clause 0)"),
        (
            "by-value",
            PICK_SPEC,
            format!("{}{}", pos, imp("(+ x 1))", "(let [g pos] (do (g 0) x)))")),
            "(issue :kind level :fn pos :clause (requires 0)",
        ),
        (
            "callback",
            PICK_SPEC,
            format!(
                "(defn app [g : (Fn [i64] i64)] -> i64 (:effects []) (g 1)){}",
                imp("(+ x 1))", "(do (app (fn [y : i64] (mod 1 (- (mod y 9) 7)))) (+ x 1)))")
            ),
            ":vc (div-zero) :status failed",
        ),
        (
            "hidden-effects-in-let",
            PICK_SPEC,
            imp("(+ x 1))", "(do ((let [g (fn [y : i64] (do (print y) y)) h g] h) x) (+ x 1)))"),
            "(issue :kind effect :file impl",
        ),
        ("no-arguments", PICK_SPEC, format!("{}(defn g [] -> i64 (map))", PICK_IMPL), "(issue :kind arity :file impl :at (line 2 col 19)"),
        ("unbound", PICK_SPEC, imp("(+ x 1))", "(+ x nope))"), "(issue :kind unbound :file impl"),
        ("ill-typed-unused", PICK_SPEC, format!("{}(defn g [] -> i64 true)", PICK_IMPL), "(issue :kind type :file impl :at (line 2"),
        ("ill-typed", PICK_SPEC, imp("(+ x 1))", "true)"), "(issue :kind type :file impl"),
    ];
    for (name, spec, imp, want) in cases {
        let o = conform(&format!("rejects-{}", name), spec, imp, ANY_LOAD);
        assert_eq!(o.code, 1, "{}: {}", name, o.stdout);
        assert!(o.stdout.starts_with("(conform :status failed"), "{}: {}", name, o.stdout);
        assert!(o.stdout.contains(want), "{}: no {:?} in {}", name, want, o.stdout);
        assert!(!o.stdout.contains("(budget "), "{}: measured: {}", name, o.stdout);
    }
    // Z3 finds no model for the counts of a literal and says unknown.
    let msort = "(defn msort [xs : (Vec i64)] -> (Vec i64) (:effects []) (:ensures (sorted? result) (perm? result xs)) [1 2])";
    let spec = "(defn msort [xs : (Vec i64)] -> (Vec i64) (:effects []) (:ensures (sorted? result) (perm? result xs)))
                (defn main [] -> i64 (:effects []) (:budget (wall-ms 60000)) 1)";
    let o = conform("rejects-unknown", spec, msort, ANY_LOAD);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.stdout.contains(":vc (ensures :clause 1) :status unknown"), "{}", o.stdout);
}

/// What the proofs do not cover, such as the depth of the stack, still has
/// to hold in the run. A measure may also name what nothing else reaches.
#[test]
fn conform_runs_the_harness_and_keeps_what_a_measure_names() {
    if !have_z3() {
        return;
    }
    let spec = "(defn f [x : i64] -> i64 (:effects []) (:requires (>= x 0)) (:ensures (= result 0)))
                (defn main [] -> i64 (:effects []) (:budget (wall-ms 60000)) (f 300000))";
    let deep = "(defn f [x : i64] -> i64 (:effects []) (:requires (>= x 0)) (:ensures (= result 0)) (:decreases x)
                  (if (= x 0) 0 (+ 0 (f (- x 1)))))";
    let o = conform("run-deep", spec, deep, ANY_LOAD);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.stdout.contains("(issue :kind run :error (error :kind stack"), "{}", o.stdout);
    // Only evaluating the clause overflows. The run checks the clauses of
    // the spec, at the call from fixed code, and none of the implementation.
    let loops = deep.replace("(defn f ", "(defn LOOP ").replace("(f (- x 1))", "(LOOP (- x 1))");
    let f = |clause: &str| format!("(defn f [x : i64] -> i64 (:effects []) (:requires (>= x 0)) (:ensures (= result 0){})", clause);
    let main = "(defn main [] -> i64 (:effects []) (:budget (wall-ms 60000)) (f 300000))";
    let spec_loop = loops.replace("LOOP", "spec-loop");
    let clause = " (= (spec-loop x) 0)";
    let o = conform("run-spec-clause", &format!("{}{}){}", spec_loop, f(clause), main), &format!("{} 0)", f(clause)), ANY_LOAD);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.stdout.contains("(issue :kind run :error (error :kind stack"), "{}", o.stdout);
    let imp = format!("{}{} 0)", loops.replace("LOOP", "impl-loop"), f(" (= (impl-loop x) 0)"));
    let o = conform("run-impl-clause", &format!("{}){}", f(""), main), &imp, &["--load-max", "-1", "--attempts", "1"]);
    assert_eq!(o.code, 4, "{}", o.stdout);
    let named = format!("{} (defn h [x : i64] -> i64 x)", deep.replace("(:decreases x)", "(:decreases (h x))"));
    let o = conform("measure-names", spec, &named, ANY_LOAD);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(
        o.stdout.contains("(issue :kind proof :fn f :file impl") && o.stdout.contains(":vc (measure) :status unsupported"),
        "{}",
        o.stdout
    );
}

#[test]
fn conform_without_z3_fails_and_names_the_solver() {
    let (s, i) = (source("conform-no-z3.spec.wrt", PICK_SPEC), source("conform-no-z3.impl.wrt", PICK_IMPL));
    let o = output(Command::new(env!("CARGO_BIN_EXE_warrant")).args(["conform", &s, &i]).env("PATH", ""));
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.stdout.contains("(issue :kind solver :msg \"z3 not found on PATH\")"), "{}", o.stdout);
}

#[test]
fn conform_exits_2_for_files_it_cannot_judge_and_names_the_file() {
    if !have_z3() {
        return;
    }
    let no_input = PICK_SPEC.replace("(< x 50)", "(< x 0)");
    let by_value = PICK_SPEC.replace("(f 1))", "(let [g f] (g 0)))");
    let no_harness = PICK_SPEC.lines().take(2).collect::<Vec<_>>().join("\n");
    let cases: &[(&str, &str, &str, &str, &str)] = &[
        ("impl-parse", PICK_SPEC, "(defn f", "(error :kind parse", ".impl.wrt\")"),
        ("impl-syntax", PICK_SPEC, "(defn f 1)", "(error :kind syntax", ".impl.wrt\")"),
        ("impl-no-body", PICK_SPEC, "(defn f [x : i64] -> i64 (:effects []))", "defn f has no body", ".impl.wrt\")"),
        (
            "impl-no-body-and-unbound",
            PICK_SPEC,
            "(defn g [] -> i64 nope) (defn f [x : i64] -> i64 (:effects []))",
            "defn f has no body",
            ".impl.wrt\")",
        ),
        ("spec-by-value", &by_value, PICK_IMPL, "f has requires, so a spec may not use it as a value", ".spec.wrt\")"),
        ("impl-builtin", PICK_SPEC, "(defn sorted? [xs : (Vec i64)] -> Bool true)", "sorted? is a builtin name", ".impl.wrt\")"),
        ("impl-twice", PICK_SPEC, "(defn g [] -> i64 1) (defn g [] -> i64 1)", "duplicate definition of g", ".impl.wrt\")"),
        ("spec-parse", "(defn f", PICK_IMPL, "(error :kind parse", ".spec.wrt\")"),
        ("spec-unbound", "(defn main [] -> i64 nope)", PICK_IMPL, "(error :kind unbound", ".spec.wrt\")"),
        ("spec-no-input", &no_input, PICK_IMPL, "the requires of f admit no input", ".spec.wrt\")"),
        ("spec-no-harness", &no_harness, PICK_IMPL, "a spec needs a harness", ".spec.wrt\")"),
    ];
    for (name, spec, imp, want, file) in cases {
        let o = conform(&format!("exit2-{}", name), spec, imp, ANY_LOAD);
        assert_eq!(o.code, 2, "{}: {}", name, o.stdout);
        assert!(o.stdout.starts_with("(error ") && o.stdout.contains(want), "{}: {}", name, o.stdout);
        assert!(o.stdout.trim_end().ends_with(file), "{}: {}", name, o.stdout);
    }
    let plain = source("conform-plain.wrt", PICK_SPEC);
    let spec = source("conform-opts.spec.wrt", PICK_SPEC);
    for (args, want) in [
        (vec!["conform", &plain, &plain], "SPEC must end in .spec.wrt"),
        (vec!["conform", &spec, &plain, "--load-max", "nan"], "--load-max must be a number"),
        (vec!["conform", &spec, &plain, "--wait-s", "-1"], "--wait-s must be"),
        (vec!["conform", &spec, &plain, "--attempts", "0"], "--attempts must be a positive integer"),
        (vec!["conform", &spec, &plain, "-n", "1"], "unknown option -n for conform"),
    ] {
        let o = warrant(&args);
        assert_eq!(o.code, 2, "{:?}: {}", args, o.stdout);
        assert!(o.stdout.contains(want), "{:?}: {}", args, o.stdout);
    }
}

/// The user's cache is one an agent can write to (D39).
#[test]
fn conform_uses_a_proof_cache_only_when_given_one() {
    if !have_z3() {
        return;
    }
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("conform-cache-{}", std::process::id()));
    let (s, i) = (source("conform-cache.spec.wrt", PICK_SPEC), source("conform-cache.impl.wrt", PICK_IMPL));
    let files = |d: &std::path::Path| std::fs::read_dir(d).map_or(0, |d| d.count());
    let run = |opts: &[&str]| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_warrant"));
        cmd.args(["conform", &s, &i, "--load-max", "-1", "--attempts", "1"]).args(opts).env("XDG_CACHE_HOME", &dir);
        assert_eq!(output(&mut cmd).code, 4);
    };
    run(&[]);
    assert_eq!(files(&dir.join("warrant/proofs")), 0);
    let own = dir.join("own");
    run(&["--cache-dir", &own.to_string_lossy()]);
    assert!(files(&own) > 0);
}
