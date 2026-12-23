//! Records at run time and through the commands (M4-2). The proofs about them
//! are in `src/vc.rs` and `tests/encoding.rs`, the ways around a spec in
//! `tests/bypass.rs`.
#![expect(clippy::disallowed_methods, reason = "these tests start the warrant binary")]

use std::path::Path;
use std::process::Command;
use warrant::ast::lower;
use warrant::contracts::{Checks, Mode};
use warrant::ir::Program;
use warrant::rt::{Interp, Pool};
use warrant::sexp::parse_all_spanned;

const DECLS: &str = "(record P [x : i64 tags : (Vec i64)])
(record Q [p : P s : Str])
";

/// What `main` returns, or the kind and message of its error, and the vector
/// elements the run copied. No type checking, as with `--no-typecheck`.
fn run_on(src: &str, threads: usize) -> (Result<String, String>, u64) {
    let src = format!("{}{}", DECLS, src);
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || {
            let (forms, spans) = parse_all_spanned(&src).unwrap();
            let m = lower(&forms, &spans).unwrap_or_else(|e| panic!("{}\n{}", e.to_sexp(), src));
            let prog = Program::new(&m, &Checks::new(&m, Mode::Runtime, None));
            let mut it = Interp::new(&prog, false);
            let r = Pool::new(threads).unwrap().call_main(&mut it);
            (r.map(|v| prog.show(&v)).map_err(|e| format!("{} {}", e.kind, e.msg)), it.prof.vec_elems)
        })
        .unwrap()
        .join()
        .unwrap()
}

fn run(src: &str) -> Result<String, String> {
    let one = run_on(src, 1).0;
    assert_eq!(one, run_on(src, 4).0, "on 4 threads: {}", src);
    one
}

#[test]
fn records_are_made_read_copied_and_compared() {
    let p = "(P :x 1 :tags [2 3])";
    for (body, want) in [
        (p.to_string(), p),
        (format!("(P.x {})", p), "1"),
        (format!("(P.with {} :x 5)", p), "(P :x 5 :tags [2 3])"),
        (format!("(Q :p (P.with {} :tags []) :s \"a b\")", p), "(Q :p (P :x 1 :tags []) :s \"a b\")"),
        // The value that was copied stays as it was.
        (
            format!("(let [p {} q (P.with p :x 5 :tags (cons 1 (P.tags p)))] [p q p])", p),
            "[(P :x 1 :tags [2 3]) (P :x 5 :tags [1 2 3]) (P :x 1 :tags [2 3])]",
        ),
        (format!("(let [p {}] [(P.tags p) (P.tags p)])", p), "[[2 3] [2 3]]"),
        (format!("(let [p {}] (do (P.with p :x (P.x (P.with p :x 9))) (P.x p)))", p), "1"),
        (
            format!("(let [ps [{p} {p}]] (do (map P.tags ps) (map (fn [q] (P.with q :x 0)) ps) ps))", p = p),
            "[(P :x 1 :tags [2 3]) (P :x 1 :tags [2 3])]",
        ),
        (format!("(map P.x [{} (P :x 7 :tags [])])", p), "[1 7]"),
        (format!("(= {} (P :x 1 :tags (slice [1 2 3] 1 3)))", p), "true"),
        (format!("(= {} (P :x 1 :tags [2 4]))", p), "false"),
        (format!("(= [{p}] [(P.with {p} :x 2)])", p = p), "false"),
        // The parts of `with` run in the order they are written.
        ("(P.with (P :x (/ 1 0) :tags []) :x (get [] 0))".into(), "div-zero (/ 1 0)"),
        ("(P :x (get [] 0) :tags [(/ 1 0)])".into(), "bounds (get v 0) on vec of len 0"),
    ] {
        let got = run(&format!("(defn main [] -> i64 {})", body));
        assert_eq!(got.unwrap_or_else(|e| e), want, "{}", body);
    }
}

#[test]
fn calls_in_the_fields_of_an_argument_may_run_in_parallel() {
    let src = "(defn fib [n : i64] -> i64 (if (< n 2) n (+ (fib (- n 1)) (fib (- n 2)))))
        (defn sum [a : P b : P] -> i64 (+ (P.x a) (P.x b)))
        (defn mk [n : i64] -> P (P :x (fib n) :tags []))
        (defn main [] -> i64 (sum (mk 15) (P.with (mk 14) :x (+ (fib 10) (fib 11)))))";
    assert_eq!(run(src).as_deref(), Ok("754"));
}

#[test]
fn a_contract_reads_a_record_the_body_updates() {
    let src =
        "(defn bump [p : P] -> P (:ensures (= (P.x result) (+ 1 (P.x p))) (= (P.tags result) (P.tags p))) (P.with p :x (+ 1 (P.x p))))
        (defn main [] -> P (bump (bump (P :x 0 :tags [1]))))";
    assert_eq!(run(src).as_deref(), Ok("(P :x 2 :tags [1])"));
    let wrong = src.replace(":x (+ 1 (P.x p)))", ":x (+ 1 (P.x p)) :tags [])");
    assert!(run(&wrong).unwrap_err().starts_with("contract ensures failed in bump"));
}

#[test]
fn without_type_checking_a_wrong_record_is_an_error_and_not_a_panic() {
    let q = "(Q :p 1 :s 2)";
    for (body, want) in [
        (format!("(P.x {})", q), "type (P.x ...) expects P, got Q"),
        ("(P.x 1)".into(), "type (P.x ...) expects P, got i64"),
        (format!("(P.with {} :x 1)", q), "type (P.with ...) expects P, got Q"),
        ("(P.x)".into(), "arity P.x expects 1 args, got 0"),
        ("(P.x 1 2)".into(), "arity P.x expects 1 args, got 2"),
        (format!("(map P.x [{}])", q), "type (P.x ...) expects P, got Q"),
        (format!("(+ 1 {})", q), "type (+ ...) expects i64, got record"),
        (format!("({} 1)", q), "type cannot call a value of type record"),
    ] {
        assert_eq!(run(&format!("(defn main [] -> i64 {})", body)), Err(want.into()), "{}", body);
    }
    assert_eq!(run(&format!("(defn main [] -> i64 (= {} (P :x 1 :tags 2)))", q)).as_deref(), Ok("false"));
}

/// Elements copied when a vector in a record grows by one, `n` times.
fn growth(step: &str, n: u64) -> u64 {
    let src = format!(
        "(defn grow [n : i64 p : P] -> P (if (= n 0) p (grow (- n 1) {})))
         (defn main [] -> i64 (len (P.tags (grow {} (P :x 0 :tags [0])))))",
        step, n
    );
    let (len, copied) = run_on(&src, 1);
    assert_eq!(len, Ok((n + 1).to_string()));
    copied
}

#[test]
fn a_vector_read_last_from_a_record_grows_in_place() {
    // `docs/agent-guide.md` says to write it like this.
    let step = "(let [x (P.x p) tags (P.tags p)] (P :x x :tags (cons n tags)))";
    let (a, b) = (growth(step, 2000), growth(step, 4000));
    assert!(b as f64 <= 2.5 * a as f64 && b <= 10 * 4000, "{} copies at n=2000, {} at n=4000", a, b);
    // `with` still holds the vector while the new one is made.
    assert!(growth("(P.with p :tags (cons n (P.tags p)))", 2000) > 2000 * 2000 / 2);
}

struct Out {
    code: i32,
    stdout: String,
}

fn source(name: &str, text: &str) -> String {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("records");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join(name), text).unwrap();
    dir.join(name).to_str().unwrap().to_string()
}

fn warrant(args: &[&str]) -> Out {
    let o = Command::new(env!("CARGO_BIN_EXE_warrant")).args(args).output().unwrap();
    Out { code: o.status.code().unwrap_or(-1), stdout: String::from_utf8(o.stdout).unwrap() }
}

const SPEC: &str = "(record Order [id : i64 qty : i64 tags : (Vec i64)])
(record Cart [orders : (Vec Order) limit : i64])
(defn fits? [c : Cart] -> Bool (:effects [])
  (:ensures (= result (all? (fn [o] (<= (Order.qty o) (Cart.limit c))) (Cart.orders c))))
  (all? (fn [o] (<= (Order.qty o) (Cart.limit c))) (Cart.orders c)))
(defn add [c : Cart o : Order] -> Cart (:effects [])
  (:requires (all? (fn [x] (<= (Order.qty x) (Cart.limit c))) (Cart.orders c)) (<= (Order.qty o) (Cart.limit c)))
  (:ensures (fits? result) (= (Cart.limit result) (Cart.limit c))))
(defn main [] -> Cart (:effects []) (:budget (wall-ms 60000)) (add (Cart :orders [] :limit 5) (Order :id 1 :qty 2 :tags [])))
";

#[test]
fn the_commands_take_records() {
    if warrant::solver::Z3::find_for_test(2000).is_none() {
        return;
    }
    let spec = source("cart.spec.wrt", SPEC);
    let o = warrant(&["check", &spec]);
    assert!(o.code == 0 && o.stdout.contains("(roundtrip ok)") && o.stdout.contains("(spec :status ok)"), "{}", o.stdout);
    // The Wisp view is the same spec.
    let wisp = source("cart.spec.wisp", &warrant(&["fmt", &spec]).stdout);
    let o = warrant(&["spec-diff", &spec, &wisp]);
    assert!(o.code == 0 && o.stdout.contains("(spec)\n  (impl)"), "{}", o.stdout);

    // Every contract has the same text, so only the declaration can tell.
    for (from, to, how) in [("(Vec i64)])", "(Vec Str)])", "changed"), ("(record Cart", "(record New [n : i64])\n(record Cart", "added")] {
        let new = SPEC.replace(from, to);
        assert_ne!(new, SPEC);
        let o = warrant(&["spec-diff", &spec, &source("cart-new.spec.wrt", &new)]);
        assert_eq!(o.code, i32::from(how == "changed"), "{}", o.stdout);
        assert!(o.stdout.contains(&format!(" :clause type :change {}", how)), "{}", o.stdout);
    }

    // `[]` for the orders meets the contract too: the spec forgets to say
    // that the order was added, and `reject` tells.
    let lost = "(defn add [c : Cart o : Order] -> Cart (:effects []) (Cart.with c :orders []))
        (defn main [] -> Cart (add (Cart :orders [] :limit 5) (Order :id 1 :qty 2 :tags [])))";
    let o = warrant(&["reject", &spec, &source("lost.wrt", lost)]);
    assert!(o.code == 1 && o.stdout.contains("(result (Cart :orders [] :limit 5))"), "{}", o.stdout);
    let over = lost.replace(":orders [])", ":orders [(Order.with o :qty 9)])");
    let o = warrant(&["reject", &spec, &source("over.wrt", &over)]);
    assert!(o.code == 0 && o.stdout.starts_with("(reject :status rejected :fn add :clause (ensures 0)"), "{}", o.stdout);
}
