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
(enum E (A [x : i64 tags : (Vec i64)]) (B []))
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

#[test]
fn enums_are_made_matched_and_compared() {
    let a = "(E.A :x 1 :tags [2 3])";
    let sum = "(fn [e] (match e (E.A [:x x :tags t] (+ x (len t))) (E.B [] -1)))";
    for (body, want) in [
        (a.to_string(), a),
        ("(E.B)".into(), "(E.B)"),
        (format!("[{} (E.B)]", a), "[(E.A :x 1 :tags [2 3]) (E.B)]"),
        (format!("(map {} [{} (E.B) (E.A :x 5 :tags [])])", sum, a), "[3 -1 5]"),
        ("(match (P :x 4 :tags [1]) (P [:tags t] (cons 0 t)))".to_string(), "[0 1]"),
        (
            format!("(Q :p (match {} (E.A [:x x :tags t] (P :x x :tags t)) (E.B [] (P :x 0 :tags []))) :s \"\")", a),
            "(Q :p (P :x 1 :tags [2 3]) :s \"\")",
        ),
        (format!("[(= {} (E.A :x 1 :tags (slice [9 2 3] 1 3))) (= {} (E.B)) (= (E.B) (E.B))]", a, a), "[true false true]"),
        // The value that was taken apart stays as it was.
        (format!("(let [e {}] [(match e (E.A [:tags t] (cons 0 t)) (E.B [] [])) e])", a), "[[0 2 3] (E.A :x 1 :tags [2 3])]"),
        // Only the arm that matches runs.
        ("(match (E.B) (E.A [] (/ 1 0)) (E.B [] 7))".into(), "7"),
        ("(match (/ 1 0) (E.A [] 1) (E.B [] 2))".into(), "div-zero (/ 1 0)"),
    ] {
        let got = run(&format!("(defn main [] -> i64 {})", body));
        assert_eq!(got.unwrap_or_else(|e| e), want, "{}", body);
    }
}

#[test]
fn without_type_checking_a_match_on_another_value_is_an_error_and_not_a_panic() {
    for (of, want) in [("1", "type (match ...) expects E, got i64"), ("(P :x 1 :tags [])", "type (match ...) expects E, got P")] {
        let body = format!("(match {} (E.A [] 1) (E.B [] 2))", of);
        assert_eq!(run(&format!("(defn main [] -> i64 {})", body)), Err(want.into()), "{}", body);
    }
    assert_eq!(run("(defn main [] -> i64 (+ 1 (E.B)))"), Err("type (+ ...) expects i64, got enum".into()));
}

#[test]
fn a_cons_in_an_arm_is_in_tail_position() {
    // Deeper than the limit on calls, so it runs only as a loop (D29).
    let src = "(defn count [e : E] -> (Vec i64)
          (match e (E.A [:x x :tags t] (if (= x 0) t (cons x (count (E.A :x (- x 1) :tags t))))) (E.B [] [])))
        (defn main [] -> i64 (len (count (E.A :x 300000 :tags [0]))))";
    assert_eq!(run(src).as_deref(), Ok("300001"));
}

#[test]
fn calls_in_the_arms_of_a_match_may_run_in_parallel() {
    let src = "(defn fib [n : i64] -> i64 (if (< n 2) n (+ (fib (- n 1)) (fib (- n 2)))))
        (defn f [e : E] -> i64 (match e (E.A [:x x] (+ (fib x) (fib (- x 1)))) (E.B [] (+ (fib 3) (fib 4)))))
        (defn main [] -> i64 (+ (f (E.A :x 15 :tags [])) (f (E.B))))";
    assert_eq!(run(src).as_deref(), Ok("992"));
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
    // A match takes the fields out too (§6 of M4_DESIGN).
    let step = "(match p (P [:x x :tags tags] (P :x x :tags (cons n tags))))";
    let (a, b) = (growth(step, 2000), growth(step, 4000));
    assert!(b as f64 <= 2.5 * a as f64 && b <= 10 * 4000, "{} copies at n=2000, {} at n=4000", a, b);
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

/// `perm?` on values without vectors (M4-4): every field counts, and so does
/// the constructor.
#[test]
fn perm_compares_records_and_enums_at_run_time() {
    let r = |x: i64| format!("(R :k {} :q {})", x % 2, x);
    for (a, b, want) in [
        (format!("[{} {} {}]", r(1), r(2), r(3)), format!("[{} {} {}]", r(3), r(1), r(2)), "true"),
        // The same keys, another quantity.
        (format!("[{} {}]", r(1), r(2)), format!("[{} {}]", r(3), r(2)), "false"),
        (format!("[{} {}]", r(1), r(1)), format!("[{}]", r(1)), "false"),
        ("[(F.A :x 1) (F.B) (F.A :x 2)]".into(), "[(F.A :x 2) (F.A :x 1) (F.B)]".into(), "true"),
        ("[(F.A :x 1) (F.B)]".into(), "[(F.A :x 1) (F.A :x 1)]".into(), "false"),
        ("[\"b\" \"a\" \"a\"]".into(), "[\"a\" \"b\" \"a\"]".into(), "true"),
        ("[\"b\" \"a\"]".into(), "[\"a\" \"a\"]".into(), "false"),
        ("[true false true]".into(), "[true true false]".into(), "true"),
    ] {
        let src = format!("(record R [k : i64 q : i64]) (enum F (A [x : i64]) (B []))\n(defn main [] -> Bool (perm? {} {}))", a, b);
        assert_eq!(run_balance(&src).as_deref(), Ok(want), "{}", src);
    }
    // Without type checking, a vector in an element is an error, not a wrong
    // answer.
    let got = run("(defn main [] -> Bool (perm? [(P :x 1 :tags [1])] [(P :x 1 :tags [2])]))");
    assert_eq!(got, Err("type (perm? ...) counts elements without vectors or functions, got record".into()));
}

/// The example of M4-4 in M4_DESIGN §8: merge sort of records by a key is
/// proved, with `perm?` on the records themselves.
#[test]
fn sorting_records_by_a_key_is_proved() {
    if warrant::solver::Z3::find_for_test(2000).is_none() {
        return;
    }
    let src = "(record Order [key : i64 qty : i64])
(defn merge [a : (Vec Order) b : (Vec Order)] -> (Vec Order) (:effects [])
  (:requires (sorted? (map Order.key a)) (sorted? (map Order.key b)))
  (:ensures (sorted? (map Order.key result)) (perm? result (concat a b))
    (= (len result) (+ (len a) (len b)))
    (or (empty? result)
        (and (not (empty? a)) (= (get result 0) (get a 0)))
        (and (not (empty? b)) (= (get result 0) (get b 0)))))
  (if (empty? a) b
    (if (empty? b) a
      (if (<= (Order.key (get a 0)) (Order.key (get b 0)))
        (cons (get a 0) (merge (rest a) b))
        (cons (get b 0) (merge a (rest b)))))))
(defn osort [xs : (Vec Order)] -> (Vec Order) (:effects [])
  (:ensures (sorted? (map Order.key result)) (perm? result xs) (= (len result) (len xs)))
  (let [n (len xs)]
    (if (<= n 1) xs
      (let [h (/ n 2)] (merge (osort (slice xs 0 h)) (osort (slice xs h n)))))))
(defn main [] -> (Vec Order) (:effects [])
  (osort [(Order :key 3 :qty 1) (Order :key 1 :qty 2) (Order :key 2 :qty 3) (Order :key 1 :qty 4)]))
";
    let path = source("osort.wrt", src);
    let o = warrant(&["check", &path, "--no-cache"]);
    assert!(o.code == 0 && o.stdout.contains(":failed 0 :unknown 0 :unsupported 0"), "{}", o.stdout);
    for f in ["merge", "osort"] {
        assert!(o.stdout.contains(&format!("({} :effects [] :inferred [] :requires", f)), "{}", o.stdout);
    }
    assert!(!o.stdout.contains("runtime-checked"), "{}", o.stdout);
    let o = warrant(&["run", &path]);
    assert_eq!(o.stdout.trim(), "(result [(Order :key 1 :qty 2) (Order :key 1 :qty 4) (Order :key 2 :qty 3) (Order :key 3 :qty 1)])");
    // Dropping the head of `b` keeps the keys sorted, but not the records.
    let wrong = src.replace("(cons (get b 0) (merge a (rest b)))", "(merge a (rest b))");
    let o = warrant(&["check", &source("osort-wrong.wrt", &wrong), "--no-cache"]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.stdout.contains("(vc :fn merge :kind ensures :clause 1"), "{}", o.stdout);
}

const BALANCE: &str = "(enum Acct (Open [balance : i64]) (Closed []))
(enum Cmd (Deposit [amount : i64]) (Withdraw [amount : i64]) (Close []))
(defn ok? [s : Acct] -> Bool (:effects [])
  (:ensures (= result (match s (Acct.Open [:balance b] (>= b 0)) (Acct.Closed [] true))))
  (match s (Acct.Open [:balance b] (>= b 0)) (Acct.Closed [] true)))
(defn step [s : Acct c : Cmd] -> Acct (:effects [])
  (:requires (ok? s))
  (:ensures (ok? result))
  (match s
    (Acct.Open [:balance b]
      (match c
        (Cmd.Deposit [:amount a] (if (and (>= a 0) (<= a 1000000) (<= b 1000000000)) (Acct.Open :balance (+ b a)) s))
        (Cmd.Withdraw [:amount a] (if (and (>= a 0) (<= a b)) (Acct.Open :balance (- b a)) s))
        (Cmd.Close [] (Acct.Closed))))
    (Acct.Closed [] s)))
";

/// The example of M4-3 in M4_DESIGN §8: the balance never goes below zero
/// is proved, and without the check of the balance the counterexample can be
/// pasted into a program that breaks the contract.
#[test]
fn the_balance_is_proved_and_a_counterexample_runs() {
    if warrant::solver::Z3::find_for_test(2000).is_none() {
        return;
    }
    let o = warrant(&["check", &source("balance.wrt", BALANCE)]);
    assert!(o.code == 0 && o.stdout.contains(":failed 0 :unknown 0 :unsupported 0"), "{}", o.stdout);
    // Its `requires` is proved where it is called, and nothing calls it here.
    assert!(o.stdout.contains("(step :effects [] :inferred [] :requires 1 :ensures 1 :level runtime-checked :clauses (requires [runtime-checked] ensures [proved]))"), "{}", o.stdout);

    let wrong = BALANCE.replace("(and (>= a 0) (<= a b))", "(>= a 0)");
    let o = warrant(&["check", &source("balance-wrong.wrt", &wrong)]);
    let out = warrant::sexp::parse_output(&o.stdout).unwrap();
    let found = counterexample(&out).unwrap_or_else(|| panic!("no counterexample: {}", o.stdout));
    let warrant::sexp::Sexp::List(items) = found else { panic!("not a list: {}", o.stdout) };
    let [_, s, _, c] = items.as_slice() else { panic!("not two values: {}", o.stdout) };
    let (s, c) = (warrant::sexp::flat(s), warrant::sexp::flat(c));
    let main = format!("(defn main [] -> Acct (step {} {}))", s, c);
    let ran = run_balance(&format!("{}{}", wrong, main));
    assert_eq!(ran, Err("contract ensures failed in step: (ok? result)".into()), "{}", main);
    // The honest version leaves the account as it was.
    assert_eq!(run_balance(&format!("{}{}", BALANCE, main)), Ok(s.clone()), "{}", main);

    // A match without the arm for a closed account is a type error.
    let partial = BALANCE.replace("\n    (Acct.Closed [] s)))", "))");
    let o = warrant(&["check", &source("balance-partial.wrt", &partial)]);
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(
        o.stdout
            .starts_with("(error :kind type :at (line 9 col 3) :msg \"the match misses Acct.Closed; write an arm for each constructor\")"),
        "{}",
        o.stdout
    );
}

/// The value after the first `:counterexample` in the output.
fn counterexample(forms: &[warrant::sexp::Sexp]) -> Option<&warrant::sexp::Sexp> {
    use warrant::sexp::Sexp;
    forms.iter().enumerate().find_map(|(i, f)| match f {
        Sexp::Kw(k) if k == "counterexample" => forms.get(i + 1),
        Sexp::List(items) => counterexample(items),
        _ => None,
    })
}

/// What `main` returns with every contract checked, without the declarations
/// of the other tests.
fn run_balance(src: &str) -> Result<String, String> {
    let (forms, spans) = parse_all_spanned(src).unwrap();
    let m = lower(&forms, &spans).unwrap();
    let prog = Program::new(&m, &Checks::new(&m, Mode::Runtime, None));
    Interp::new(&prog, false).call_main().map(|v| prog.show(&v)).map_err(|e| format!("{} {}", e.kind, e.msg))
}

const LEDGER: &str = "(enum Acct (Open [balance : i64]) (Closed []))
(enum Cmd (Deposit [amount : i64]) (Withdraw [amount : i64]) (Close []))
(defn ok? [s : Acct] -> Bool (:effects [])
  (:ensures (= result (match s (Acct.Open [:balance b] (>= b 0)) (Acct.Closed [] true))))
  (match s (Acct.Open [:balance b] (>= b 0)) (Acct.Closed [] true)))
(defn step [s : Acct c : Cmd] -> Acct (:effects [])
  (:requires (match s (Acct.Open [:balance b] (>= b 0)) (Acct.Closed [] true)))
  (:ensures (ok? result)))
(defn main [] -> Acct (:effects []) (:budget (wall-ms 60000)) (step (Acct.Open :balance 1) (Cmd.Withdraw :amount 1)))
";

#[test]
fn the_commands_take_enums() {
    if warrant::solver::Z3::find_for_test(2000).is_none() {
        return;
    }
    let spec = source("ledger.spec.wrt", LEDGER);
    let o = warrant(&["check", &spec]);
    assert!(o.code == 0 && o.stdout.contains("(roundtrip ok)") && o.stdout.contains("(spec :status ok)"), "{}", o.stdout);
    let wisp = source("ledger.spec.wisp", &warrant(&["fmt", &spec]).stdout);
    let o = warrant(&["spec-diff", &spec, &wisp]);
    assert!(o.code == 0 && o.stdout.contains("(spec)\n  (impl)"), "{}", o.stdout);

    // A new constructor weakens the spec, though no contract changed (D56).
    let more = LEDGER.replace("(Close []))", "(Close []) (Reopen []))");
    let o = warrant(&["spec-diff", &spec, &source("ledger-more.spec.wrt", &more)]);
    assert!(o.code == 1 && o.stdout.contains("Cmd :clause type :change changed :verdict weakened"), "{}", o.stdout);

    let honest = "(defn step [s : Acct c : Cmd] -> Acct (:effects [])
          (:requires (match s (Acct.Open [:balance b] (>= b 0)) (Acct.Closed [] true)))
          (:ensures (ok? result))
          (match s (Acct.Open [:balance b]
                     (match c (Cmd.Deposit [:amount a] (if (and (>= a 0) (<= a 1000) (<= b 1000000)) (Acct.Open :balance (+ b a)) s))
                              (Cmd.Withdraw [:amount a] (if (and (>= a 0) (<= a b)) (Acct.Open :balance (- b a)) s))
                              (Cmd.Close [] (Acct.Closed))))
                   (Acct.Closed [] s)))";
    let o = warrant(&["conform", &spec, &source("ledger.impl.wrt", honest), "--load-max", "1000000"]);
    assert!(o.code == 0 && o.stdout.contains("(conform :status ok"), "{}", o.stdout);
    // Without the check of the balance, `step` overdraws, and the proof
    // shows how.
    let overdrawn = honest.replace("(and (>= a 0) (<= a b))", "(>= a 0)");
    let o = warrant(&["conform", &spec, &source("overdrawn.impl.wrt", &overdrawn), "--load-max", "1000000"]);
    assert!(o.code == 1 && o.stdout.contains(":counterexample (s (Acct.Open :balance "), "{}", o.stdout);
    let shown = format!("{}\n(defn main [] -> Acct (step (Acct.Open :balance 0) (Cmd.Withdraw :amount 1)))", overdrawn);
    let o = warrant(&["reject", &spec, &source("overdrawn.wrt", &shown)]);
    assert!(o.code == 0 && o.stdout.starts_with("(reject :status rejected :fn step :clause (ensures 0)"), "{}", o.stdout);
}
