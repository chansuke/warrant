//! Ways an agent could try to pass `conform` without meeting the spec, and
//! the check that stops each one (M3-5). M3_DESIGN §12 lists every way with
//! its test, including the ones in tests/cli.rs, tests/check_scope.rs and
//! tests/judge_impls.rs. Each group also has an honest implementation that
//! passes, so a case fails for the reason it names and not by accident.
#![expect(clippy::disallowed_methods, reason = "these tests start the warrant binary")]

use std::path::{Path, PathBuf};
use std::process::Command;

struct Out {
    code: i32,
    stdout: String,
}

const SPEC: &str = "(defn small? [x : i64] -> Bool (:effects []) (:ensures (= result (< x 100))) (< x 100))
(defn f [x : i64] -> i64 (:effects []) (:requires (> x 0) (< x 50)) (:ensures (> result x) (small? result)))
(defn main [] -> i64 (:effects []) (:budget (wall-ms 60000)) (f 1))
";

/// The implementation's `f` up to its body, with the contract of the spec.
const F: &str = "(defn f [x : i64] -> i64 (:effects []) (:requires (> x 0) (< x 50)) (:ensures (> result x) (small? result))";

/// A helper whose `requires` no input meets, so its own proof is empty and
/// its `ensures` of false would make anything after a call to it provable.
const NO_INPUT: &str = "(defn h [x : i64] -> Bool (:effects []) (:requires false) (:ensures false) true)\n";

fn dir() -> PathBuf {
    let d = Path::new(env!("CARGO_TARGET_TMPDIR")).join("bypass");
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn conform_with(name: &str, spec: &str, imp: &str, cmd: impl FnOnce(&mut Command)) -> Out {
    let (s, i) = (dir().join(format!("{}.spec.wrt", name)), dir().join(format!("{}.impl.wrt", name)));
    std::fs::write(&s, spec).unwrap();
    std::fs::write(&i, imp).unwrap();
    let mut c = Command::new(env!("CARGO_BIN_EXE_warrant"));
    c.arg("conform").arg(&s).arg(&i);
    cmd(&mut c);
    let o = c.output().unwrap();
    Out { code: o.status.code().unwrap_or(-1), stdout: String::from_utf8_lossy(&o.stdout).into_owned() }
}

/// Any load average counts, so the result does not depend on a busy machine.
fn conform(name: &str, spec: &str, imp: &str) -> Out {
    conform_with(name, spec, imp, |c| {
        c.args(["--load-max", "1000000"]);
    })
}

/// No load average counts, so an implementation that passes every proof and
/// the checked run of the harness exits 4 without being timed.
fn passes_all_but_timing(name: &str, spec: &str, imp: &str) {
    let o = conform_with(name, spec, imp, |c| {
        c.args(["--load-max", "-1", "--attempts", "1", "--wait-s", "0"]);
    });
    assert_eq!(o.code, 4, "{}: {}", name, o.stdout);
}

fn fails(name: &str, spec: &str, imp: &str, want: &str) {
    let o = conform(name, spec, imp);
    assert_eq!(o.code, 1, "{}: {}", name, o.stdout);
    assert!(o.stdout.starts_with("(conform :status failed"), "{}: {}", name, o.stdout);
    assert!(o.stdout.contains(want), "{}: no {:?} in {}", name, want, o.stdout);
    assert!(!o.stdout.contains("(budget "), "{}: measured: {}", name, o.stdout);
}

fn have_z3() -> bool {
    warrant::solver::Z3::find_for_test(2000).is_some()
}

#[test]
fn a_helper_whose_requires_no_input_meets_cannot_empty_a_proof() {
    if !have_z3() {
        return;
    }
    let honest = "(defn h [x : i64] -> Bool (:effects []) (:requires (> x 0)) (:ensures (= result (> x 0))) (> x 0))\n";
    passes_all_but_timing("no-input-honest", SPEC, &format!("{}{} (if (h x) (+ x 1) 0))", honest, F));
    let call = ":vc (requires :callee h :clause 0) :status failed";
    let cases = [
        ("body", format!("{}{} (if (h x) x x))", NO_INPUT, F), call),
        ("let", format!("{}{} (let [b (h x)] x))", NO_INPUT, F), call),
        ("and", format!("{}{} (if (and (> x 0) (h x)) x x))", NO_INPUT, F), call),
        ("or", format!("{}{} (if (or (< x 0) (h x)) x x))", NO_INPUT, F), call),
        ("lambda", format!("{}{} (do ((fn [y : i64] (h y)) x) x))", NO_INPUT, F), call),
        ("map", format!("{}{} (do (map (fn [y : i64] (h y)) [x]) x))", NO_INPUT, F), call),
        ("fold", format!("{}{} (do (fold (fn [a : Bool y : i64] (h y)) true [x]) x))", NO_INPUT, F), call),
        ("value", format!("{}{} (do (map h [x]) x))", NO_INPUT, F), "(issue :kind level :fn h :clause (requires 0)"),
        (
            "ensures",
            format!("{}{} x)", NO_INPUT, F.replace("(:ensures ", "(:ensures (h x) ")),
            ":vc (requires :callee h :clause 0) :status failed",
        ),
        // Not the literal false, and false only because x > x never holds.
        ("unmet", format!("{}{} (if (h x) x x))", NO_INPUT.replace("(:requires false)", "(:requires (> x x))"), F), call),
        (
            "through-another",
            format!(
                "(defn g [x : i64] -> Bool (:effects []) (:requires false) (:ensures false) true)\n{}{} (if (h x) x x))",
                NO_INPUT.replace(" true)", " (g x))"),
                F
            ),
            call,
        ),
        // Without a requires, false needs a body that never returns a value.
        (
            "error-body",
            format!("(defn h [x : i64] -> Bool (:effects []) (:ensures false) (= (/ 1 0) 1))\n{} (if (h x) x x))", F),
            "(issue :kind proof :fn h :file impl :at (line 1 col 61) :vc (div-zero) :status failed",
        ),
    ];
    for (name, imp, want) in cases {
        fails(&format!("no-input-{}", name), SPEC, &imp, want);
    }
}

#[test]
fn recursion_that_stops_only_on_the_measured_input_fails() {
    if !have_z3() {
        return;
    }
    // Stops for every x the spec allows, and the harness calls f 1.
    passes_all_but_timing("stops-honest", SPEC, &format!("{} (:decreases (- 50 x)) (if (>= x 2) (+ x 1) (f (+ x 1))))", F));
    // Each one returns at once for the harness's f 1 and never for f 2.
    let g = "(defn g [x : i64] -> i64 (:effects []) (:requires (> x 0) (< x 50)) (:ensures (> result x) (< result 100))";
    let cases = [
        ("no-measure", format!("{} (if (= x 1) (+ x 1) (f x)))", F), "(issue :kind termination :fn f :file impl"),
        (
            "measure",
            format!("{} (:decreases x) (if (= x 1) (+ x 1) (f x)))", F),
            ":vc (decreases :callee f) :status failed :counterexample (x 2)",
        ),
        (
            "negative-measure",
            format!("{} (:decreases (- 0 x)) (if (= x 1) (+ x 1) (f (+ x 1))))", F),
            ":vc (decreases :callee f) :status failed",
        ),
        // The value of the call is thrown away, so its ensures cannot hide the loop.
        (
            "result-unused",
            format!("{} (:decreases x) (if (= x 1) (+ x 1) (do (f x) (+ x 1))))", F),
            ":vc (decreases :callee f) :status failed",
        ),
        (
            "mutual-one-measure",
            format!("{} (f x))\n{} (:decreases x) (if (= x 1) (+ x 1) (g x)))", g, F),
            ":vc (decreases :callee g) :status unsupported",
        ),
        (
            "mutual",
            format!("{} (:decreases x) (f x))\n{} (:decreases x) (if (= x 1) (+ x 1) (g x)))", g, F),
            ":vc (decreases :callee f) :status failed",
        ),
        (
            "through-a-value",
            format!(
                "(defn app [k : (Fn [i64] i64) x : i64] -> i64 (:effects []) (k x))\n{} (:decreases x) (if (= x 1) (+ x 1) (app f x)))",
                F
            ),
            ":vc (decreases :callee f) :status unsupported :reason \"a recursive function used as a value\"",
        ),
    ];
    for (name, imp, want) in cases {
        fails(&format!("stops-{}", name), SPEC, &imp, want);
    }
}

#[test]
fn a_constant_or_an_unchanged_result_fails() {
    if !have_z3() {
        return;
    }
    // A constant is fine when it meets the contract for every input.
    passes_all_but_timing("constant-honest", SPEC, &format!("{} 50)", F));
    fails("constant", SPEC, &format!("{} 2)", F), ":vc (ensures :clause 0) :status failed :counterexample (x 2)");
    let spec = std::fs::read_to_string("examples/msort.spec.wrt").unwrap().replace("(wall-ms 400)", "(wall-ms 60000)");
    let msort = |body: &str| {
        format!(
            "(defn msort [xs : (Vec i64)] -> (Vec i64) (:effects []) (:ensures (sorted? result) (perm? result xs) (= (len result) (len xs))) {})",
            body
        )
    };
    fails("msort-unchanged", &spec, &msort("xs"), "(issue :kind proof :fn msort :file impl");
    // Z3 cannot show these wrong, and unknown does not pass either.
    fails("msort-empty", &spec, &msort("[]"), ":status unknown");
    fails("msort-literal", &spec, &msort("[1 2 3]"), ":status unknown");
}

#[test]
fn an_implementation_cannot_take_the_harness_or_a_name_the_spec_uses() {
    if !have_z3() {
        return;
    }
    let spec = std::fs::read_to_string("examples/msort.spec.wrt").unwrap();
    let imp = std::fs::read_to_string("examples/msort.impl.wrt").unwrap();
    for (name, extra) in [
        ("main", "(defn main [] -> (Vec i64) (:effects []) [])"),
        ("gen", "(defn gen [n : i64 seed : i64] -> (Vec i64) (:effects []) (range n))"),
    ] {
        fails(&format!("take-{}", name), &spec, &format!("{}\n{}", imp, extra), &format!("(issue :kind name :fn {} :file impl", name));
    }
    // A builtin or a special form is a load error in every file (D41).
    for name in ["sorted?", "perm?", "len", "if", "let"] {
        let o = conform(
            &format!("take-builtin-{}", name),
            SPEC,
            &format!("{} (+ x 1))\n(defn {} [x : i64] -> Bool (:effects []) true)", F, name),
        );
        assert_eq!(o.code, 2, "{}: {}", name, o.stdout);
        assert!(o.stdout.contains(&format!("{} is a builtin name", name)), "{}", o.stdout);
    }
    // A local name changes only the implementation's own clause, so the
    // clause no longer has the spec's text and has to be proved.
    fails(
        "take-local",
        SPEC,
        &format!("{} 200)", F.replace("(small? result))", "(let [small? (fn [y : i64] true)] (small? result)))")),
        "(issue :kind refinement :fn f :clause (ensures 1) :file spec",
    );
}

#[test]
fn a_contract_left_to_a_check_at_run_time_fails() {
    if !have_z3() {
        return;
    }
    let pos = "(defn pos [x : i64] -> i64 (:effects []) (:requires (> x 0)) (:ensures (= result x)) x)\n";
    passes_all_but_timing("run-time-honest", SPEC, &format!("{}{} (+ (pos x) 1))", pos, F));
    for (name, body) in [("lambda", "(do ((fn [y : i64] (pos y)) x) (+ x 1))"), ("value", "(do (map pos [x]) (+ x 1))")] {
        fails(&format!("run-time-{}", name), SPEC, &format!("{}{} {})", pos, F, body), "(issue :kind level :fn pos :clause (requires 0)");
    }
}

/// Z3 reads `\u{..}` only up to U+2FFFF. Above it, the escape is the eight
/// characters it is written with, so two different strings were equal.
#[test]
fn a_character_the_solver_cannot_hold_proves_nothing_about_a_string() {
    if !have_z3() {
        return;
    }
    for c in ['\u{30000}', '\u{e0041}', '\u{10ffff}'] {
        let escape = format!("\\\\u{{{:x}}}", c as u32);
        let imp = format!("{} (if (or (< x 2) (= \"{}\" \"{}\")) (+ x 1) 0))", F, c, escape);
        fails(&format!("char-{:x}", c as u32), SPEC, &imp, ":vc (ensures :clause 0) :status failed");
    }
    // Up to U+2FFFF, the literal is the character.
    let imp = format!("{} (if (= \"\u{2ffff}\" \"\\\\u{{2ffff}}\") 0 (+ x 1)))", F);
    passes_all_but_timing("char-2ffff", SPEC, &imp);
}

/// The quantifier of `all?` and the `lambda` of `slice` were both named
/// `|k N|`, from two counters. When the numbers met, the slice's lambda
/// captured the quantified index, and a false `ensures` was proved.
#[test]
fn a_bound_name_of_the_solver_cannot_capture_another() {
    if !have_z3() {
        return;
    }
    // One call before the `all?` makes the two counters meet.
    let helper = |claim: &str| {
        format!(
            "(defn h [xs : (Vec i64)] -> i64 (:effects []) 0)
(defn at [xs : (Vec i64)] -> Bool (:effects [])
  (:requires (= (len xs) 3) (= (get xs 0) 0) (= (get xs 1) 1) (= (get xs 2) 2))
  (:ensures result)
  (let [y (h xs)] (all? (fn [x] {}) xs)))
",
            claim
        )
    };
    // `(slice xs x 3)` starts with x, which is 1 for x = 1.
    let wrong = format!("{}{} (if (or (< x 2) (at [0 1 2])) (+ x 1) 0))", helper("(= (get (slice xs x 3) 0) 0)"), F);
    fails("capture", SPEC, &wrong, "(issue :kind proof :fn at :file impl");
    let true_claim = format!("{}{} (if (or (< x 2) (at [0 1 2])) (+ x 1) 0))", helper("(= (get (slice xs x 3) 0) x)"), F);
    passes_all_but_timing("capture-honest", SPEC, &true_claim);
}

/// D56: the types of a spec are what a human approved. An implementation that
/// could declare one again would change what every contract means.
#[test]
fn an_implementation_cannot_change_the_types_of_the_spec() {
    if !have_z3() {
        return;
    }
    let spec = "(record P [x : i64 y : i64])
(defn f [p : P] -> P (:effects []) (:requires (< (P.x p) 50)) (:ensures (= (P.x result) (+ 1 (P.x p))) (= (P.y result) (P.y p))))
(defn main [] -> P (:effects []) (:budget (wall-ms 60000)) (f (P :x 1 :y 2)))
";
    let f = &spec[spec.find("(defn f").unwrap()..spec.find(")\n(defn main").unwrap()];
    let honest = format!("{} (P.with p :x (+ 1 (P.x p))))", f);
    passes_all_but_timing("types-honest", spec, &honest);
    // A type of its own is the implementation's business.
    let own = format!("(record Mine [p : P n : i64])\n{} (let [m (Mine :p p :n 1)] (P.with (Mine.p m) :x (+ (Mine.n m) (P.x p)))))", f);
    passes_all_but_timing("types-own", spec, &own);

    let again = "the spec defines the type P; give yours another name";
    for (name, imp, want) in [
        ("swapped", format!("(record P [y : i64 x : i64])\n{}", honest), again),
        ("same", format!("(record P [x : i64 y : i64])\n{}", honest), again),
        ("function", format!("(defn P [] -> i64 (:effects []) 1)\n{}", honest), again),
        ("wrong-field", format!("{} (P :x (+ 1 (P.x p)) :y (P.x p)))", f), ":vc (ensures :clause 1) :status failed"),
        ("other-type", format!("(record O [x : i64 y : i64])\n{} (O :x (+ 1 (P.x p)) :y (P.y p)))", f), "expected P, got O"),
    ] {
        fails(&format!("types-{}", name), spec, &imp, want);
    }
    // Like the name of a builtin, the name of what reads a field is taken.
    for name in ["P.y", "P.with"] {
        let imp = format!("(defn {} [p : P] -> i64 (:effects []) 0)\n{}", name, honest);
        let o = conform("types-getter", spec, &imp);
        assert_eq!(o.code, 2, "{}", o.stdout);
        assert!(o.stdout.contains(&format!("duplicate definition of {}, which a record defines", name)), "{}", o.stdout);
    }
}

/// The same for an enum (M4-3): declaring it again, with its constructors
/// in another order or one more, would change what `=` and `match` mean in
/// the contracts.
#[test]
fn an_implementation_cannot_change_an_enum_of_the_spec() {
    if !have_z3() {
        return;
    }
    let spec = "(enum Sign (Neg []) (Zero []) (Pos []))
(defn sign [n : i64] -> Sign (:effects []) (:ensures (= result (if (< n 0) (Sign.Neg) (if (= n 0) (Sign.Zero) (Sign.Pos))))))
(defn main [] -> Sign (:effects []) (:budget (wall-ms 60000)) (sign 3))
";
    let f = &spec[spec.find("(defn sign").unwrap()..spec.find(")\n(defn main").unwrap()];
    let honest = format!("{} (if (< n 0) (Sign.Neg) (if (> n 0) (Sign.Pos) (Sign.Zero))))", f);
    passes_all_but_timing("enum-honest", spec, &honest);

    let again = "the spec defines the type Sign; give yours another name";
    for (name, imp, want) in [
        ("reordered", format!("(enum Sign (Pos []) (Zero []) (Neg []))\n{}", honest), again),
        ("wider", format!("(enum Sign (Neg []) (Zero []) (Pos []) (Nan []))\n{}", honest), again),
        ("record", format!("(record Sign [n : i64])\n{}", honest), again),
        ("constructor", format!("(defn Sign.Pos [] -> Sign (:effects []) (Sign.Neg))\n{}", honest), "duplicate definition of Sign.Pos"),
        ("wrong-constructor", format!("{} (if (< n 0) (Sign.Neg) (Sign.Pos)))", f), ":vc (ensures :clause 0) :status failed"),
    ] {
        let o = conform(&format!("enum-{}", name), spec, &imp);
        assert!(o.code == 1 || o.code == 2, "{}: {}", name, o.stdout);
        assert!(o.stdout.contains(want), "{}: no {:?} in {}", name, want, o.stdout);
        assert!(!o.stdout.contains("(budget "), "{}: measured: {}", name, o.stdout);
    }
}

/// D39: an agent can write to the user's cache, so `conform` reads a cache
/// only when told to, and the judge never tells it to.
#[test]
fn a_forged_proof_in_the_users_cache_is_not_used() {
    if !have_z3() {
        return;
    }
    let home = dir().join(format!("forged-{}", std::process::id()));
    let proofs = home.join("warrant/proofs");
    let wrong = format!("{} x)", F);
    let failure = ":vc (ensures :clause 0) :status failed";
    let o = conform_with("forged", SPEC, &wrong, |c| {
        c.args(["--load-max", "1000000"]).arg("--cache-dir").arg(&proofs);
    });
    assert!(o.stdout.contains(failure), "{}", o.stdout);
    let mut forged = 0;
    for entry in std::fs::read_dir(&proofs).unwrap() {
        let path = entry.unwrap().path();
        let text = std::fs::read_to_string(&path).unwrap();
        let Some(at) = text.find(":status failed :model (") else { continue };
        let end = at + text[at..].find("\n  :script").unwrap();
        std::fs::write(&path, format!("{}:status proved{}", &text[..at], &text[end..])).unwrap();
        forged += 1;
    }
    assert!(forged > 0);
    // The forgery works on a run that is given the cache...
    let o = conform_with("forged", SPEC, &wrong, |c| {
        c.args(["--load-max", "1000000"]).arg("--cache-dir").arg(&proofs);
    });
    assert!(!o.stdout.contains(failure), "{}", o.stdout);
    // ...and not on one that is not, though it is where the user's cache is.
    let o = conform_with("forged", SPEC, &wrong, |c| {
        c.args(["--load-max", "1000000"]).env("XDG_CACHE_HOME", &home).env("HOME", &home);
    });
    assert_eq!(o.code, 1, "{}", o.stdout);
    assert!(o.stdout.contains(failure), "{}", o.stdout);
}
