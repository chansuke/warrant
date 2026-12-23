//! `warrant reject SPEC BAD`, and the wrong implementations in
//! `examples/X.bad/` that each spec in `examples/` must rule out (D52).
#![expect(clippy::disallowed_methods, reason = "these tests start the warrant binary")]

use std::path::{Path, PathBuf};
use std::process::Command;
use warrant::sexp::{flat, parse_all, parse_output, Sexp};

struct Out {
    code: i32,
    stdout: String,
}

fn reject(spec: &Path, bad: &Path, opts: &[&str]) -> Out {
    let o = Command::new(env!("CARGO_BIN_EXE_warrant")).arg("reject").arg(spec).arg(bad).args(opts).output().unwrap();
    let stdout = String::from_utf8(o.stdout).unwrap();
    assert!(parse_output(&stdout).is_ok(), "not S-expressions: {}", stdout);
    Out { code: o.status.code().unwrap_or(-1), stdout }
}

fn source(name: &str, text: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("reject");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join(name), text).unwrap();
    dir.join(name)
}

fn sorted_files(dir: &Path) -> Vec<PathBuf> {
    let mut files: Vec<PathBuf> = std::fs::read_dir(dir).into_iter().flatten().map(|e| e.unwrap().path()).collect();
    files.sort();
    files
}

/// Each spec in `examples/`, by name, with its wrong implementations.
fn examples() -> Vec<(String, PathBuf, Vec<PathBuf>)> {
    let specs = sorted_files(Path::new("examples")).into_iter().filter_map(|spec| {
        let name = spec.file_name()?.to_str()?.strip_suffix(".spec.wrt")?.to_string();
        let bad = sorted_files(&Path::new("examples").join(format!("{}.bad", name)));
        Some((name, spec, bad))
    });
    specs.collect()
}

fn forms(path: &Path) -> Vec<Sexp> {
    parse_all(&std::fs::read_to_string(path).unwrap()).unwrap()
}

fn is_defn(form: &Sexp, name: &str) -> bool {
    matches!(form, Sexp::List(items) if matches!(&items[1], Sexp::Sym(s) if s == name))
}

fn text(forms: &[Sexp]) -> String {
    forms.iter().map(|f| flat(f) + "\n").collect()
}

#[test]
fn every_spec_in_examples_rejects_its_wrong_implementations() {
    let all = examples();
    assert!(all.len() >= 2);
    for (name, spec, bads) in all {
        assert!(!bads.is_empty(), "{} has no wrong implementation: add examples/{}.bad/NAME.wrt", spec.display(), name);
        for bad in bads {
            let o = reject(&spec, &bad, &[]);
            assert_eq!(o.code, 0, "{}", o.stdout);
            assert!(o.stdout.starts_with("(reject :status rejected"), "{}", o.stdout);

            // With the right body the same input passes, so the body is what
            // the spec rejects.
            let mut right = forms(Path::new(&format!("examples/{}.impl.wrt", name)));
            right.extend(forms(&bad).into_iter().filter(|f| is_defn(f, "main")));
            let stem = bad.file_stem().unwrap().to_str().unwrap();
            let o = reject(&spec, &source(&format!("right-{}-{}.wrt", name, stem), &text(&right)), &[]);
            assert_eq!((o.code, o.stdout.starts_with("(reject :status admitted")), (1, true), "{}", o.stdout);
        }
    }
}

/// Clauses that follow from the others, so nothing can break them alone.
const IMPLIED: &[(&str, &str)] = &[("msort", "(= (len result) (len xs))")];

/// The wrong implementations of a spec are enough when none of its
/// `ensures` can go without one of them getting through.
#[test]
fn dropping_a_clause_of_a_spec_in_examples_is_noticed() {
    let mut dropped = 0;
    for (name, spec, bads) in examples() {
        let whole = forms(&spec);
        for (f, form) in whole.iter().enumerate() {
            let Sexp::List(items) = form else { panic!("{}", flat(form)) };
            // An obligation ends in a clause; fixed code ends in a body.
            let clause = |x: &Sexp| matches!(x, Sexp::List(v) if matches!(v.first(), Some(Sexp::Kw(_))));
            if !items.last().is_some_and(clause) {
                continue;
            }
            let at = items.iter().position(|x| matches!(x, Sexp::List(v) if v.first() == Some(&Sexp::Kw("ensures".into())))).unwrap();
            let Sexp::List(ensures) = &items[at] else { unreachable!() };
            for i in 1..ensures.len() {
                let mut weaker = whole.clone();
                let Sexp::List(items) = &mut weaker[f] else { unreachable!() };
                let Sexp::List(kept) = &mut items[at] else { unreachable!() };
                let gone = flat(&kept.remove(i));
                let weaker = source(&format!("weaker-{}-{}-{}.spec.wrt", name, f, i), &text(&weaker));
                let noticed = bads.iter().any(|bad| reject(&weaker, bad, &[]).code == 1);
                assert_eq!(noticed, !IMPLIED.contains(&(name.as_str(), gone.as_str())), "{} without {}", name, gone);
                dropped += 1;
            }
        }
    }
    assert!(dropped >= 6, "{}", dropped);
}

const SPEC: &str = "(defn small? [x : i64] -> Bool (:effects []) (:requires (> x 0)) (< x 100))
(defn f [x : i64] -> i64 (:effects []) (:requires (> x 0) (< x 50)) (:ensures (> result x) (< result 100)))
(defn main [] -> i64 (:effects []) (:budget (wall-ms 60000)) (f 1))
";

/// Judges `body` as the body of `f`, called as `call`. Each name has its own
/// files, as tests run at the same time.
fn judge(name: &str, body: &str, call: &str) -> Out {
    let bad = format!("(defn f [x : i64] -> i64 (:effects []) {})\n(defn main [] -> i64 {})\n", body, call);
    reject(&source(&format!("{}.spec.wrt", name), SPEC), &source(&format!("{}.wrt", name), &bad), &[])
}

#[test]
fn a_result_the_ensures_forbid_is_rejected_by_the_clause() {
    for (body, clause) in [("x", "(ensures 0)"), ("200", "(ensures 1)")] {
        let o = judge("wrong", body, "(f 1)");
        assert_eq!(o.code, 0, "{}", o.stdout);
        assert!(o.stdout.contains(&format!(":status rejected :fn f :clause {}", clause)), "{}", o.stdout);
    }
}

#[test]
fn a_result_the_ensures_allow_is_admitted() {
    let o = judge("allowed", "(+ x 1)", "(f 1)");
    assert_eq!((o.code, o.stdout.contains(":status admitted")), (1, true), "{}", o.stdout);
    assert!(o.stdout.contains("(result 2)"), "{}", o.stdout);
    // Wrong for 1, but only shown an input it is right for.
    let o = judge("other-input", "(if (= x 1) 1 (+ x 1))", "(f 2)");
    assert_eq!((o.code, o.stdout.contains(":status admitted")), (1, true), "{}", o.stdout);
    // A contract the wrong implementation states for itself decides nothing.
    let o = judge("own-contract", "(:ensures false) (+ x 1)", "(f 1)");
    assert_eq!((o.code, o.stdout.contains(":status admitted")), (1, true), "{}", o.stdout);
}

/// Stopping for another reason says nothing about the `ensures`.
#[test]
fn any_other_failure_is_not_a_rejection() {
    for (name, body, call, want) in [
        ("requires", "x", "(f 60)", "requires failed in f"),
        ("requires-of-fixed-code", "x", "(if (small? 0) (f 1) 0)", "requires failed in small?"),
        ("bounds", "(get [0] x)", "(f 1)", ":kind bounds"),
        ("div-zero", "(/ x 0)", "(f 1)", ":kind div-zero"),
        ("stack", "(+ 1 (f x))", "(f 1)", ":kind stack"),
        ("type", "true", "(f 1)", "(issue :kind type :file impl :at (line 1 "),
        ("type-of-main", "x", "(f true)", "(issue :kind type :file impl :at (line 2 "),
        ("effect", "(do (print x) x)", "(f 1)", "(issue :kind effect :file impl"),
        ("unbound", "(g x)", "(f 1)", "(issue :kind unbound :file impl"),
    ] {
        let o = judge(&format!("unclear-{}", name), body, call);
        assert_eq!((o.code, o.stdout.contains(":status unclear")), (1, true), "{}: {}", name, o.stdout);
        assert!(o.stdout.contains(want), "{}: {}", name, o.stdout);
    }
    let spec = source("small.spec.wrt", SPEC);
    for (name, bad, want) in [
        ("no-main", "(defn f [x : i64] -> i64 (:effects []) x)", "(issue :kind missing :fn main"),
        ("no-obligation", "(defn main [] -> i64 1)", "(issue :kind missing :fn f"),
        ("signature", "(defn f [y : i64] -> i64 (:effects []) y)\n(defn main [] -> i64 (f 1))", "(issue :kind signature :fn f"),
        (
            "fixed-code",
            "(defn f [x : i64] -> i64 (:effects []) x)\n(defn small? [x : i64] -> Bool true)\n(defn main [] -> i64 (f 1))",
            "(issue :kind name :fn small?",
        ),
    ] {
        let o = reject(&spec, &source(&format!("unclear-{}.wrt", name), bad), &[]);
        assert_eq!((o.code, o.stdout.contains(":status unclear")), (1, true), "{}: {}", name, o.stdout);
        assert!(o.stdout.contains(want), "{}: {}", name, o.stdout);
    }
}

#[test]
fn files_that_cannot_be_judged_exit_with_2() {
    let spec = source("files.spec.wrt", SPEC);
    let bad = source("fine.wrt", "(defn f [x : i64] -> i64 (:effects []) x)\n(defn main [] -> i64 (f 1))\n");
    assert_eq!(reject(&spec, &bad, &[]).code, 0);
    assert_eq!(reject(&spec, &bad, &["--threads", "2"]).code, 2);
    assert_eq!(reject(&bad, &bad, &[]).code, 2);
    assert_eq!(reject(&spec, Path::new("no-such-file.wrt"), &[]).code, 2);
    let o = reject(&spec, &source("half.wrt", "(defn f"), &[]);
    assert_eq!((o.code, o.stdout.contains("half.wrt")), (2, true), "{}", o.stdout);
    let no_budget = source("defect.spec.wrt", &SPEC.replace("(:budget (wall-ms 60000)) ", ""));
    let o = reject(&no_budget, &bad, &[]);
    assert_eq!((o.code, o.stdout.contains(":kind spec")), (2, true), "{}", o.stdout);
}
