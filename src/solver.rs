//! SMT solvers behind one trait (D14). Scripts are plain SMT-LIB2 text, so a
//! different solver only needs another `Solver` implementation.

use crate::sexp::quote_str;
use crate::types::Ty;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

#[derive(Clone, Debug, PartialEq)]
pub enum Outcome {
    Proved,
    /// The negated goal is satisfiable: `model` holds the offending inputs,
    /// already rendered as Warrant values.
    Failed {
        model: Vec<(String, String)>,
    },
    Unknown {
        reason: String,
    },
}

/// Solvers are shared across worker threads, one query per call.
pub trait Solver: Sync {
    /// Part of every cache key: the solver and every setting that can change
    /// its answer, such as the timeout.
    fn fingerprint(&self) -> String;
    /// `script` asserts the negated goal and ends without `(check-sat)`.
    /// `inputs` are the SMT constants to read back as a counterexample.
    /// `Err` means the solver could not be run at all.
    fn check(&self, script: &str, inputs: &[(String, Ty)]) -> std::io::Result<Outcome>;
}

/// Elements of a vector shown in a counterexample.
const MAX_SHOWN: i64 = 8;

pub struct Z3 {
    version: String,
    timeout_ms: u64,
}

impl Z3 {
    /// `None` when no `z3` binary is on the PATH.
    pub fn find(timeout_ms: u64) -> Option<Z3> {
        #[expect(clippy::disallowed_methods, reason = "solver::Z3 is the one place that starts processes")]
        let out = Command::new("z3").arg("--version").output().ok()?;
        let version = String::from_utf8_lossy(&out.stdout).trim().to_string();
        out.status.success().then_some(Z3 { version, timeout_ms })
    }

    /// For tests that need z3: `None` means skip. With `WARRANT_REQUIRE_Z3=1`
    /// (set by `scripts/verify` and CI) a missing z3 fails the test instead,
    /// so "all tests passed" cannot hide a skipped proof.
    #[expect(clippy::disallowed_methods, reason = "a switch for tests, not configuration of warrant")]
    pub fn find_for_test(timeout_ms: u64) -> Option<Z3> {
        skip_or_fail(Z3::find(timeout_ms), std::env::var_os(REQUIRE_Z3).is_some_and(|v| v == "1"))
    }
}

const REQUIRE_Z3: &str = "WARRANT_REQUIRE_Z3";

fn skip_or_fail(found: Option<Z3>, required: bool) -> Option<Z3> {
    if found.is_none() {
        assert!(
            !required,
            "z3 5.1.0 not found on PATH but {}=1: run inside `nix develop`, install it (.github/install-z3.sh), or unset {}",
            REQUIRE_Z3, REQUIRE_Z3
        );
        #[expect(clippy::print_stderr, reason = "tells the test log why a test returned early")]
        {
            eprintln!("z3 not found; skipping");
        }
    }
    found
}

struct Session {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl Session {
    fn send(&mut self, cmd: &str) -> std::io::Result<()> {
        self.stdin.write_all(cmd.as_bytes())?;
        self.stdin.write_all(b"\n")?;
        self.stdin.flush()
    }

    /// One response: a bare word (`sat`) or a balanced S-expression. A
    /// parenthesis in a string or a quoted symbol does not count.
    fn read(&mut self) -> std::io::Result<String> {
        let mut out = String::new();
        let mut depth = 0i32;
        let mut quote = None;
        loop {
            let mut line = String::new();
            if self.stdout.read_line(&mut line)? == 0 {
                return Ok(out);
            }
            for c in line.chars() {
                match (quote, c) {
                    (Some(q), c) if q == c => quote = None,
                    (Some(_), _) => {}
                    (None, '"' | '|') => quote = Some(c),
                    (None, '(') => depth += 1,
                    (None, ')') => depth -= 1,
                    (None, _) => {}
                }
            }
            out += &line;
            if depth <= 0 && quote.is_none() && !out.trim().is_empty() {
                return Ok(out.trim().to_string());
            }
        }
    }

    fn value(&mut self, term: &str) -> std::io::Result<String> {
        self.send(&format!("(get-value ({}))", term))?;
        let r = self.read()?;
        // ((term value))
        let inner = r.trim().strip_prefix("((").and_then(|s| s.strip_suffix("))")).unwrap_or(&r);
        Ok(inner.strip_prefix(term).unwrap_or(inner).trim().to_string())
    }
}

impl Drop for Session {
    fn drop(&mut self) {
        let _ = self.send("(exit)");
        let _ = self.child.wait();
    }
}

/// Renders an SMT value (`4`, `(- 4)`, `true`, `"s"`) as Warrant syntax.
fn atom_value(v: &str) -> String {
    let v = v.trim();
    if let Some(s) = crate::smt::str_value(v) {
        return quote_str(&s);
    }
    match v.strip_prefix("(- ").and_then(|s| s.strip_suffix(')')) {
        Some(n) => format!("-{}", n.trim()),
        None => v.to_string(),
    }
}

impl Z3 {
    fn run(&self, script: &str, inputs: &[(String, Ty)]) -> std::io::Result<Outcome> {
        #[expect(clippy::disallowed_methods, reason = "solver::Z3 is the one place that starts processes")]
        let mut child = Command::new("z3")
            .args(["-in", &format!("-t:{}", self.timeout_ms)])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()?;
        let stdin = child.stdin.take().expect("piped");
        let stdout = BufReader::new(child.stdout.take().expect("piped"));
        let mut s = Session { child, stdin, stdout };
        s.send(script)?;
        s.send("(check-sat)")?;
        let mut errors = Vec::new();
        let answer = loop {
            let r = s.read()?;
            if r.starts_with("(error") {
                errors.push(r);
                continue;
            }
            break r;
        };
        if !errors.is_empty() {
            return Ok(Outcome::Unknown { reason: format!("solver rejected the script: {}", errors.join(" ")) });
        }
        match answer.as_str() {
            "unsat" => Ok(Outcome::Proved),
            "sat" => {
                let mut model = Vec::new();
                for (name, ty) in inputs {
                    model.push((name.trim_matches('|').to_string(), self.render(&mut s, name, ty)?));
                }
                Ok(Outcome::Failed { model })
            }
            "unknown" => {
                s.send("(get-info :reason-unknown)")?;
                let r = s.read()?;
                let reason = r.split('"').nth(1).unwrap_or("unknown").to_string();
                Ok(Outcome::Unknown { reason })
            }
            other => Ok(Outcome::Unknown { reason: format!("unexpected solver output: {}", other) }),
        }
    }

    fn render(&self, s: &mut Session, term: &str, ty: &Ty) -> std::io::Result<String> {
        if let Ty::Data(r) = ty {
            // Asks for the constructor first, then reads only its fields.
            let mut c = r.ctors.len() - 1;
            for k in 0..c {
                if atom_value(&s.value(&crate::smt::is_ctor(r, k, term))?) == "true" {
                    c = k;
                    break;
                }
            }
            let mut out = format!("({}", r.ctor_name(c));
            for (i, (name, t)) in r.ctors[c].fields.iter().enumerate() {
                let field = format!("({} {})", crate::smt::field_sel(r, c, i), term);
                out += &format!(" :{} {}", name, self.render(s, &field, &Ty::from_type(t))?);
            }
            return Ok(out + ")");
        }
        let Ty::Vec(elem) = ty else { return Ok(atom_value(&s.value(term)?)) };
        let suffix = crate::smt::vec_sort(elem).expect("only representable inputs are read back");
        let len: i64 = atom_value(&s.value(&format!("(len-{} {})", suffix, term))?).parse().unwrap_or(0);
        let mut items = Vec::new();
        for i in 0..len.clamp(0, MAX_SHOWN) {
            items.push(self.render(s, &format!("(select (arr-{} {}) {})", suffix, term, i), elem)?);
        }
        if len > MAX_SHOWN {
            items.push(format!("... :len {}", len));
        }
        Ok(format!("[{}]", items.join(" ")))
    }
}

impl Solver for Z3 {
    fn fingerprint(&self) -> String {
        // `model:2` sets apart cached counterexamples whose strings are in
        // Warrant's syntax from older ones, which are not.
        format!("{} -t:{} model:2", self.version, self.timeout_ms)
    }

    fn check(&self, script: &str, inputs: &[(String, Ty)]) -> std::io::Result<Outcome> {
        self.run(script, inputs)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn z3() -> Option<Z3> {
        Z3::find_for_test(2000)
    }

    #[test]
    #[should_panic(expected = "WARRANT_REQUIRE_Z3=1")]
    fn a_missing_z3_fails_the_test_when_it_is_required() {
        skip_or_fail(None, true);
    }

    #[test]
    fn a_missing_z3_skips_the_test_otherwise() {
        assert!(skip_or_fail(None, false).is_none());
    }

    #[test]
    fn proves_valid_goals_and_returns_counterexamples() {
        let Some(z) = z3() else { return };
        assert_eq!(z.check("(declare-const x Int)\n(assert (not (= (+ x 0) x)))", &[]).unwrap(), Outcome::Proved);
        let got = z.check("(declare-const |x| Int)\n(assert (not (> |x| -3)))\n(assert (= |x| -5))", &[("|x|".into(), Ty::I64)]).unwrap();
        assert_eq!(got, Outcome::Failed { model: vec![("x".into(), "-5".into())] });
    }

    /// `run` reads z3's answer without a clock of its own and relies on
    /// `-t:` to stop z3. The smallest solution of x^3 + y^3 + z^3 = 33 has
    /// 16-digit numbers, far beyond what z3 finds in 200 ms.
    #[test]
    fn z3_gives_up_at_the_timeout_on_a_problem_it_cannot_solve() {
        let Some(z) = Z3::find_for_test(200) else { return };
        let script =
            "(declare-const x Int)\n(declare-const y Int)\n(declare-const z Int)\n(assert (= (+ (* x x x) (* y y y) (* z z z)) 33))";
        assert_eq!(z.check(script, &[]).unwrap(), Outcome::Unknown { reason: "timeout".into() });
    }

    #[test]
    fn script_errors_are_unknown_not_proved() {
        let Some(z) = z3() else { return };
        assert!(matches!(z.check("(assert (not undefined-thing))", &[]).unwrap(), Outcome::Unknown { .. }));
    }
}
