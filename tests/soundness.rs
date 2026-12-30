//! Differential soundness: when every obligation of a function is proved, no
//! input that meets its `requires` may make it fail at run time with all
//! contracts checked. Programs and inputs come from a fixed-seed generator.

use warrant::ast::lower;
use warrant::contracts::{Checks, Mode};
use warrant::ir::Program;
use warrant::rt::Interp;
use warrant::sexp::parse_all_spanned;
use warrant::solver::Z3;
use warrant::verify::{self, Status};

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    /// Uniform in the open interval (-bound, bound).
    fn int(&mut self, bound: i64) -> i64 {
        self.within((1 - bound, bound - 1))
    }
    /// Uniform in the inclusive range, biased towards both ends.
    fn within(&mut self, (lo, hi): (i64, i64)) -> i64 {
        let span = hi as i128 - lo as i128 + 1;
        let off = match self.below(4) {
            0 => self.below(3) as i128,
            1 => span - 1 - self.below(3) as i128,
            _ => self.next() as i128 % span,
        };
        (lo as i128 + off.clamp(0, span - 1)) as i64
    }
}

const LITS: &[i64] = &[0, 1, -1, 2, -2, 3, 7, -7, 3037000500, i64::MAX, i64::MIN];

/// Mostly small literals: extremes make nearly every program overflow.
fn lit(r: &mut Rng) -> i64 {
    let n = if r.below(8) == 0 { LITS.len() } else { 8 };
    LITS[r.below(n as u64) as usize]
}

fn int_expr(r: &mut Rng, depth: u32) -> String {
    if depth == 0 || r.below(3) == 0 {
        return match r.below(3) {
            0 => "x".into(),
            1 => "y".into(),
            _ => lit(r).to_string(),
        };
    }
    let (a, b) = (int_expr(r, depth - 1), int_expr(r, depth - 1));
    match r.below(7) {
        0 => format!("(+ {} {})", a, b),
        1 => format!("(- {} {})", a, b),
        2 => format!("(* {} {})", a, b),
        3 => format!("(/ {} {})", a, b),
        4 => format!("(mod {} {})", a, b),
        5 => format!("(- {})", a),
        _ => format!("(if (< {} {}) {} {})", a, b, int_expr(r, depth - 1), int_expr(r, depth - 1)),
    }
}

fn ensures(r: &mut Rng) -> String {
    let rhs = if r.below(2) == 0 { (r.int(6)).to_string() } else { int_expr(r, 1) };
    let op = ["<", "<=", "=", ">=", ">"][r.below(5) as usize];
    format!("({} result {})", op, rhs)
}

/// Inclusive ranges the inputs are drawn from: signs, sizes and the i64 edges.
const RANGES: &[(i64, i64)] = &[(-3, 3), (-10, -1), (1, 10), (-100, 100), (0, 1000), (-3037000499, 3037000499), (i64::MIN, i64::MAX)];

struct Case {
    src: String,
    x: (i64, i64),
    y: (i64, i64),
}

fn case(r: &mut Rng) -> Case {
    let x = RANGES[r.below(RANGES.len() as u64) as usize];
    let y = RANGES[r.below(RANGES.len() as u64) as usize];
    let (requires, mut ens, mut body) =
        (format!("(<= {} x) (<= x {}) (<= {} y) (<= y {})", x.0, x.1, y.0, y.1), ensures(r), int_expr(r, 2));
    // Now and then through a record and back, which changes nothing.
    let mut decl = "";
    if r.below(4) == 0 {
        decl = "(record P [a : i64 b : i64])\n";
        ens = format!("(let [p (P.with (P :a y :b x) :a x :b y) x (P.a p) y (P.b p)] {})", ens);
        body = format!("(let [p (P :a x :b y) x (P.a p) y (P.b (P.with p :a 0))] (P.b (P :a x :b {})))", body);
    } else if r.below(3) == 0 {
        // Or through an enum and a match, which takes the arm of the value
        // it was made with.
        decl = "(enum E (L [a : i64 b : i64]) (M [b : i64]) (N []))\n";
        let ctor = ["(E.L :a x :b y)", "(E.M :b y)", "(E.N)"][r.below(3) as usize];
        ens = format!("(match {} (E.L [:a x :b y] {e}) (E.M [:b y] {e}) (E.N [] {e}))", ctor, e = ens);
        body = format!("(match (E.L :a x :b y) (E.L [:a x :b y] {}) (E.M [] 0) (E.N [] 0))", body);
    }
    let src = format!("{}(defn f [x : i64 y : i64] -> i64\n  (:requires {})\n  (:ensures {})\n  {})\n", decl, requires, ens, body);
    Case { src, x, y }
}

/// Runs `(f x y)` with every contract checked; `Err` is the error kind.
fn run(src: &str, x: i64, y: i64) -> Result<(), String> {
    let full = format!("{}(defn main [] -> i64 (f {} {}))\n", src, x, y);
    let (forms, spans) = parse_all_spanned(&full).unwrap();
    let m = lower(&forms, &spans).unwrap();
    let prog = Program::new(&m, &Checks::new(&m, Mode::Runtime, None));
    Interp::new(&prog, false).call_main().map(|_| ()).map_err(|e| e.kind.to_string())
}

#[test]
fn proved_functions_never_fail_at_run_time() {
    let Some(z3) = Z3::find_for_test(2000) else { return };
    let mut r = Rng(0x005e_ed0f_5afe_c0de);
    let jobs = std::thread::available_parallelism().map_or(1, |n| n.get());
    let (mut proved, mut refuted) = (0, 0);
    for _ in 0..1500 {
        let c = case(&mut r);
        let (forms, spans) = parse_all_spanned(&c.src).unwrap();
        let m = lower(&forms, &spans).unwrap();
        let Ok(ty) = warrant::types::check(&m) else { panic!("generated an ill-typed program:\n{}", c.src) };
        let results = verify::discharge(warrant::vc::generate(&m, &ty), &z3, None, jobs);
        let all_proved = results.iter().all(|v| v.status == Status::Proved);
        if !all_proved {
            if results.iter().any(|v| matches!(v.status, Status::Failed { .. })) {
                refuted += 1;
            }
            continue;
        }
        proved += 1;
        let mut inputs: Vec<(i64, i64)> = [c.x.0, c.x.1].iter().flat_map(|&x| [(x, c.y.0), (x, c.y.1)]).collect();
        inputs.extend((0..40).map(|_| (r.within(c.x), r.within(c.y))));
        for (x, y) in inputs {
            if let Err(kind) = run(&c.src, x, y) {
                panic!("proved, yet (f {} {}) failed with {}:\n{}", x, y, kind, c.src);
            }
        }
    }
    eprintln!("proved {} refuted {}", proved, refuted);
    // The generator must exercise both sides, or the test proves nothing.
    assert!(proved >= 100 && refuted >= 100, "proved {} refuted {}", proved, refuted);
}

/// A vector expression over `xs` and `ys`.
enum VecExpr {
    Var(&'static str),
    Lit(Vec<i64>),
    Concat(Box<VecExpr>, Box<VecExpr>),
    Cons(i64, Box<VecExpr>),
    Rest(Box<VecExpr>),
    FrontHalf(Box<VecExpr>),
    BackHalf(Box<VecExpr>),
    Shorter(Box<VecExpr>, Box<VecExpr>),
}

fn vec_expr(r: &mut Rng, depth: u32) -> VecExpr {
    use VecExpr::*;
    if depth == 0 || r.below(4) == 0 {
        return match r.below(5) {
            0 => Lit((0..r.below(3)).map(|_| r.int(4)).collect()),
            1 | 2 => Var("xs"),
            _ => Var("ys"),
        };
    }
    let sub = |r: &mut Rng| Box::new(vec_expr(r, depth - 1));
    match r.below(7) {
        0 | 1 => Concat(sub(r), sub(r)),
        2 => Cons(r.int(4), sub(r)),
        3 => Rest(sub(r)),
        4 => FrontHalf(sub(r)),
        5 => BackHalf(sub(r)),
        _ => Shorter(sub(r), sub(r)),
    }
}

/// The element type of a `perm?` case (M4-4), with the declarations it needs.
#[derive(Clone, Copy)]
enum Elem {
    Int,
    Bool,
    Str,
    /// A record whose key takes fewer values than the whole, so that equal
    /// keys with other fields come up.
    Rec,
    Enum,
}

const ELEM_DECLS: &str = "(record O [k : i64 q : i64])\n(enum E (A [o : O]) (B [s : Str]) (C []))\n";

impl Elem {
    const ALL: [Elem; 5] = [Elem::Int, Elem::Bool, Elem::Str, Elem::Rec, Elem::Enum];

    fn ty(self) -> &'static str {
        match self {
            Elem::Int => "i64",
            Elem::Bool => "Bool",
            Elem::Str => "Str",
            Elem::Rec => "O",
            Elem::Enum => "E",
        }
    }

    /// The value standing for `n`, which is in -3..=3. Distinct `n` give
    /// distinct values, except for Bool.
    fn lit(self, n: i64) -> String {
        match self {
            Elem::Int => n.to_string(),
            Elem::Bool => (n > 0).to_string(),
            Elem::Str => format!("\"s{}\"", n + 3),
            Elem::Rec => format!("(O :k {} :q {})", n.rem_euclid(2), n),
            Elem::Enum if n < -1 => "(E.C)".into(),
            Elem::Enum if n < 1 => format!("(E.B :s \"{}\")", n),
            Elem::Enum => format!("(E.A :o (O :k {} :q {}))", n % 2, n),
        }
    }
}

impl VecExpr {
    fn src(&self, e: Elem) -> String {
        use VecExpr::*;
        match self {
            Var(v) => v.to_string(),
            Lit(xs) => format!("[{}]", xs.iter().map(|x| e.lit(*x)).collect::<Vec<_>>().join(" ")),
            Concat(a, b) => format!("(concat {} {})", a.src(e), b.src(e)),
            Cons(x, a) => format!("(cons {} {})", e.lit(*x), a.src(e)),
            Rest(a) => format!("(let [v {}] (if (empty? v) v (rest v)))", a.src(e)),
            FrontHalf(a) => format!("(let [v {}] (slice v 0 (/ (len v) 2)))", a.src(e)),
            BackHalf(a) => format!("(let [v {}] (slice v (/ (len v) 2) (len v)))", a.src(e)),
            Shorter(a, b) => format!("(let [v {} w {}] (if (< (len v) (len w)) v w))", a.src(e), b.src(e)),
        }
    }

    /// The same multiset written differently: concatenations swapped, conses
    /// moved to the end, halves reassembled the other way round.
    fn shuffled(&self, e: Elem) -> String {
        use VecExpr::*;
        match self {
            Concat(a, b) => format!("(concat {} {})", b.shuffled(e), a.shuffled(e)),
            Cons(x, a) => format!("(concat {} [{}])", a.shuffled(e), e.lit(*x)),
            _ => self.src(e),
        }
    }

    /// Nearly the same multiset: the outermost `rest` or half dropped. Proving
    /// this one usually means the encoding lost an element.
    fn unwrapped(&self, e: Elem) -> String {
        use VecExpr::*;
        match self {
            Rest(a) | FrontHalf(a) | BackHalf(a) => a.shuffled(e),
            Concat(a, b) => format!("(concat {} {})", a.unwrapped(e), b.shuffled(e)),
            Cons(x, a) => format!("(cons {} {})", e.lit(*x), a.unwrapped(e)),
            Shorter(a, b) => format!("(let [v {} w {}] (if (< (len v) (len w)) v w))", a.unwrapped(e), b.unwrapped(e)),
            _ => self.shuffled(e),
        }
    }
}

fn vec_lit(r: &mut Rng, e: Elem) -> String {
    let xs: Vec<String> = (0..r.below(6)).map(|_| e.lit(r.int(4))).collect();
    format!("[{}]", xs.join(" "))
}

#[test]
fn proved_permutations_hold_at_run_time() {
    let Some(z3) = Z3::find_for_test(500) else { return };
    let mut r = Rng(0x0bad_5eed_0f9e_4321);
    let jobs = std::thread::available_parallelism().map_or(1, |n| n.get());
    let (mut proved, mut unproved) = (0, 0);
    let mut proved_of = [0; Elem::ALL.len()];
    for case in 0..300 {
        // Every element type `perm?` counts, i64 most often (M4-4).
        let e = if case % 2 == 0 { Elem::Int } else { Elem::ALL[case / 2 % Elem::ALL.len()] };
        let body = vec_expr(&mut r, 3);
        let other = match r.below(3) {
            0 => body.shuffled(e),
            1 => body.unwrapped(e),
            _ => vec_expr(&mut r, 3).src(e),
        };
        let src = format!(
            "{d}(defn f [xs : (Vec {t}) ys : (Vec {t})] -> (Vec {t})\n  (:ensures (perm? result {}))\n  {})\n",
            other,
            body.src(e),
            d = ELEM_DECLS,
            t = e.ty()
        );
        let (forms, spans) = parse_all_spanned(&src).unwrap();
        let m = lower(&forms, &spans).unwrap();
        let Ok(ty) = warrant::types::check(&m) else { panic!("generated an ill-typed program:\n{}", src) };
        let results = verify::discharge(warrant::vc::generate(&m, &ty), &z3, None, jobs);
        if !results.iter().all(|v| v.status == Status::Proved) {
            // Most wrong permutations come back unknown, not failed.
            unproved += 1;
            continue;
        }
        proved += 1;
        proved_of[e as usize] += 1;
        for _ in 0..30 {
            let full = format!("{}(defn main [] -> (Vec {}) (f {} {}))\n", src, e.ty(), vec_lit(&mut r, e), vec_lit(&mut r, e));
            let (forms, spans) = parse_all_spanned(&full).unwrap();
            let m = lower(&forms, &spans).unwrap();
            let prog = Program::new(&m, &Checks::new(&m, Mode::Runtime, None));
            if let Err(e) = Interp::new(&prog, false).call_main() {
                panic!("proved, yet failed with {}:\n{}", e.kind, full);
            }
        }
    }
    eprintln!("proved {} unproved {}, proved by element type {:?}", proved, unproved, proved_of);
    assert!(proved >= 50 && unproved >= 50, "proved {} unproved {}", proved, unproved);
    assert!(proved_of.iter().all(|n| *n >= 5), "proved by element type {:?}", proved_of);
}
