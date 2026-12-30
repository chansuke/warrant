//! Differential tests of the SMT encoding of strings, vectors, closures and
//! quantifiers, next to `soundness.rs`, which covers integers and `perm?`.
//!
//! A random claim about vectors is almost never proved, so waiting for a
//! wrong one to be proved finds little. Here a program is run first, and the
//! solver is then asked to prove that its result is something else.

use std::sync::Mutex;
use warrant::ast::lower;
use warrant::contracts::{Checks, Mode};
use warrant::ir::Program;
use warrant::rt::Interp;
use warrant::sexp::{flat, parse_all_spanned, quote_str, Sexp};
use warrant::solver::Z3;
use warrant::verify::{self, Status};

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
    fn one_in(&mut self, n: usize) -> bool {
        self.below(n) == 0
    }
    fn pick<'a, T: ?Sized>(&mut self, xs: &[&'a T]) -> &'a T {
        xs[self.below(xs.len())]
    }
    fn ty(&mut self, of: &[T]) -> T {
        of[self.below(of.len())]
    }
    /// Uniform in `-bound..=bound`.
    fn int(&mut self, bound: i64) -> i64 {
        self.below(2 * bound as usize + 1) as i64 - bound
    }
}

/// The types that have an SMT encoding.
#[derive(Clone, Copy, Debug, PartialEq)]
enum T {
    Int,
    Bool,
    Str,
    Ints,
    Bools,
    Strs,
    Rows,
    /// The record `P` of `HELPERS`.
    Rec,
    Recs,
    /// The enum `K` of `HELPERS`.
    Enum,
}

impl T {
    const ELEMS: [T; 5] = [T::Int, T::Bool, T::Str, T::Ints, T::Rec];
    const ALL: [T; 10] = [T::Int, T::Bool, T::Str, T::Ints, T::Bools, T::Strs, T::Rows, T::Rec, T::Recs, T::Enum];

    fn src(self) -> &'static str {
        match self {
            T::Int => "i64",
            T::Bool => "Bool",
            T::Str => "Str",
            T::Ints => "(Vec i64)",
            T::Bools => "(Vec Bool)",
            T::Strs => "(Vec Str)",
            T::Rows => "(Vec (Vec i64))",
            T::Rec => "P",
            T::Recs => "(Vec P)",
            T::Enum => "K",
        }
    }
    /// The type of a vector of these, for an element type in `ELEMS`.
    fn vec(self) -> T {
        match self {
            T::Int => T::Ints,
            T::Bool => T::Bools,
            T::Str => T::Strs,
            T::Ints => T::Rows,
            T::Rec => T::Recs,
            T::Bools | T::Strs | T::Rows | T::Recs | T::Enum => panic!("no vector of {:?} here", self),
        }
    }
    /// The element type of a vector.
    fn elem(self) -> Option<T> {
        T::ELEMS.into_iter().find(|t| t.vec() == self)
    }
    /// A literal whose type can be inferred from itself.
    fn sample(self) -> &'static str {
        match self {
            T::Int => "0",
            T::Bool => "true",
            T::Str => "\"\"",
            T::Ints => "[0]",
            T::Bools => "[true]",
            T::Strs => "[\"\"]",
            T::Rows => "[[0]]",
            T::Rec => "(P :n 0 :m 0 :v [] :s \"\" :q (Q :b true :v []))",
            T::Recs => "[(P :n 0 :m 0 :v [] :s \"\" :q (Q :b true :v []))]",
            T::Enum => "(K.Nil)",
        }
    }
}

/// Strings an encoding could confuse: a character and the text of its escape,
/// quotes, backslashes, and characters on both sides of what Z3 can hold.
const STRS: &[&str] = &["", "a", "b", "\\u{61}", "\"", "\"\"", "\\", "\n", "é", "\u{2ffff}", "\\u{2ffff}", "\u{30000}", "\\u{30000}"];

/// Few names, so that bindings shadow one another and the parameters.
const NAMES: &[&str] = &["x", "y", "v", "xs", "n"];

/// Their contracts give facts about fresh constants, as any call does.
/// `P` and `K.Num` have two fields of one type, so that a wrong selector has
/// a type too. `K` has three constructors, so that a wrong one has a
/// neighbor on both sides.
const HELPERS: &str = "(record P [n : i64 m : i64 v : (Vec i64) s : Str q : Q])
(record Q [b : Bool v : (Vec i64)])
(enum K (Num [n : i64 m : i64]) (Txt [s : Str v : (Vec i64)]) (Nil []))
(defn same-recs [v : (Vec P)] -> (Vec P) (:ensures (= result v)) v)
(defn same [v : (Vec i64)] -> (Vec i64) (:ensures (= result v)) v)
(defn size [v : (Vec i64)] -> i64 (:ensures (= result (len v))) (len v))
(defn pos [a : i64] -> i64 (:requires (> a 0)) (:ensures (= result a)) a)
(defn same-rows [v : (Vec (Vec i64))] -> (Vec (Vec i64)) (:ensures (= result v)) v)
";

struct Gen {
    r: Rng,
    scope: Vec<(&'static str, T)>,
}

impl Gen {
    fn lit(&mut self, t: T) -> String {
        match t {
            T::Int => self.r.int(4).to_string(),
            T::Bool => self.r.one_in(2).to_string(),
            T::Str => quote_str(self.r.pick(STRS)),
            T::Rec => self.rec(|g, t| g.lit(t)),
            T::Enum => self.enum_value(|g, t| g.lit(t)),
            _ => {
                let elem = t.elem().expect("only vectors are left");
                let items: Vec<String> = (0..self.r.below(4)).map(|_| self.lit(elem)).collect();
                format!("[{}]", items.join(" "))
            }
        }
    }

    /// A `P` with fields from `of`.
    fn rec(&mut self, mut of: impl FnMut(&mut Self, T) -> String) -> String {
        let (n, m, v, s) = (of(self, T::Int), of(self, T::Int), of(self, T::Ints), of(self, T::Str));
        format!("(P :n {} :m {} :v {} :s {} :q (Q :b {} :v {}))", n, m, v, s, of(self, T::Bool), of(self, T::Ints))
    }

    /// A `K` with fields from `of`.
    fn enum_value(&mut self, mut of: impl FnMut(&mut Self, T) -> String) -> String {
        match self.r.below(3) {
            0 => format!("(K.Num :n {} :m {})", of(self, T::Int), of(self, T::Int)),
            1 => format!("(K.Txt :s {} :v {})", of(self, T::Str), of(self, T::Ints)),
            _ => "(K.Nil)".into(),
        }
    }

    /// `(match E ARM ...)` of type `t`, on a `K` or a `P`.
    fn match_on(&mut self, t: T, d: u32) -> String {
        if self.r.one_in(4) {
            let of = self.expr(T::Rec, d);
            let arm = self.arm("P", &[("n", T::Int), ("m", T::Int), ("v", T::Ints), ("s", T::Str)], t, d);
            return format!("(match {} {})", of, arm);
        }
        let of = self.expr(T::Enum, d);
        let arms = [
            self.arm("K.Num", &[("n", T::Int), ("m", T::Int)], t, d),
            self.arm("K.Txt", &[("s", T::Str), ("v", T::Ints)], t, d),
            self.arm("K.Nil", &[], t, d),
        ];
        format!("(match {} {})", of, arms.join(" "))
    }

    /// An arm that names some of `fields`, each with a name of its own.
    fn arm(&mut self, ctor: &str, fields: &[(&str, T)], t: T, d: u32) -> String {
        let mut binds: Vec<(&str, &'static str, T)> = Vec::new();
        for &(field, ty) in fields {
            let name = self.r.pick(NAMES);
            if self.r.one_in(2) && binds.iter().all(|(_, n, _)| *n != name) {
                binds.push((field, name, ty));
            }
        }
        let depth = self.scope.len();
        self.scope.extend(binds.iter().map(|(_, n, ty)| (*n, *ty)));
        let body = self.expr(t, d);
        self.scope.truncate(depth);
        let pattern: Vec<String> = binds.iter().map(|(f, n, _)| format!(":{} {}", f, n)).collect();
        format!("({} [{}] {})", ctor, pattern.join(" "), body)
    }

    /// `(P.with P FIELD VALUE ...)`
    fn with_fields(&mut self, d: u32) -> String {
        let mut out = format!("(P.with {}", self.expr(T::Rec, d));
        let first = self.r.below(5);
        for (i, (field, t)) in [("n", T::Int), ("m", T::Int), ("v", T::Ints), ("s", T::Str)].into_iter().enumerate() {
            if i == first || self.r.one_in(4) {
                out += &format!(" :{} {}", field, self.expr(t, d));
            }
        }
        if first == 4 {
            out += &format!(" :q (Q.with (P.q {}) :v {})", self.expr(T::Rec, d), self.expr(T::Ints, d));
        }
        out + ")"
    }

    /// Reads a field of type `t`, if `P` has one.
    fn field(&mut self, t: T, d: u32) -> Option<String> {
        let getter = match t {
            T::Int => self.r.pick(&["(P.n ", "(P.m "]),
            T::Bool => "(Q.b (P.q ",
            T::Str => "(P.s ",
            T::Ints => self.r.pick(&["(P.v ", "(Q.v (P.q "]),
            _ => return None,
        };
        let close = &"))"[..getter.matches('(').count()];
        Some(format!("{}{}{}", getter, self.expr(T::Rec, d), close))
    }

    fn leaf(&mut self, t: T) -> String {
        let innermost = |i: usize| !self.scope[i + 1..].iter().any(|(n, _)| *n == self.scope[i].0);
        let vars: Vec<&str> = (0..self.scope.len()).filter(|&i| self.scope[i].1 == t && innermost(i)).map(|i| self.scope[i].0).collect();
        if vars.is_empty() || self.r.one_in(4) {
            let lit = self.lit(t);
            return match t.elem() {
                // The type of `[]` or `[[] []]` cannot be inferred everywhere.
                Some(elem) if lit.chars().all(|c| "[] ".contains(c)) => format!("(concat {} (slice [{}] 0 0))", lit, elem.sample()),
                _ => lit,
            };
        }
        self.r.pick(&vars).to_string()
    }

    /// What `body` writes with a name of type `t` in scope, and the name.
    fn with(&mut self, t: T, body: impl FnOnce(&mut Self, &str) -> String) -> (&'static str, String) {
        let name = self.r.pick(NAMES);
        self.scope.push((name, t));
        let b = body(self, name);
        self.scope.pop();
        (name, b)
    }

    /// `(let [v VECTOR] (if GUARD OP ELSE))`, or now and then `OP` with no
    /// guard, which may fail: then some VC must not be proved.
    fn guarded(&mut self, vec: T, depth: u32, op: impl FnOnce(&mut Self, &str) -> (String, String, String)) -> String {
        let v = self.expr(vec, depth);
        let bare = self.r.one_in(12);
        let (name, body) = self.with(vec, |g, name| {
            let (guard, op, other) = op(g, name);
            if bare {
                op
            } else {
                format!("(if {} {} {})", guard, op, other)
            }
        });
        format!("(let [{} {}] {})", name, v, body)
    }

    fn lambda(&mut self, from: T, to: T, depth: u32) -> String {
        let (name, body) = self.with(from, |g, _| g.expr(to, depth));
        format!("(fn [{} : {}] {})", name, from.src(), body)
    }

    fn expr(&mut self, t: T, depth: u32) -> String {
        if depth == 0 || self.r.one_in(6) {
            return self.leaf(t);
        }
        let d = depth - 1;
        match self.r.below(8) {
            0 => format!("(if {} {} {})", self.expr(T::Bool, d), self.expr(t, d), self.expr(t, d)),
            1 => {
                let of = self.r.ty(&T::ALL);
                let v = self.expr(of, d);
                let (name, body) = self.with(of, |g, _| g.expr(t, d));
                format!("(let [{} {}] {})", name, v, body)
            }
            2 if self.r.one_in(2) && t.elem() != Some(T::Rec) => self.field(t, d).unwrap_or_else(|| self.leaf(t)),
            3 if self.r.one_in(2) => self.match_on(t, d),
            _ => match t {
                T::Enum if self.r.one_in(4) => self.leaf(t),
                T::Enum => self.enum_value(|g, t| g.expr(t, d.min(1))),
                T::Ints if self.r.one_in(5) => self.get(t, d),
                T::Rec if self.r.one_in(4) => self.get(t, d),
                T::Rec if self.r.one_in(2) => self.with_fields(d),
                T::Rec => self.rec(|g, t| g.expr(t, d.min(1))),
                T::Ints | T::Bools | T::Strs | T::Rows | T::Recs => self.vector(t, d),
                _ if self.r.one_in(3) => self.get(t, d),
                T::Int => self.int(d),
                T::Bool => self.bool(d),
                T::Str => self.leaf(t),
            },
        }
    }

    fn get(&mut self, t: T, d: u32) -> String {
        self.guarded(t.vec(), d, |g, v| {
            let (i, other) = (g.expr(T::Int, d.min(1)), g.leaf(t));
            (format!("(and (<= 0 {i}) (< {i} (len {v})))", i = i, v = v), format!("(get {} {})", v, i), other)
        })
    }

    fn int(&mut self, d: u32) -> String {
        match self.r.below(8) {
            // What `pos` requires is known only where it is called.
            7 => self.guarded(T::Int, d, |g, v| (format!("(> {} 0)", v), format!("(pos {})", v), g.leaf(T::Int))),
            0 | 1 => {
                let op = self.r.pick(&["+", "-", "*"]);
                format!("({} {} {})", op, self.expr(T::Int, d), self.expr(T::Int, d))
            }
            2 => {
                let (op, by) = (self.r.pick(&["/", "mod"]), self.r.pick(&["2", "-2", "3"]));
                format!("({} {} {})", op, self.expr(T::Int, d), by)
            }
            3 => format!("(size {})", self.expr(T::Ints, d)),
            4 => format!("(fold (fn [a : i64 b : i64] (+ a b)) 0 {})", self.expr(T::Ints, d)),
            _ => {
                let of = self.r.ty(&T::ELEMS).vec();
                format!("(len {})", self.expr(of, d))
            }
        }
    }

    fn bool(&mut self, d: u32) -> String {
        match self.r.below(9) {
            0 => {
                let op = self.r.pick(&["<", "<=", ">", ">="]);
                format!("({} {} {})", op, self.expr(T::Int, d), self.expr(T::Int, d))
            }
            1 | 2 => {
                let of = self.r.ty(&T::ALL);
                format!("(= {} {})", self.expr(of, d), self.expr(of, d))
            }
            3 => format!("(not {})", self.expr(T::Bool, d)),
            4 => {
                let op = self.r.pick(&["and", "or"]);
                format!("({} {} {})", op, self.expr(T::Bool, d), self.expr(T::Bool, d))
            }
            5 => format!("(sorted? {})", self.expr(T::Ints, d)),
            6 => {
                // Every vector here of elements without vectors (M4-4).
                let of = self.r.ty(&[T::Ints, T::Ints, T::Bools, T::Strs]);
                format!("(perm? {} {})", self.expr(of, d), self.expr(of, d))
            }
            _ => {
                let of = self.r.ty(&T::ELEMS);
                format!("(all? {} {})", self.lambda(of, T::Bool, d), self.expr(of.vec(), d))
            }
        }
    }

    fn vector(&mut self, t: T, d: u32) -> String {
        let elem = t.elem().expect("a vector type");
        match self.r.below(9) {
            0 => format!("[{} {}]", self.expr(elem, d), self.expr(elem, d)),
            1 => format!("(concat {} {})", self.expr(t, d), self.expr(t, d)),
            2 => format!("(cons {} {})", self.expr(elem, d), self.expr(t, d)),
            3 => self.guarded(t, d, |_, v| (format!("(not (empty? {}))", v), format!("(rest {})", v), v.to_string())),
            4 | 5 => self.guarded(t, d, |g, v| {
                let lo = g.expr(T::Int, d.min(1));
                let hi = if g.r.one_in(2) { format!("(len {})", v) } else { g.expr(T::Int, d.min(1)) };
                let guard = format!("(and (<= 0 {lo}) (<= {lo} {hi}) (<= {hi} (len {v})))", lo = lo, hi = hi, v = v);
                (guard, format!("(slice {} {} {})", v, lo, hi), v.to_string())
            }),
            6 if t == T::Ints && self.r.one_in(3) => format!("(map {} {})", self.r.pick(&["P.n", "P.m"]), self.expr(T::Recs, d)),
            6 => {
                let from = self.r.ty(&T::ELEMS);
                format!("(map {} {})", self.lambda(from, elem, d), self.expr(from.vec(), d))
            }
            7 => format!("(filter {} {})", self.lambda(elem, T::Bool, d), self.expr(t, d)),
            _ if t == T::Ints && self.r.one_in(2) => format!("(range {})", self.r.below(5)),
            _ if t == T::Ints => format!("(same {})", self.expr(t, d)),
            _ if t == T::Rows => format!("(same-rows {})", self.expr(t, d)),
            _ if t == T::Recs => format!("(same-recs {})", self.expr(t, d)),
            _ => self.leaf(t),
        }
    }

    /// `all?` or `map` with a vector built from its element inside: one
    /// binder within another. What comes before moves the counters that
    /// number the two kinds of binder, so that their numbers meet.
    fn nested(&mut self, t: T) -> String {
        let mut before = String::new();
        for _ in 0..self.r.below(4) {
            before += self.r.pick(&["p (size xs) ", "p (all? (fn [a] true) xs) ", "p (rest [0 0]) "]);
        }
        let built =
            self.r.pick(&["(cons x xs)", "(concat [x] xs)", "(concat xs [x])", "(rest (cons 0 (cons x xs)))", "(slice (cons x xs) 0 1)"]);
        let c = self.r.int(3);
        let claim = match self.r.below(4) {
            0 => format!("(all? (fn [y] (<= y x)) {})", built),
            1 => format!("(sorted? {})", built),
            2 => format!("(= {} (cons {} xs))", built, c),
            _ => format!("(< (get {} 0) {})", built, c),
        };
        let body = match t {
            T::Ints => format!("(map (fn [x] (+ {} (get {} 0))) xs)", c, built),
            _ => format!("(all? (fn [x] {}) xs)", claim),
        };
        format!("(let [{}] {})", before, body)
    }
}

/// Runs `main` with every contract checked: its result as source text, or
/// the kind of the error.
fn run(src: &str) -> Result<String, String> {
    let (forms, spans) = parse_all_spanned(src).unwrap_or_else(|e| panic!("{}\n{}", e.to_sexp(), src));
    let m = lower(&forms, &spans).unwrap_or_else(|e| panic!("{}\n{}", e.to_sexp(), src));
    let prog = Program::new(&m, &Checks::new(&m, Mode::Runtime, None));
    let r = Interp::new(&prog, false).call_main();
    r.map(|v| prog.show(&v)).map_err(|e| e.kind.to_string())
}

/// Whether every VC of the program is proved.
fn all_proved(src: &str, z3: &Z3) -> bool {
    let (forms, spans) = parse_all_spanned(src).unwrap();
    let m = lower(&forms, &spans).unwrap();
    let ty = warrant::types::check(&m)
        .unwrap_or_else(|e| panic!("generated an ill-typed program: {:?}\n{}", e.iter().map(|d| d.to_sexp()).collect::<Vec<_>>(), src));
    verify::discharge(warrant::vc::generate(&m, &ty), z3, None, 1).iter().all(|v| v.status == Status::Proved)
}

/// `f` of every item, in order, on all cores.
fn on_all_cores<I: Send, O: Send>(items: Vec<I>, f: impl Fn(I) -> O + Sync) -> Vec<O> {
    let jobs = std::thread::available_parallelism().map_or(1, |n| n.get());
    let mut out: Vec<Option<O>> = items.iter().map(|_| None).collect();
    let (queue, results) = (Mutex::new(items.into_iter().enumerate()), Mutex::new(&mut out));
    std::thread::scope(|s| {
        for _ in 0..jobs {
            s.spawn(|| loop {
                let Some((i, item)) = queue.lock().unwrap().next() else { return };
                let r = f(item);
                results.lock().unwrap()[i] = Some(r);
            });
        }
    });
    out.into_iter().map(|r| r.expect("a worker took every item")).collect()
}

const PARAMS: [(&str, T); 9] = [
    ("n", T::Int),
    ("s", T::Str),
    ("xs", T::Ints),
    ("bs", T::Bools),
    ("ss", T::Strs),
    ("rows", T::Rows),
    ("p", T::Rec),
    ("ps", T::Recs),
    ("k", T::Enum),
];

struct Case {
    ret: T,
    body: String,
    args: Vec<String>,
    /// `requires` that fix most of the parameters to `args`.
    pins: String,
}

fn case(seed: u64) -> Case {
    // Neighboring seeds give xorshift nearly the same first numbers.
    let mut g = Gen { r: Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1), scope: PARAMS.to_vec() };
    let mut pins = String::new();
    let mut args = Vec::new();
    for (name, t) in PARAMS {
        let Some(elem) = t.elem() else {
            let v = g.lit(t);
            if !g.r.one_in(6) {
                pins += &format!(" (= {} {})", name, v);
            }
            args.push(v);
            continue;
        };
        let items: Vec<String> = (0..g.r.below(4)).map(|_| g.lit(elem)).collect();
        if !g.r.one_in(6) {
            pins += &format!(" (= (len {}) {})", name, items.len());
            for (i, v) in items.iter().enumerate() {
                pins += &format!(" (= (get {} {}) {})", name, i, v);
            }
        }
        args.push(format!("[{}]", items.join(" ")));
    }
    let (ret, body) = if g.r.one_in(4) {
        let ret = if g.r.one_in(3) { T::Ints } else { T::Bool };
        (ret, g.nested(ret))
    } else {
        let ret = g.r.ty(&T::ALL);
        (ret, g.expr(ret, 3))
    };
    Case { ret, body, args, pins }
}

/// The vector or record `v`, as source text, with element or field number
/// `n` changed.
fn near_miss(v: &str, n: u64) -> Option<String> {
    let (mut forms, _) = parse_all_spanned(v).unwrap();
    match forms.first_mut()? {
        Sexp::Vector(items) => {
            let at = n.checked_rem(items.len() as u64)? as usize;
            change(&mut items[at], n / 7);
        }
        record @ Sexp::List(_) => change(record, n),
        _ => return None,
    }
    Some(flat(&forms[0]))
}

/// Makes `v` another value of its type.
fn change(v: &mut Sexp, n: u64) {
    match v {
        Sexp::Int(n) => *n ^= 1,
        Sexp::Bool(b) => *b = !*b,
        Sexp::Str(s) => s.push('a'),
        Sexp::Vector(row) if row.is_empty() => row.push(Sexp::Int(0)),
        Sexp::Vector(row) => drop(row.pop()),
        // A constructor with no fields becomes another.
        Sexp::List(record) if record.len() == 1 => *v = parse_all_spanned("(K.Num :n 0 :m 0)").unwrap().0.remove(0),
        // `(P :n 1 ...)`: the name, then a keyword and a value for each field.
        Sexp::List(record) => {
            let fields = (record.len() as u64 - 1) / 2;
            change(&mut record[2 + 2 * (n % fields) as usize], n / fields);
        }
        other => panic!("no such element: {:?}", other),
    }
}

impl Case {
    fn f(&self, ensures: &str) -> String {
        let ps: Vec<String> = PARAMS.iter().map(|(n, t)| format!("{} : {}", n, t.src())).collect();
        format!(
            "{}(defn f [{}] -> {}\n  (:requires true{})\n  (:ensures {})\n  {})\n",
            HELPERS,
            ps.join(" "),
            self.ret.src(),
            self.pins,
            ensures,
            self.body
        )
    }
    fn result(&self) -> Result<String, String> {
        run(&format!("{}(defn main [] -> {} (f {}))\n", self.f("true"), self.ret.src(), self.args.join(" ")))
    }
}

/// What the solver made of one case.
#[derive(PartialEq)]
enum Outcome {
    /// It proved the result the program gives, and not that it differs.
    Agrees,
    /// It proved neither.
    Open,
    /// The program fails, and some VC says so.
    Fails,
}

/// The number of generated programs. More find more, for a longer run.
const CASES: u64 = 1000;

#[test]
fn no_result_but_the_one_at_run_time_is_proved() {
    let Some(z3) = Z3::find_for_test(300) else { return };
    let outcomes = on_all_cores((1..=CASES).collect(), |seed| {
        let c = case(seed);
        match c.result() {
            Err(kind) => {
                let src = c.f("true");
                assert!(!all_proved(&src, &z3), "case {}: proved, yet (f {}) fails with {}:\n{}", seed, c.args.join(" "), kind, src);
                Outcome::Fails
            }
            Ok(v) => {
                let near = near_miss(&v, seed).map(|w| format!("(= result {})", w));
                for claim in [format!("(not (= result {}))", v)].into_iter().chain(near) {
                    let wrong = c.f(&claim);
                    assert!(!all_proved(&wrong, &z3), "case {}: proved, yet (f {}) is {}:\n{}", seed, c.args.join(" "), v, wrong);
                }
                if all_proved(&c.f(&format!("(= result {})", v)), &z3) {
                    Outcome::Agrees
                } else {
                    Outcome::Open
                }
            }
        }
    });
    let count = |o: Outcome| outcomes.iter().filter(|x| **x == o).count() as u64;
    let (agrees, open, fails) = (count(Outcome::Agrees), count(Outcome::Open), count(Outcome::Fails));
    eprintln!("agrees {} open {} fails {}", agrees, open, fails);
    // Where the solver cannot tell the right result, it could not prove a
    // wrong one either, so only the cases that agree test the encoding.
    assert!(agrees >= CASES / 3 && fails >= CASES / 100, "agrees {} open {} fails {}", agrees, open, fails);
}

/// Every pair, as a random program rarely compares the two that matter.
#[test]
fn strings_are_equal_to_the_solver_as_at_run_time() {
    let Some(z3) = Z3::find_for_test(2000) else { return };
    let pairs: Vec<(&str, &str)> = STRS.iter().flat_map(|a| STRS.iter().map(|b| (*a, *b))).collect();
    on_all_cores(pairs, |(a, b)| {
        let claim = |equal: bool| {
            let (l, r) = (quote_str(a), quote_str(b));
            format!("(defn f [] -> Bool (:ensures (= result {})) (= {} {}))\n", equal, l, r)
        };
        let same = run(&format!("{}(defn main [] -> Bool (f))\n", claim(a == b)));
        assert_eq!(same.as_deref(), Ok(if a == b { "true" } else { "false" }));
        assert!(!all_proved(&claim(a != b), &z3), "proved: {}", claim(a != b));
        // Z3 cannot hold a character above U+2FFFF, so nothing is known of it.
        let known = [a, b].iter().all(|s| s.chars().all(|c| c <= warrant::smt::MAX_CHAR));
        assert_eq!(all_proved(&claim(a == b), &z3), known, "{}", claim(a == b));
    });
}

/// Places in a vector of 4 or more elements, in strictly rising order.
const CUTS: &[&str] = &["0", "1", "(/ (len xs) 2)", "(- (len xs) 1)", "(len xs)"];

/// A part of `xs`: a slice, or the `rest` or a slice of one.
fn part(r: &mut Rng) -> String {
    let lo = r.below(CUTS.len() - 1);
    let hi = lo + 1 + r.below(CUTS.len() - 1 - lo);
    let slice = format!("(slice xs {} {})", CUTS[lo], CUTS[hi]);
    match r.below(6) {
        0 => format!("(rest {})", slice),
        1 => format!("(slice {s} 1 (len {s}))", s = slice),
        2 => "(rest xs)".into(),
        3 => "xs".into(),
        _ => slice,
    }
}

/// Claims about every element of one part of a vector from claims about
/// others: the reasoning of divide and conquer (D50). Whether one holds
/// depends on whether the parts cover it, so an index off by one shows.
#[test]
fn proved_claims_about_parts_of_a_vector_hold_at_run_time() {
    let Some(z3) = Z3::find_for_test(500) else { return };
    let results = on_all_cores((1..=400u64).collect(), |seed| {
        let mut r = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        let of = [T::Rows, T::Recs, T::Ints, T::Ints][seed as usize % 4];
        let of_each = if of == T::Recs {
            r.pick(&["(< (P.n x) c)", "(= x (get xs 0))", "(<= (P.n x) (P.m x))"])
        } else if of == T::Rows {
            r.pick(&["(< (len x) c)", "(= x (get xs 0))", "(all? (fn [y] (<= y c)) x)"])
        } else {
            r.pick(&["(< x c)", "(>= x c)", "(= (mod x 2) 0)", "(<= x (get xs 0))", "(or (< x c) (= x (get xs 1)))"])
        };
        let claim = |part: &str| format!("(all? (fn [x] {}) {})", of_each, part);
        let (given, wanted) = if of == T::Ints && r.one_in(4) {
            (vec![format!("(sorted? {})", part(&mut r))], format!("(sorted? {})", part(&mut r)))
        } else {
            let given = (0..1 + r.below(2)).map(|_| claim(&part(&mut r))).collect();
            (given, claim(&part(&mut r)))
        };
        let given = format!("(>= (len xs) 4) {}", given.join(" "));
        let head = format!("{}(defn f [xs : {} c : i64] -> Bool\n", HELPERS, of.src());
        let src = format!("{}  (:requires {})\n  (:ensures result)\n  {})\n", head, given, wanted);
        if !all_proved(&src, &z3) {
            return None;
        }
        // Few values, so that the claims often hold.
        let mut met = 0;
        for _ in 0..60 {
            let mut item = || match of {
                T::Rows => r.pick(&["[]", "[0]", "[1]", "[0 1]"]).to_string(),
                T::Recs => T::Rec.sample().replace(":n 0", &format!(":n {}", r.int(1))),
                _ => r.int(1).to_string(),
            };
            let n = 4 + seed as usize % 4;
            let xs: Vec<String> = (0..n).map(|_| item()).collect();
            let input = format!("xs [{}] c {}", xs.join(" "), r.int(2));
            let main = format!("(defn main [] -> Bool (let [{}] (if (and {}) (f xs c) false)))\n", input, given);
            match run(&format!("{}{}", src, main)) {
                Ok(v) => met += usize::from(v == "true"),
                Err(kind) => panic!("case {}: proved, yet it fails with {} for {}:\n{}", seed, kind, input, src),
            }
        }
        Some(met)
    });
    let proved = results.iter().flatten().count();
    let exercised = results.iter().flatten().filter(|met| **met > 0).count();
    eprintln!("proved {} of {}, {} on an input that meets the requires", proved, results.len(), exercised);
    assert!(exercised >= 100 && results.len() - proved >= 100, "proved {} exercised {}", proved, exercised);
}
