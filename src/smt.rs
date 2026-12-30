//! The SMT-LIB vocabulary Warrant values are encoded in (D13). Integers are
//! mathematical `Int` with explicit range obligations. A vector is a datatype
//! of an array and a length, one per element sort. A record is a datatype of
//! its fields.

use crate::ast::TypeDef;
use crate::types::Ty;

/// Datatype suffix for `(Vec elem)`: `VI` for i64, `VB` for Bool, `VS` for
/// Str, and `V` before the element's own for a vector of vectors or records.
/// Vectors of functions have no encoding.
pub fn vec_sort(elem: &Ty) -> Option<String> {
    match elem {
        Ty::I64 => Some("VI".into()),
        Ty::Bool => Some("VB".into()),
        Ty::Str => Some("VS".into()),
        Ty::Vec(e) => Some(format!("V{}", vec_sort(e)?)),
        Ty::Data(r) => Some(format!("V{}", record_sort(r))),
        Ty::Fn(..) | Ty::Var(_) => None,
    }
}

/// The SMT sort of a Warrant type, when it has one.
pub fn sort(t: &Ty) -> Option<String> {
    match t {
        Ty::I64 => Some("Int".into()),
        Ty::Bool => Some("Bool".into()),
        Ty::Str => Some("String".into()),
        Ty::Vec(e) => vec_sort(e),
        Ty::Data(r) => Some(record_sort(r)),
        Ty::Fn(..) | Ty::Var(_) => None,
    }
}

/// A part of a plain SMT symbol, distinct for distinct names. It holds no
/// `/`, and `%` only before a hexadecimal number and a `.`.
fn plain(name: &str) -> String {
    let mut out = String::new();
    for c in name.chars() {
        if c.is_ascii_alphanumeric() {
            out.push(c);
        } else {
            out.push_str(&format!("%{:x}.", c as u32));
        }
    }
    out
}

/// The datatype of a record or an enum. `quote_sym` writes no `%` before a
/// `.`, so no variable has a name made from this one.
pub fn record_sort(r: &TypeDef) -> String {
    format!("R%.{}", plain(&r.name))
}

/// The SMT name of constructor `c` without its `mk-` or `get-`: the sort,
/// and for an enum the constructor.
fn ctor_part(t: &TypeDef, c: usize) -> String {
    if t.is_enum {
        format!("{}/{}", record_sort(t), plain(&t.ctors[c].name))
    } else {
        record_sort(t)
    }
}

/// The selector of field `field` of constructor `c`.
pub fn field_sel(t: &TypeDef, c: usize, field: usize) -> String {
    format!("get-{}/{}", ctor_part(t, c), plain(&t.ctors[c].fields[field].0))
}

/// The SMT constructor of constructor `c`.
pub fn ctor_fn(t: &TypeDef, c: usize) -> String {
    format!("mk-{}", ctor_part(t, c))
}

/// A value of constructor `c`. One with no fields is a constant.
pub fn make_record(t: &TypeDef, c: usize, fields: &[String]) -> String {
    if fields.is_empty() {
        ctor_fn(t, c)
    } else {
        format!("({} {})", ctor_fn(t, c), fields.join(" "))
    }
}

/// Whether `term` was made by constructor `c`.
pub fn is_ctor(t: &TypeDef, c: usize, term: &str) -> String {
    format!("((_ is {}) {})", ctor_fn(t, c), term)
}

/// The function that compares two values of type `t`: `=` only where it
/// means the same as at run time, so not for a type that holds a vector.
pub fn eq_fn(t: &Ty) -> Option<String> {
    Some(match t {
        Ty::I64 | Ty::Bool | Ty::Str => "=".into(),
        Ty::Vec(e) => format!("eq-{}", vec_sort(e)?),
        Ty::Data(r) => format!("eq-{}", record_sort(r)),
        Ty::Fn(..) | Ty::Var(_) => return None,
    })
}

/// The datatype and the equality of a record or an enum, whose field types
/// come first. Two values are equal when one constructor made both and
/// their fields are equal (§5.2 of M4_DESIGN).
pub fn record_decl(r: &TypeDef) -> Option<String> {
    let s = record_sort(r);
    let (mut ctors, mut cases) = (Vec::new(), Vec::new());
    for (c, ctor) in r.ctors.iter().enumerate() {
        let (mut sels, mut eqs) = (Vec::new(), Vec::new());
        for (i, (_, t)) in ctor.fields.iter().enumerate() {
            let (t, sel) = (Ty::from_type(t), field_sel(r, c, i));
            sels.push(format!(" ({} {})", sel, sort(&t)?));
            eqs.push(format!("({} ({sel} a) ({sel} b))", eq_fn(&t)?, sel = sel));
        }
        ctors.push(format!("({}{})", ctor_fn(r, c), sels.concat()));
        if r.is_enum {
            eqs.splice(0..0, [is_ctor(r, c, "a"), is_ctor(r, c, "b")]);
        }
        cases.push(format!("(and {})", eqs.join(" ")));
    }
    let eq = if let [one] = &cases[..] { one.clone() } else { format!("(or {})", cases.join(" ")) };
    Some(format!("(declare-datatype {s} ({}))\n(define-fun eq-{s} ((a {s}) (b {s})) Bool {})\n", ctors.join(" "), eq, s = s))
}

/// Some value of a type that has a sort.
pub fn default_value(t: &Ty) -> Option<String> {
    Some(match t {
        Ty::I64 => "0".into(),
        Ty::Bool => "false".into(),
        Ty::Str => "\"\"".into(),
        Ty::Vec(e) => format!("(mk-{} {} 0)", vec_sort(e)?, default_array(e)?),
        Ty::Data(r) => {
            let fields: Option<Vec<String>> = r.ctors[0].fields.iter().map(|(_, t)| default_value(&Ty::from_type(t))).collect();
            make_record(r, 0, &fields?)
        }
        Ty::Fn(..) | Ty::Var(_) => return None,
    })
}

/// An array holding `default_value` of the element type everywhere.
pub fn default_array(elem: &Ty) -> Option<String> {
    Some(format!("((as const (Array Int {})) {})", sort(elem)?, default_value(elem)?))
}

/// The datatype and the equality of a vector whose elements, vectors or
/// records, have the suffix `inner`. `PRELUDE` has those of the other vectors, in the same
/// form. Elements are compared with `eq-`, never with `=`: `=` also compares
/// what an array holds outside the vector.
pub fn vec_decl(inner: &str) -> String {
    format!(
        "(declare-datatype V{e} ((mk-V{e} (arr-V{e} (Array Int {e})) (len-V{e} Int))))
(define-fun eq-V{e} ((a V{e}) (b V{e})) Bool
  (and (= (len-V{e} a) (len-V{e} b))
       (forall ((i Int)) (=> (and (<= 0 i) (< i (len-V{e} a))) (eq-{e} (select (arr-V{e} a) i) (select (arr-V{e} b) i))))))
",
        e = inner
    )
}

pub const I64_MIN: &str = "(- 9223372036854775808)";

/// An upper bound on any vector's length: the interpreter cannot allocate
/// more than `isize::MAX` bytes of `Value`s (D21). Two lengths added together
/// still fit in i64.
pub const MAX_LEN: i64 = 1 << 59;

/// SMT-LIB has no negative literals: `-5` is `(- 5)`.
pub fn int_lit(n: i64) -> String {
    if n < 0 {
        format!("(- {})", n.unsigned_abs())
    } else {
        n.to_string()
    }
}

/// A quoted SMT symbol. Warrant symbols may contain `|` and `\`, which a
/// quoted symbol cannot, so they are escaped; the escape keeps distinct names
/// distinct.
pub fn quote_sym(name: &str) -> String {
    let mut out = String::from("|");
    for c in name.chars() {
        match c {
            '%' | '|' | '\\' => out.push_str(&format!("%{:02x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('|');
    out
}

/// The highest character Z3 reads in a `\u{..}` escape. Above it, the escape
/// is the text it is written with, so a string literal would mean another
/// string (2026-12-06, Z3 5.1.0).
pub const MAX_CHAR: char = '\u{2ffff}';

/// The SMT literal for `s`, or `None` when `s` has a character Z3 cannot hold.
pub fn str_lit(s: &str) -> Option<String> {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            c if c > MAX_CHAR => return None,
            '"' => out.push_str("\"\""),
            // Z3 reads `\u{..}` in a literal as an escape, so a backslash is one too.
            '\\' => out.push_str("\\u{5c}"),
            ' '..='~' => out.push(c),
            c => out.push_str(&format!("\\u{{{:x}}}", c as u32)),
        }
    }
    out.push('"');
    Some(out)
}

/// The string that an SMT literal stands for, as Z3 prints it in a model:
/// `""` is a quote and `\u{..}` a character. Text that is no such escape,
/// or stands for no Rust character, is kept as it is.
pub fn str_value(lit: &str) -> Option<String> {
    let text = lit.strip_prefix('"')?.strip_suffix('"')?.replace("\"\"", "\"");
    let mut parts = text.split("\\u{");
    let mut out = parts.next()?.to_string();
    for part in parts {
        let escape = part.split_once('}').and_then(|(hex, rest)| Some((char::from_u32(u32::from_str_radix(hex, 16).ok()?)?, rest)));
        match escape {
            Some((c, rest)) => {
                out.push(c);
                out.push_str(rest);
            }
            None => {
                out.push_str("\\u{");
                out.push_str(part);
            }
        }
    }
    Some(out)
}

pub const PRELUDE: &str = r#"(declare-datatype VI ((mk-VI (arr-VI (Array Int Int)) (len-VI Int))))
(declare-datatype VB ((mk-VB (arr-VB (Array Int Bool)) (len-VB Int))))
(declare-datatype VS ((mk-VS (arr-VS (Array Int String)) (len-VS Int))))
(define-fun in64 ((x Int)) Bool (and (<= (- 9223372036854775808) x) (<= x 9223372036854775807)))
(define-fun tdiv ((a Int) (b Int)) Int
  (ite (>= a 0) (ite (> b 0) (div a b) (- (div a (- b))))
                (ite (> b 0) (- (div (- a) b)) (div (- a) (- b)))))
(define-fun sorted-VI ((v VI)) Bool
  (forall ((i Int) (j Int))
    (! (=> (and (<= 0 i) (<= i j) (< j (len-VI v))) (<= (select (arr-VI v) i) (select (arr-VI v) j)))
       :pattern ((select (arr-VI v) i) (select (arr-VI v) j)))))
(define-fun eq-VI ((a VI) (b VI)) Bool
  (and (= (len-VI a) (len-VI b))
       (forall ((i Int)) (=> (and (<= 0 i) (< i (len-VI a))) (= (select (arr-VI a) i) (select (arr-VI b) i))))))
(define-fun eq-VB ((a VB) (b VB)) Bool
  (and (= (len-VB a) (len-VB b))
       (forall ((i Int)) (=> (and (<= 0 i) (< i (len-VB a))) (= (select (arr-VB a) i) (select (arr-VB b) i))))))
(define-fun eq-VS ((a VS) (b VS)) Bool
  (and (= (len-VS a) (len-VS b))
       (forall ((i Int)) (=> (and (<= 0 i) (< i (len-VS a))) (= (select (arr-VS a) i) (select (arr-VS b) i))))))
"#;

/// Occurrence counts for `perm?` on the vector sort `vs` of elements of
/// sort `es`: `(cnt-VS v x)` is how often `x` occurs in `v`,
/// `(rcnt-VS v lo hi x)` the same within `[lo, hi)`. Elements are compared
/// with SMT `=`, which means `=` only for a type without vectors (M4-4).
pub fn counts_decl(vs: &str, es: &str) -> String {
    format!(
        r#"(declare-fun cnt-{s} ({s} {e}) Int)
(declare-fun rcnt-{s} ({s} Int Int {e}) Int)
(assert (forall ((v {s}) (x {e})) (! (= (cnt-{s} v x) (rcnt-{s} v 0 (len-{s} v) x)) :pattern ((cnt-{s} v x)))))
(assert (forall ((v {s}) (a Int) (x {e})) (! (= (rcnt-{s} v a a x) 0) :pattern ((rcnt-{s} v a a x)))))
(assert (forall ((v {s}) (a Int) (b Int) (c Int) (x {e}))
  (! (=> (and (<= 0 a) (<= a b) (<= b c) (<= c (len-{s} v))) (= (+ (rcnt-{s} v a b x) (rcnt-{s} v b c x)) (rcnt-{s} v a c x)))
     :pattern ((rcnt-{s} v a b x) (rcnt-{s} v b c x)))))
"#,
        s = vs,
        e = es
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The counts of i64 vectors are the text they were before M4-4, so the
    /// proof cache (D15) still holds every proof of a `perm?` on them.
    #[test]
    fn the_counts_of_i64_vectors_are_unchanged() {
        let before = r#"(declare-fun cnt-VI (VI Int) Int)
(declare-fun rcnt-VI (VI Int Int Int) Int)
(assert (forall ((v VI) (x Int)) (! (= (cnt-VI v x) (rcnt-VI v 0 (len-VI v) x)) :pattern ((cnt-VI v x)))))
(assert (forall ((v VI) (a Int) (x Int)) (! (= (rcnt-VI v a a x) 0) :pattern ((rcnt-VI v a a x)))))
(assert (forall ((v VI) (a Int) (b Int) (c Int) (x Int))
  (! (=> (and (<= 0 a) (<= a b) (<= b c) (<= c (len-VI v))) (= (+ (rcnt-VI v a b x) (rcnt-VI v b c x)) (rcnt-VI v a c x)))
     :pattern ((rcnt-VI v a b x) (rcnt-VI v b c x)))))
"#;
        assert_eq!(counts_decl("VI", "Int"), before);
    }

    #[test]
    fn distinct_names_stay_distinct_symbols() {
        let names = ["a|b", "a_b", "a%7cb", "a\\b", "a%5cb", "x 1"];
        let syms: std::collections::BTreeSet<String> = names.iter().map(|n| quote_sym(n)).collect();
        assert_eq!(syms.len(), names.len());
        assert!(syms.iter().all(|s| !s[1..s.len() - 1].contains(['|', '\\'])));
    }

    #[test]
    fn distinct_records_and_fields_have_distinct_plain_symbols() {
        use crate::ast::{Ctor, Type};
        // A record, or an enum with the constructor named.
        let types = [
            ("A", None, "x"),
            ("A", None, "X"),
            ("A%", None, "x"),
            ("A%25.", None, "x"),
            ("A/", None, "x"),
            ("A|\\é", None, "x-y"),
            ("I", None, "x"),
            ("A", Some("X"), "x"),
            ("A", Some("x"), "X"),
            ("A", Some("X/x"), "y"),
            ("A", Some("Y"), "x/y"),
        ];
        let mut sels: Vec<String> = Vec::new();
        for (name, ctor, field) in types {
            let fields = vec![(field.to_string(), Type::I64)];
            let ctors = vec![Ctor { name: ctor.unwrap_or(name).to_string(), fields }];
            let t = TypeDef { name: name.to_string(), is_enum: ctor.is_some(), ctors };
            sels.push(field_sel(&t, 0, 0));
            if t.is_enum {
                sels.push(ctor_fn(&t, 0));
            }
        }
        assert_eq!(sels.iter().collect::<std::collections::BTreeSet<_>>().len(), sels.len(), "{:?}", sels);
        assert!(sels.iter().all(|s| s.chars().all(|c| c.is_ascii_alphanumeric() || "-%./".contains(c))), "{:?}", sels);
        // Even a variable that is written like a selector is another symbol.
        assert!(sels.iter().all(|s| quote_sym(s) != format!("|{}|", s)));
    }

    #[test]
    fn string_literals_mean_what_the_interpreter_means() {
        let Some(z) = crate::solver::Z3::find_for_test(2000) else { return };
        use crate::solver::{Outcome, Solver};
        for (lit, len) in [("\\u{41}", 6), ("a\"b", 3), ("\\", 1), ("é", 1), ("\u{2ffff}", 1)] {
            let script = format!("(assert (not (= (str.len {}) {})))", str_lit(lit).unwrap(), len);
            assert_eq!(z.check(&script, &[]).unwrap(), Outcome::Proved, "{:?}", lit);
        }
    }

    #[test]
    fn string_values_undo_string_literals() {
        for s in ["", "a\"b\"\"", "\\", "\\u{41}", "\n\té😀", "}{", "\\u{", "("] {
            assert_eq!(str_value(&str_lit(s).unwrap()).as_deref(), Some(s));
        }
        // Z3 prints a backslash as it is, and may hold a surrogate.
        for (lit, s) in [("\"\\\"", "\\"), ("\"\\u{d800}\"", "\\u{d800}"), ("\"\\u{zz}\"", "\\u{zz}")] {
            assert_eq!(str_value(lit).as_deref(), Some(s));
        }
        assert_eq!(str_value("12"), None);
        assert_eq!(str_lit("a\u{30000}"), None);
    }

    #[test]
    fn truncating_division_matches_rust() {
        let Some(z) = crate::solver::Z3::find_for_test(2000) else { return };
        use crate::solver::{Outcome, Solver};
        for (a, b) in [(7i64, 2i64), (-7, 2), (7, -2), (-7, -2), (6, 3), (-1, 5)] {
            let script = format!("{}(assert (not (= (tdiv {} {}) {})))", PRELUDE, int_lit(a), int_lit(b), int_lit(a / b));
            assert_eq!(z.check(&script, &[]).unwrap(), Outcome::Proved, "{} / {}", a, b);
        }
    }
}
