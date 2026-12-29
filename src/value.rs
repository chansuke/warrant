//! Values of the IR runtime, and its vectors (M2-2): a shared buffer and a
//! window into it.
//! `rest` and `slice` narrow the window without copying. `cons` and
//! `concat` write into the buffer in place when no other value refers to it
//! (`Arc::get_mut`), so a value never changes once another can see it.
//! Buffer slots outside every window are dead: in-place writes reuse them.
//! A window that shrinks below a quarter of its buffer is copied out, so a
//! small slice does not keep a large buffer alive.

use crate::ast::TypeDef;
use crate::builtin::Builtin;
use crate::ir::Lambda;
use std::sync::Arc;

#[derive(Clone)]
pub enum Value {
    Int(i64),
    Bool(bool),
    Str(Arc<str>),
    Vec(Vector),
    /// A record or an enum.
    Data(Arc<Data>),
    Closure(Arc<Closure>),
    Func(usize),
    Builtin(Builtin),
    /// The function that reads a field of a record.
    Getter(Arc<TypeDef>, usize),
}

/// A value of a record or an enum.
pub struct Data {
    pub(crate) ty: Arc<TypeDef>,
    /// The number of the constructor that made it: 0 for a record.
    pub(crate) ctor: usize,
    pub(crate) fields: Vec<Value>,
}

impl Drop for Data {
    fn drop(&mut self) {
        free_nested(&mut self.fields);
    }
}

impl Data {
    /// Reads field `i`, moving it out when nothing else refers to `self`.
    pub(crate) fn field(mut self: Arc<Self>, i: usize) -> Value {
        match Arc::get_mut(&mut self) {
            Some(d) => std::mem::replace(&mut d.fields[i], DEAD),
            None => self.fields[i].clone(),
        }
    }

    /// Replaces some fields, in place when nothing else refers to `self`.
    pub(crate) fn with(mut self: Arc<Self>, new: impl Iterator<Item = (usize, Value)>) -> Arc<Data> {
        if Arc::get_mut(&mut self).is_none() {
            self = Arc::new(Data { ty: self.ty.clone(), ctor: self.ctor, fields: self.fields.clone() });
        }
        let d = Arc::get_mut(&mut self).expect("unique, or just copied");
        new.for_each(|(i, v)| d.fields[i] = v);
        self
    }

    /// Reads the fields `which`, in order, moving them out when nothing
    /// else refers to `self`.
    pub(crate) fn take(mut self: Arc<Self>, which: impl Iterator<Item = usize>) -> Vec<Value> {
        match Arc::get_mut(&mut self) {
            Some(d) => which.map(|i| std::mem::replace(&mut d.fields[i], DEAD)).collect(),
            None => which.map(|i| self.fields[i].clone()).collect(),
        }
    }
}

pub struct Closure {
    pub(crate) code: Arc<Lambda>,
    pub(crate) captured: Vec<Value>,
}

impl Drop for Closure {
    fn drop(&mut self) {
        free_nested(&mut self.captured);
    }
}

/// Drops `values` with a work list instead of recursion when they own
/// vectors, records or closures, so freeing a deeply nested value (a vector of a
/// vector of ..., or the buffers a ConsTail loop releases at once) never
/// overflows the stack. Values another reference still holds are left alone.
/// `Arc::into_inner` hands the contents to exactly one of the owners that
/// let go, so this holds when owners on several threads drop at once.
fn free_nested(values: &mut Vec<Value>) {
    if !values.iter().any(|v| matches!(v, Value::Vec(_) | Value::Data(_) | Value::Closure(_))) {
        return;
    }
    let mut work = std::mem::take(values);
    while let Some(v) = work.pop() {
        match v {
            Value::Vec(xs) => {
                if let Some(mut elems) = xs.take_buf() {
                    work.append(&mut elems);
                }
            }
            Value::Data(d) => {
                if let Some(mut d) = Arc::into_inner(d) {
                    work.append(&mut d.fields);
                }
            }
            Value::Closure(c) => {
                if let Some(mut c) = Arc::into_inner(c) {
                    work.append(&mut c.captured);
                }
            }
            _ => {}
        }
        // Whatever is dropped here has nothing left inside it.
    }
}

/// The buffer of a vector when no other value refers to it. It takes the field, not a
/// method on `Vector`, so the caller can still move the window while it writes.
fn unique(buf: &mut Option<Arc<Vec<Value>>>) -> Option<&mut Vec<Value>> {
    buf.as_mut().and_then(Arc::get_mut)
}

/// Fills dead buffer slots, and fields that were moved out.
const DEAD: Value = Value::Bool(false);

#[derive(Clone)]
pub struct Vector {
    /// Released only through `Arc::into_inner` (`take_buf`), so of the
    /// owners that drop it, exactly one gets the elements, even when they
    /// drop at once on different threads. `None` only once taken, in
    /// `drop` or `take_buf`.
    buf: Option<Arc<Vec<Value>>>,
    start: usize,
    len: usize,
}

/// What an operation copied, for the profiler's `vec-allocs` / `vec-elems`.
pub struct Copied {
    /// Whether a new buffer was allocated.
    pub alloc: bool,
    pub elems: usize,
}

impl Copied {
    const NOTHING: Copied = Copied { alloc: false, elems: 0 };
}

impl Drop for Vector {
    fn drop(&mut self) {
        if let Some(mut elems) = self.buf.take().and_then(Arc::into_inner) {
            free_nested(&mut elems);
        }
    }
}

impl Vector {
    /// Gives up this reference to the buffer without running `drop`, and
    /// returns the elements if it was the last one.
    pub(crate) fn take_buf(mut self) -> Option<Vec<Value>> {
        self.buf.take().and_then(Arc::into_inner)
    }

    pub fn new(items: Vec<Value>) -> Vector {
        let len = items.len();
        Vector { buf: Some(Arc::new(items)), start: 0, len }
    }

    fn buf(&self) -> &[Value] {
        self.buf.as_deref().map_or(&[], Vec::as_slice)
    }

    pub fn as_slice(&self) -> &[Value] {
        &self.buf()[self.start..self.start + self.len]
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The caller has checked that `self` is not empty.
    pub fn rest(mut self) -> (Vector, Copied) {
        if let Some(buf) = unique(&mut self.buf) {
            buf[self.start] = DEAD;
        }
        self.start += 1;
        self.len -= 1;
        self.compacted()
    }

    /// The caller has checked `lo <= hi <= len`.
    pub fn slice(mut self, lo: usize, hi: usize) -> (Vector, Copied) {
        self.start += lo;
        self.len = hi - lo;
        self.compacted()
    }

    /// Copies the window out once it covers under a quarter of the buffer.
    /// Each copy at least quarters the buffer, so the copies a run of
    /// narrowings makes add up to less than the original buffer.
    fn compacted(self) -> (Vector, Copied) {
        if self.len * 4 >= self.buf().len() {
            return (self, Copied::NOTHING);
        }
        let v = Vector::new(self.as_slice().to_vec());
        (v, Copied { alloc: true, elems: self.len })
    }

    pub fn cons(mut self, x: Value) -> (Vector, Copied) {
        if self.start > 0 {
            if let Some(buf) = unique(&mut self.buf) {
                self.start -= 1;
                buf[self.start] = x;
                self.len += 1;
                return (self, Copied::NOTHING);
            }
        }
        // Room in front for as many more conses as there are elements, so a
        // run of conses copies O(1) elements each on average.
        let mut v = self.with_room(self.len.max(1));
        let copied = Copied { alloc: true, elems: v.len + 1 };
        let buf = unique(&mut v.buf).expect("just copied");
        v.start -= 1;
        buf[v.start] = x;
        v.len += 1;
        (v, copied)
    }

    /// A copy of the window in a new buffer with `room` dead slots in front.
    fn with_room(&self, room: usize) -> Vector {
        let mut buf = Vec::with_capacity(room + self.len);
        buf.resize(room, DEAD);
        buf.extend_from_slice(self.as_slice());
        Vector { buf: Some(Arc::new(buf)), start: room, len: self.len }
    }

    pub fn concat(mut self, mut other: Vector) -> (Vector, Copied) {
        // Write the shorter side into a buffer nothing else refers to:
        // `(concat acc [x])` appends to `acc`, `(concat [x] acc)` prepends.
        if self.len < other.len && unique(&mut other.buf).is_some() {
            let mut copied = Copied { alloc: false, elems: self.len };
            if other.start < self.len {
                other = other.with_room(self.len + other.len);
                copied = Copied { alloc: true, elems: self.len + other.len };
            }
            let buf = unique(&mut other.buf).expect("unique, or just copied");
            other.start -= self.len;
            buf[other.start..other.start + self.len].clone_from_slice(self.as_slice());
            other.len += self.len;
            return (other, copied);
        }
        if let Some(buf) = unique(&mut self.buf) {
            buf.truncate(self.start + self.len);
            buf.extend_from_slice(other.as_slice());
            self.len += other.len;
            return (self, Copied { alloc: false, elems: other.len });
        }
        let mut buf = Vec::with_capacity(self.len + other.len);
        buf.extend_from_slice(self.as_slice());
        buf.extend_from_slice(other.as_slice());
        let len = buf.len();
        (Vector::new(buf), Copied { alloc: true, elems: len })
    }
}

#[cfg(test)]
mod tests {
    /// Every value a vector holds takes this much, so a larger one slows
    /// programs that never use what made it larger.
    #[test]
    fn a_value_takes_four_words() {
        assert_eq!(std::mem::size_of::<super::Value>(), 32);
    }

    /// Records nest this deep only without type checking, inside vectors.
    #[test]
    fn a_deep_chain_of_records_is_freed_without_recursion() {
        use super::{Arc, Data, Value, Vector};
        use crate::ast::{Ctor, Type, TypeDef};
        let ctors = vec![Ctor { name: "R".into(), fields: vec![("v".into(), Type::I64)] }];
        let ty = Arc::new(TypeDef { name: "R".into(), is_enum: false, ctors });
        let chain = move || {
            let mut v = Value::Int(0);
            for _ in 0..300_000 {
                v = Value::Data(Arc::new(Data { ty: ty.clone(), ctor: 0, fields: vec![Value::Vec(Vector::new(vec![v]))] }));
            }
        };
        std::thread::Builder::new().stack_size(64 << 10).spawn(chain).unwrap().join().unwrap();
    }

    /// D21: the SMT encoding assumes no vector is longer than `MAX_LEN`.
    #[test]
    fn smt_vector_length_bound_covers_every_allocatable_vector() {
        let most = isize::MAX as u64 / std::mem::size_of::<super::Value>() as u64;
        assert!(most <= crate::smt::MAX_LEN as u64, "{} > {}", most, crate::smt::MAX_LEN);
    }
}
