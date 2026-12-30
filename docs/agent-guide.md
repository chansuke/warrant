# Writing Warrant for a spec

`scripts/agent-loop` gives this guide to the agent that writes `X.impl.wrt`
for a spec `X.spec.wrt`. It describes the language and how the result is
judged. It must not hold the answer to a spec. `tests/agent_loop.rs` checks
every `lisp` block here with `warrant check`.

## The two files

In the spec, a `defn` without a body is an obligation: you write it, with
the same parameter names, types and return type. A `defn` with a body is
fixed code. `main` is the harness; its `(:budget (wall-ms N))` is the limit
for the median of 10 runs, on all cores, of a machine where a fixed
calibration program takes a known time. On a slower machine the limit grows
with the calibration's time, and the output shows it as `:limit-ms`.

Your file holds only `defn`, `record` and `enum` forms: each obligation, and
any helpers and types you want. Do not define a name the spec gives a
body, such as `main`, a type the spec declares, or the name of a builtin or
special form. You may call the fixed code and use the types of the spec.

## The language

```
(defn NAME [p1 : T1 p2 : T2] -> RET
  (:effects [])
  (:requires EXPR ...)
  (:ensures EXPR ...)
  (:decreases EXPR)
  BODY ...)
```

- Comments start with `;`. Types are `i64`, `Bool`, `Str`, `(Vec T)`,
  `(Fn [T ...] R)`, records and enums. Every parameter and the return type
  need one.
- Special forms: `(if C A B)` with both branches, `(let [x E y F] BODY)`,
  `(fn [x] BODY)`, `(do E ...)`, `(and ...)`, `(or ...)`, `(match E ARM ...)`.
- `+ - * / mod` work on `i64`. Overflow and division by zero are errors.
  Comparisons are `= < <= > >=`; `not` negates.
- Vectors are immutable: `[1 2 3]`, `(vec 1 2 3)`, `(len v)`, `(get v i)`,
  `(slice v from to)` (`to` is left out), `(rest v)`, `(cons x v)`,
  `(concat v w)`, `(empty? v)`, `(range n)` (0 to n - 1). An index or range
  outside the vector, and the `rest` of an empty one, are errors.
- `(map f v)`, `(fold f init v)`, `(filter f v)`, `(all? f v)`.
- `(sorted? v)`: ascending, equal neighbors allowed; `v` holds `i64`, so
  sort records by a key with `(sorted? (map Order.id v))`. `(perm? v w)`: the
  same elements, each as often, in any order. The elements may be of any type
  that holds no vector or function, records and enums included, and every
  field counts.
- `(record Order [id : i64 tags : (Vec Str)])` at the top level declares a
  type. A field cannot hold a function, and a record cannot contain itself.
  `(Order :id 1 :tags [])` makes a value, with every field in the order of
  the declaration. `(Order.id o)` reads a field, and `Order.id` is a function
  you can pass to `map`. `(Order.with o :id 2)` is a copy with some fields
  replaced, also in that order. `=` compares all fields.
- `(enum Acct (Open [balance : i64]) (Closed []))` declares a type whose
  values are made by one of its constructors: `(Acct.Open :balance 0)` or
  `(Acct.Closed)`, with every field in the order of the declaration.
  Constructor names start with a capital letter. `=` compares the
  constructor and its fields.
- `(match s (Acct.Open [:balance b] E1) (Acct.Closed [] E2))` takes a value
  apart. Write one arm for each constructor, in the order of the
  declaration; there is no `_`, and a missing arm is a type error. An arm
  names the fields it uses, in the order of the declaration, and may leave
  some out. A record has one arm: `(match o (Order [:tags ts] E))`. The last
  step of an arm is in tail position, as the branches of an `if` are.
- There are no loops; use recursion. Calls nested deeper than 200,000 are an
  error, and a plain tail call nests too. One form does not nest: a function
  whose last step is `(cons x (f ...))`, where `f` is the function itself,
  as long as its `:ensures` is not checked at run time. The judge checks no
  `:ensures` of yours at run time, so there this form has no depth limit.
- Pure calls among the arguments of one call may run in parallel.

## What must be proved

z3 must prove everything below for each function that the harness and the
obligations reach. A timeout (`unknown`, 2 seconds for each condition) or an
expression it cannot translate (`unsupported`) is a failure too.

- Every `:ensures` clause, given the `:requires`. `result` is the value the
  function returns.
- The `:requires` of the called function, at each call.
- That no index is out of range, no arithmetic overflows and nothing divides
  by zero, in bodies and in contracts.
- That each recursive function stops. `(:decreases E)` is an `i64`
  expression of the parameters. It may call builtins and a `fn` written
  inside it, but no `defn` and no function parameter. At each recursive
  call, E must be at least 0 before the call and smaller for its arguments.
- That your contract is at least as strong as the spec: the same or fewer
  `:effects`, the same or a weaker `:requires`, the same or a stronger
  `:ensures`. Declare `:effects` for each obligation.

A function with `:requires` cannot be used as a value, or called inside a
`fn`, because its precondition is then not proved.

## Making proofs work

**A caller knows only the contract of the function it calls, never its
body.** This holds for recursive calls too: inside a function, its own
`:ensures` is what you know about a smaller call. When a proof fails, ask
which fact about the result of a call it needs, add that fact to the
`:ensures` of the called function, and prove it there. A helper often needs
more clauses than its caller would ask for.

`count` is checked because its contract says what its result is. Without
the first clause, `twice` could not be proved:

```lisp
(defn count [n : i64] -> i64
  (:effects [])
  (:requires (>= n 0) (<= n 1000))
  (:ensures (= result n))
  (:decreases n)
  (if (= n 0) 0 (+ 1 (count (- n 1)))))

(defn twice [n : i64] -> i64
  (:effects [])
  (:requires (>= n 0) (<= n 1000))
  (:ensures (= result (* 2 n)))
  (+ (count n) (count n)))
```

A bound on an argument in `:requires` is often what rules out overflow.
Facts about `fold` and `filter` are limited: recursion with a contract often
proves more.

A vector grows in place only when nothing else holds it. `(Order.with o :tags
(cons t (Order.tags o)))` copies all tags, because `o` still holds them. Read
the fields first, each once, and make a new record:

```lisp
(record Order [id : i64 tags : (Vec Str)])

(defn tag [o : Order t : Str] -> Order
  (:effects [])
  (:ensures (= (Order.id result) (Order.id o)) (= (Order.tags result) (cons t (Order.tags o))))
  (let [id (Order.id o) tags (Order.tags o)] (Order :id id :tags (cons t tags))))
```

## Reading the judgment

- `(conform :status failed ... :issues ((issue :kind K :fn F :clause
  (ensures 0) :file impl :at (line L col C) ...)))`: `:clause` counts from
  0, and `:file` says which file `:at` is in. A counterexample gives values
  for which the proof fails. It may be impossible in a real run when a
  contract is too weak to rule it out; then strengthen that contract.
- Exit code 3 and `:status over-budget`: the proofs passed, but the harness
  was too slow. Look at how much each call copies and at what could run in
  parallel.
- Exit code 4 is about the load on the machine, not your program.
