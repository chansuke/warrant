# Feature map

The names of Warrant's features and where each one lives. Use these names in
commits and pull requests. `docs/architecture.md` describes each module.

| Feature | Command or flag | Code | Tests and models |
|---|---|---|---|
| Canonical syntax | every command reads `.wrt` | `sexp.rs` | `tests/properties.rs`, `sexp.rs` |
| Wisp view | `fmt`, reading `.wisp` | `wisp.rs` | `tests/m0.rs`, `tests/properties.rs` |
| Lowering and name resolution | `check`, `run`, `bench` (builtin names are reserved, D41) | `ast.rs` | `ast.rs`, `tests/cli.rs` |
| Records | `(record Name [field : T ...])` in every command (D53, D54) | `ast.rs` (`TypeDef`), `types.rs`, `smt.rs` (`record_decl`), `vc.rs`, `value.rs` (`Data`) | `tests/records.rs`, `tests/encoding.rs`, `tests/bypass.rs`, `vc.rs` |
| `perm?` beyond i64 | `perm?` on vectors of any type without vectors or functions (M4-4) | `types.rs` (`is_countable`), `smt.rs` (`counts_decl`), `vc.rs` (`is_perm`), `rt.rs` (`order`) | `vc.rs`, `types.rs`, `tests/soundness.rs`, `tests/records.rs`, `tests/encoding.rs` |
| Enums and `match` | `(enum Name (Ctor [field : T ...]) ...)` and `(match E ARM ...)` in every command (D55, D61) | `ast.rs` (`TypeDef`, `match_`), `types.rs`, `smt.rs` (`record_decl`, `is_ctor`), `vc.rs` (`match_`), `solver.rs` (`render`), `ir.rs`, `rt.rs` | `tests/records.rs`, `tests/encoding.rs`, `tests/soundness.rs`, `tests/bypass.rs`, `vc.rs`, `ast.rs` |
| Type checking | `check`, `run`, `bench` (`--no-typecheck` skips) | `types.rs` | `types.rs`, `tests/cli.rs` |
| Effect checking | `check`, `run`, `bench` | `effects.rs`, and at run time `rt.rs` | `effects.rs`, `tests/m0.rs` |
| Contract proofs | `check` | `vc.rs`, `smt.rs`, `solver.rs`, `verify.rs` | `vc.rs`, `tests/soundness.rs`, `tests/encoding.rs` |
| Termination proofs | `check` (`:decreases`, D36) | `vc.rs` (`recursive_sites`, `VcKind::Decreases`), `verify::termination`, `ast::CallGraph` | `tests/cli.rs`, `vc.rs` |
| Parallel discharge | `--jobs` | `verify::discharge` | `formal/tla/Discharge.tla` |
| Proof cache | `--no-cache`, `--cache-dir` | `cache.rs` | `cache.rs`, `tests/cli.rs`, `formal/tla/MCProofCache.tla` |
| Contract erasure | `--contracts auto\|runtime\|off` | `verify::levels`, `contracts::Checks`, `ir.rs` | `verify.rs`, `formal/lean` (`erasure_sound`) |
| IR runtime | `run`, `bench` | `ir.rs`, `rt.rs`, `value.rs` | `tests/runtime_diff.rs`, `tests/copies.rs` |
| Fork-join | `run --threads`, `bench --threads`, `bench --scaling` | `ir::forks`, `rt::Interp::fork_args`, `rt::Pool` | `tests/runtime_diff.rs`, `tests/cli.rs` |
| Profiler report | `run --report` | `profile.rs` | `tests/cli.rs`, `tests/runtime_diff.rs` |
| Budgets | `bench` (exit 3; with `--scaling`, the median of the most threads) | `main.rs` (`bench`), `ast.rs` (`:budget`) | `tests/cli.rs` |
| Spec files | `check X.spec.wrt` | `spec.rs`, `ast::lower_spec`, `vc::vacuity` | `spec.rs`, `tests/cli.rs` |
| Conformance | `conform SPEC IMPL` (exit 0, 1, 2, 3 or 4) | `conform.rs`, `main.rs` (`conform`) | `conform.rs`, `tests/cli.rs` |
| Wrong implementations | `reject SPEC BAD` (exit 0, 1 or 2, D52) | `conform::wrong`, `main.rs` (`reject`), `examples/*.bad/` | `tests/reject.rs` |
| Agent loop | `scripts/agent-loop SPEC` (exit 0, 1, 2, 4 or 101) | `scripts/agent-loop`, `docs/agent-guide.md` | `tests/agent_loop.rs` |
| Merge judge | `scripts/judge-impls` and `scripts/check-scope` (exit 0, 1 or 2), the required `judge` and `scope` checks (D46) | `scripts/judge-impls`, `scripts/check-scope`, `.github/workflows/ci.yml` (`judge`), `.github/workflows/scope.yml` | `tests/judge_impls.rs`, `tests/check_scope.rs` |
| Spec diff | `spec-diff` (also of spec files, D51) | `specdiff.rs` | `specdiff.rs`, `tests/cli.rs` |
| Errors and exit codes | every command | `diag.rs` (`ErrorKind`), `main.rs` | `tests/cli.rs` |
