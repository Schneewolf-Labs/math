# Phase 1 experiment log

## PHP milestone — 2026-12-07

Built `Cnf.lean`, the structurally recursive RUP checker, and its soundness
theorem before generating PHP(4,3). CaDiCaL 2.1.3 (`--lrat --no-binary`) returned
20 (UNSAT) and emitted 15 RUP additions, 0 deletions, 347 bytes. No RAT steps.
The input has 12 variables and 22 clauses. The final addition is empty.

The decisive experiment succeeded with `decide +kernel`, using default Lean
heartbeat and recursion-depth settings. Direct re-elaboration, with imports
already built, was timed by GNU time; this includes Lean startup and import
loading, not just the checker reduction. See `receipts/php43.time` for raw data.
The final recorded result is **0.18 s wall, 0.13 s user, 278,960 KiB peak RSS**
(about 272 MiB), exit 0, on an AMD Ryzen 9 7900. An initial version using
library list helpers also reduced (0.23 s, 280,352 KiB). An initial progress
update used the command tool's shorter elapsed figure; GNU time is the
authoritative receipt.
No certificate splitting or special proof-computation mechanism was needed.

The checker is deliberately simple: linear clause lookup, linear membership in
the false-literal list, and a retained database. It does not implement RAT,
deletion/compaction, normalization of duplicate literals, or completeness for
all valid LRAT variants. Early conflict can ignore unused remaining hints;
this is sound because a contradiction has already been reached. Exhaustion
without conflict rejects. No scaling beyond the recorded instances is claimed.

Setup observations: a detached process launched inside the command sandbox
was terminated before Lean started; an outside-sandbox retry survived. Lean
4.19's `-M4096` option failed with unknown configuration option `max_memory`,
before elaboration; the successful measurement omits that option. Neither was
a checker reduction failure. The first theorem draft needed an explicit
`phpProof` argument because Lean cannot infer a certificate from its conclusion.

The first CI gate exposed compiler-generated local axioms in specializations
of `List.filterTR.loop` and `List.elem`, despite the theorem dependencies being
standard-only. The repository's stricter declaration census correctly rejected
those helpers. Replacing them with explicit structural `hasLit` and `residual`
functions removed the declarations; the proof and PHP reduction were rerun.

The emitter has five Python regression tests (including malformed/RAT/deleted
references and exact regeneration of the committed Lean data). Seven kernel
examples cover acceptance and rejection independently of the emitter.

W(2,3) work starts only after the PHP milestone passes both gates and is committed.

PHP milestone gates both passed (warm cache), with complete logs in `receipts/`:

```text
CI: checked 49 explicit headline theorems
OK: CI build and headline axiom check passed; ALL sources passed policy scan.
Full: source policy (ALL 779 modules); checked 50 explicit headline theorems
OK: lake build passed with zero sorry/admit and no custom or non-standard axioms.
```

Both new headlines print `[propext, Classical.choice, Quot.sound]`. No
checker timeout or memory limit was reached. The full gate includes the existing
exhaustive BB(4) headline; its runtime is not a measure of the SAT checker.
