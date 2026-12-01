# Lab Notebook: matrix multiplication, small ranks

## 2026-12-01: verifier + Strassen (Lean v4.19.0, no Mathlib)

### What was built
- `SchneewolfMath/MatMul.lean`:
  - schemes as `List Term`, where each term has `U V W : List (List Int)` (row-major);
  - matrices as `Fin r → Fin c → Int`;
  - `finSum` by structural recursion on `n` (`finSum (n+1) f = finSum n (f ∘ castSucc) + f (last n)`);
  - `checkBrent` is a 6-fold `allBelow` loop (structural recursion on a Nat bound) around `brentSum ts i k k' j i' j' == brentRhs …`, plus a shape check.
- Proof of `checkBrent_sound`:
  1. `runScheme_expand` (no hypothesis): C[i'][j'] = Σ_{i,k,k',j} A[i][k]·B[k'][j]·T(i,k,k',j,i',j'). This is the product of two double sums expanded into a quadruple sum (`prod_expand`), then the term sum is pushed inside four `finSum`s (`sumList_sum4`). The pointwise reshuffle W·((U·A)·(V·B)) = (A·B)·(U·V·W) is closed by `simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]`.
  2. `matMul_expand`: the same quadruple sum with T replaced by the Kronecker delta. It collapses with `finSum_ite_out` (pull an index-free `if` out of a sum) and `finSum_ite_eq` (delta collapse).
  3. Soundness: the checker gives T = δ pointwise, and the two expansions agree.
- `checkBrentMod_sound` reuses the same two expansions: error = Σ A·B·(T − δ), and q divides each term.
- The theorems use only `propext` and `Quot.sound` (not even `Classical.choice`).

### Surprises / pitfalls
- **The gate rejected compiler auxiliaries.** The first version used `deriving Repr` and `List.map` inside `runScheme`/`brentSum`. The compiler then generated `_spec` constants (e.g. `List.mapTR.loop._at…runScheme._spec_1`) that are `axiomInfo` in the environment, and `verify_lean.sh`'s kernel check flagged them as "custom axioms". They are not logical axioms, and no theorem depends on them. Fix: no `deriving`, and a hand-written structural `sumList l f` instead of `listSum (l.map f)`. **Generated scheme files should avoid `deriving` and `List.map` etc. at top level for the same reason.**
- **`decide` vs `decide +kernel`.** Plain `decide` first evaluates the instance in the elaborator (`whnf` with heartbeats). On Strassen² (⟨4,4,4⟩ rank 49, 4096 equations × 49 terms) it hit `maxHeartbeats 200000` after about 10 s. `decide +kernel` skips that and lets the kernel do it: 39 s with `List.map` and 27 s after the `sumList` refactor, with `#print axioms` → "does not depend on any axioms". ⟨2,2,2⟩ is instant either way.
- Strassen² was generated in a scratch file by Kronecker product (U[2a+b][2c+d] = U_s[a][c]·U_t[b][d], and likewise for V, W). It is not committed; it was a scaling test only.
- `Fin.castSucc_lt_last … |>.ne` fails without Mathlib (no `LT.lt.ne`); use `Fin.ne_of_lt`.

### Dead ends
- None so far. Generalising soundness from Int to a self-defined commutative-ring class was skipped (optional per the task). The proof only uses ring lemmas, so it should port mechanically. The cost is a cast Int → R for the coefficients.

## 2026-12-01: phase 2, flip-graph search (Python 3.10.12, stdlib only; 24-core box)

### What was built
- `scripts/flipgraph.py`: an F₂ search with bitmask factors (U bit i·m+k, V bit k·p+j, W bit i·p+j, same index convention as Lean).
  - **Flip** ([KM] Def. 4): pick a random term t and position, then a random partner s sharing that factor (rejection sampling, so the choice is *not* uniform over flips). Apply t.y += s.y and s.z += t.z.
  - **Reduction** ([KM] Def. 2 / Prop. 3), in the general form: terms sharing one factor whose factors in a second position are linearly dependent over F₂. After every flip this is checked only on the groups that flip touched. Terms with a zero factor are dropped.
  - **Walk and pool:** [KM] Alg. 1 (path limit L, `--path-limit`) and Alg. 2 (`--pool`; every run here used s = 1).
  - **Plus transitions:** [AIH] Def. 4.1, after `--plus-after` flips without a reduction, at most one level above the walk's starting rank.
  - **Not implemented:** Alg. 1 line 4 (looking one flip ahead for a reducible neighbour).
- **Correction to the task brief.** Plus transitions are **not** in [KM]. [KM] Sec. 3 only mentions "splits" ("We have not introduced any edges leading to higher levels"), and Sec. 6 Question 3 leaves upward edges open. They come from Arai–Ichikawa–Hukushima, arXiv:2312.16960. (My first guess at that arXiv id, 2312.17016, was wrong; it is an unrelated paper.)
- **Invariant.** The full tensor Σ u⊗v⊗w is computed as one Python int (729 bits for ⟨3,3,3⟩) and compared with the matmul tensor. The comparison tensor is built from the Brent right-hand side, not from the standard scheme. It is checked every 10⁴ flips, at each new level and at the end, plus once with the independent list checker `scheme_io.brent_failures`.
  - The selftest checks every step of 3,000 ⟨3,3,3⟩ flips and 6 plus transitions.
  - It also confirms that all 24 single-bit corruptions of the standard ⟨2,2,2⟩ scheme are rejected.
  - A check costs well under 1 ms, so it stays on.
- **Throughput:** roughly 1–2·10⁵ flips/s per process (⟨3,3,3⟩: 102,821 flips in 0.51 s on an idle machine). That is slower than [KM]'s C code (10⁸ flips "within minutes"), but enough for these formats.
- `scripts/lift.py`: Hensel lifting ([KM] Sec. 5), **restricted to the support**, so zeros stay 0.
  - Writing x = x_s + 2^s δ, each step solves J(x₀)δ ≡ c (mod 2) with the *same* F₂ Jacobian. It is eliminated once, with combinations tracked, and then lifts to 2^32 with free variables set to 0.
  - It then tries the symmetric residue or rational reconstruction and does an exact check over Z.
  - If the Z₂→Z₄ system is inconsistent, it also solves that system with *all* entries as unknowns, as a diagnostic.
  - Fallback is a ±1 sign search on the Z₄ solution space, with per-term gauge fixed and annealing over nullspace vectors. It was **never needed**. Whenever the Z₄ step was solvable, Hensel with free variables 0 went straight to an exact {−1,0,1} scheme. With `--sign-only` the sign search also succeeds at once (0 moves) on all the liftable schemes tried. So the annealing loop itself is essentially unexercised.
- `scripts/to_lean.py` writes README-format files into `SchneewolfMath/MatMulSchemes/`. There is no `deriving` and no `List.map`. Provenance (JSON path, sha256, seed, flips, git commit) goes in the docstring.
- `scripts/reproduce.sh` regenerates every committed run and Lean file (18 s). `scripts/batch.sh` and `scripts/run_334_batch.sh` run seed surveys.

### Runs (committed receipts in `runs/`)
| Format | Target | Seed | Plus-after | Flips | Time | Lift |
|---|---|---|---|---|---|---|
| ⟨2,2,2⟩ | 7 | 1 | 0 | 283 | 0.003 s | Hensel ✓ |
| ⟨2,2,3⟩ | 11 | 1 | 0 | 3,010 | 0.02 s | Hensel ✓ |
| ⟨2,3,3⟩ | 15 | 1 | 0 | 64,990 | 0.4–0.7 s | Hensel ✓ |
| ⟨3,3,3⟩ | 23 | 1 | 0 | 102,821 | 0.5–1.1 s | **fails**: Z₂→Z₄ inconsistent on this support; a Z₄ lift exists only with a different support (not pursued). Exported as F₂ |
| ⟨3,3,3⟩ | 23 | 3 | 0 | 57,728 | 0.3–0.6 s | Hensel ✓ |
| ⟨2,3,4⟩ | 20 | 1 | 5000 | 770,662 | 4–7 s | Hensel ✓ |
| ⟨3,3,4⟩ | 29 | 27 | 5000 | 699,427 | 6–8 s | Hensel ✓ |

Times vary with machine load (batches were running concurrently). Rank history per run (the step at which each level was reached) is in each JSON's `meta.history`.

### Seed surveys
- **⟨3,3,3⟩ → 23, seeds 1–48** (`scripts/batch.sh 3 3 3 23 0 48 300 4 runs/survey333`, detached; `runs/survey333.log`, 313 s wall, finished normally):
  - **46/48 reach 23.** The median is 50,043 flips (0.53 s) and the maximum among successes is 279,234 flips (3.2 s).
  - Seeds 25 and 37 were stuck at **24** for the full 300 s (about 3·10⁷ flips). This matches [KM] Sec. 4: "with walks limited to 10⁷, more than 95% reach 23".
  - **10/46 lift to Z** with the same support (seeds 3, 4, 8, 15, 18, 23, 29, 30, 33, 35). All 36 failures break at Z₂→Z₄, and every one of them has a Z₄ lift once the support may change.
  - The log's `rc=123` is xargs reporting that children exited with code 2 (unreached target or failed lift). It is not a crash.
- **⟨3,3,4⟩ → 29, seeds 1–48, plus-after 5000** (`scripts/run_334_batch.sh`, detached; `runs/batch334/batch.log`). This batch was **killed** by the agent at 10:11 (about 20 min after its 09:51 start), at the end of the session, to stop runaway jobs:
  - Seeds 44, 46 and 47 were still inside their 900 s window, so they have no result.
  - Of the 45 seeds that finished, **29 reached 29** and 16 ended at 30 after 900 s (about 1.0–1.2·10⁸ flips each).
  - For the successes, the median is 2,668,051 flips (31 s). The range is 90,368 flips (1 s) to 1.05·10⁸ flips (900 s, just inside the limit).
  - **7/29 lift to Z** (seeds 10, 27, 32, 36, 37, 39, 43). All 22 failures break at Z₂→Z₄. Of those, 16 have a Z₄ lift once the support may change, and **6 have no Z₄ lift at all**, so they are only valid in characteristic 2, at least without changing the scheme.
  - Seed 27 is the committed one.
  - Per-seed JSON and logs for both surveys are git-ignored (`runs/.gitignore`); only the summary logs are committed.

- **Probes, 90 s per seed, seeds 1–6** (`/tmp`, not committed). These show the effect of plus transitions:
  - ⟨2,3,4⟩→20: 4/6 without them, 6/6 with L = 5000.
  - ⟨3,3,4⟩→29: 0/6 without (stuck at 30–31), 2/6 with them (seeds 3 and 4, in 25 s and 3.6 s).
  - This is consistent with [AIH] Sec. 6.1. The sample is tiny.

### Lean (v4.19.0)
- Per-file `lake env lean` wall time, with 20 search processes running: ⟨2,2,2⟩ 0.45 s, ⟨2,2,3⟩ 0.75 s, ⟨2,3,3⟩ 1.4 s, ⟨2,3,4⟩ 3.1 s, ⟨3,3,3⟩ Int 4.0 s, ⟨3,3,3⟩ F₂ 4.2 s, ⟨3,3,4⟩ 8.4 s. So the generated ⟨3,3,3⟩ proof is **not** slow: 729 equations × 23 terms, against 27 s for Strassen² (4096 × 49).
- `./scripts/verify_lean.sh` on an idle machine: **6.9 s** wall with all seven scheme modules rebuilt from scratch, and 1.6 s fully cached. With the 20-process batch running it took 11.8 s. Idle per-file `lake env lean` times: ⟨3,3,3⟩ Int 2.4 s, ⟨3,3,3⟩ F₂ 2.5 s, ⟨3,3,4⟩ 5.0 s.
- Negative controls (scratch file, not committed):
  - One sign flipped in the ⟨3,3,3⟩ Int scheme → `checkBrent = false`, yet `checkBrentMod 2 = true`.
  - `checkBrent scheme_3x3x3_r23_f2 = false`.
  - `#print axioms` on the `_correct` theorems → `[propext, Quot.sound]`.

### Surprises / pitfalls
- Most rank-23 ⟨3,3,3⟩ F₂ schemes do **not** lift with the same support: 10 of 46 do. Every failure is already at Z₂→Z₄, and every failing ⟨3,3,3⟩ scheme *does* have a Z₄ lift once zero entries may become 2 mod 4. For ⟨3,3,4⟩, 7 of 29 lift, and 6 of the failures have no Z₄ lift of any support. Allowing support changes (full Hensel + rational reconstruction) is the obvious next step; it was not done.
- Running the lifting step on the *same* support is what makes "free variables = 0" work. Without it, gauge freedom (scale U by 3 and V by 1/3, both 2-adic units) makes the reconstructed coefficients arbitrary.
- `flipgraph.py` restarts reuse one RNG stream, so results depend on `--seed` and on all parameters, including `--max-steps`, but not on `--time-limit` unless that limit is actually hit.

### Dead ends
- None yet. ⟨4,4,4⟩ and above were not attempted.

## 2026-12-01: native engines, neutral benchmark, ⟨4,4,4⟩ rank 47 over F₂

### Dual attempt
- Two independent native C engines were written for the same brief:
  - **Claude engine**, branch `engine-claude`, merged to main as commit 0741e0c: `engine/` (`fg`).
  - **Codex engine**, branch `engine-codex` (commits 82ddadd, 253582b). **Not merged**; the branch is kept for reference.
- Vera ran a neutral benchmark on 2026-12-01. The harness is `~/Projects/fg-bench/bench.sh`, which is **not in this repo**. Each engine ran at its own defaults, with ≤ 8 parallel processes and the same seeds and time limits.
- All 76 output schemes (both engines, all three formats, including runs that missed the target) were re-checked by an independent naive mod-2 Brent checker: **0 failures**.

| Format → target | Claude engine (merged) | Codex engine |
|---|---|---|
| ⟨3,3,3⟩→23, seeds 1–20, 30 s | 20/20, median 0.0075 s | 20/20, median 0.0072 s |
| ⟨3,3,4⟩→29, seeds 1–10, 60 s | 10/10, median 0.144 s | 8/10 (2 stuck at 30), median 1.20 s |
| ⟨4,4,4⟩→47, seeds 1–8, 120 s | 4/8 reached 47 (others 49), median 24.7 s | 0/8 (best 49; others 51–52) |
| throughput | ~13–18 M flips/s | ~12.5–13 M flips/s |

- **Verdict.** The search strategy decided it, not raw speed (the throughputs are close). The walk often falls into isolated rank-49 Strassen⊗Strassen-like ⟨4,4,4⟩ schemes, where no flip exists. The Claude engine escapes them with plus transitions plus periodic restarts from the standard scheme (defaults `--plus-after 1000 --restart-after 2e7`). In its favour, the Codex engine had cleaner test tooling (ASan/UBSan builds, CLI tests) and was finished in one session.

### ⟨4,4,4⟩ rank 47 over F₂
- `runs/4x4x4_r47_f2.json`, from `fg --format 4 4 4 --target 47 --seed 4 --time-limit 120` (Claude engine, a benchmark run). It took 104,857,931 flips and 8.2 s, with 3 restarts and 504,665 plus transitions. Its `meta.git_commit` is empty.
- This **matches** AlphaTensor's F₂ rank 47 (Fawzi et al. 2022; also [KM] Table 1). It is **not** a new record.
- Lean: `to_lean.py` → `SchneewolfMath/MatMulSchemes/Scheme4x4x4R47F2.lean`. `scheme_4x4x4_r47_f2_correct : ∀ (A B : Matrix 4 4) (i j : Fin 4), 2 ∣ runScheme scheme_4x4x4_r47_f2 A B i j - matMul A B i j`, via `checkBrentMod_sound 2` and `decide +kernel`. Axioms `[propext, Quot.sound]`. The full `verify_lean.sh` gate now takes about 30 s (it was 6.9 s with seven modules). This is C3.8.

### Lift: failed, as expected
- `lift.py` on `runs/4x4x4_r47_f2.json` fails with:
  - "no lift with this support beyond Z/2^1";
  - "hensel_any_support_Z4: none", i.e. no Z₄ lift even when the support may change;
  - "mod-4 sign system inconsistent".
- This is consistent with 47 being a characteristic-2 phenomenon: the best known ⟨4,4,4⟩ rank in characteristic 0 is 48. It does not prove that no integer rank-47 scheme exists, only that this one does not lift.
- No failure receipt was committed: `lift.py` did not write a `*.failed.json` into `runs/` for this scheme.

## 2026-12-01: wider survey, restart ablation, hybrid engine, record-minus-one hunt

All facts in this entry were verified and supplied by Vera. The working directories `~/Projects/fg-hunt`, `~/Projects/fg-exp` and `~/Projects/fg-hunt2` are **not in this repo**.

### Survey of the main-branch engine (16:25–18:00 UTC)
- Engine: the main-branch "Claude" engine, `engine/fg.c` at commit `2260d72`. 19 formats with dimensions 2..5, 12 seeds × 300 s each, target = record − 1, starting from the naive scheme. Full details in `~/Projects/fg-hunt/SUMMARY.md`.
- Reached the record in **13/19** formats: 2x2x3 = 11, 2x2x4 = 14, 2x2x5 = 18, 2x3x3 = 15, 2x3x4 = 20, 2x3x5 = 25, 2x4x4 = 26, 3x3x3 = 23, 3x3x4 = 29, 3x3x5 = 36, 3x4x4 = 38, 3x4x5 = 47 (3/12 seeds), 4x4x4 = 47 over F₂ (9/12 seeds).
- Fell short on 6: 2x4x5 (33 vs 32), 4x4x5 (62 vs 61), 2x5x5 (47 vs 40), 3x5x5 (73 vs 58), 4x5x5 (96 vs 76), 5x5x5 (117 vs 93).
- Nothing went below a record. The independent mod-2 checker (vcheck) found 0 failures.

### Restart hypothesis refuted (`~/Projects/fg-exp`)
- 3 seeds × 120 s. For the Claude engine, changing `--restart-after` (2e7 / 2e8 / 0), or using `--plus-max 1000` (with or without `--plus-after 5000`), did not fix the plateaus: 2x5x5 stayed at 48–50 and 3x5x5 at 73–75.
- The Codex engine reached 2x5x5 = 40 on 3/3 seeds and 3x5x5 = 65 on 3/3 seeds.
- The cause of the Claude engine's dimension-5 plateau is **undiagnosed**.
- **Lesson:** the first engine race (the entry above) was benchmarked on too narrow a set of formats (⟨3,3,3⟩, ⟨3,3,4⟩, ⟨4,4,4⟩).

### Hybrid engine (branch `engine-hybrid`, commits c9e4b77 and 4ac3b08, by Codex)
- Codex base + restarts + validated `--init` + dead-end recovery + `combine.py`. See `engine/README.md`.
- 2x5x5 → 40 on 2/3 seeds (60 s).
- The grafted restarts did **not** recover 4x4x4 → 47: 0/4 at 120 s, all ending at 49.
- So we keep a **portfolio**: the old Claude engine (main@2260d72, `engine/fg.c` before this branch) for ⟨4,4,4⟩, and the hybrid for dimension-5 formats. `engine/README.md` says how to get the old engine.

### Catalogue import (`import_fmm.py`, commit 4a3db3e)
- As recorded in `engine/README.md`. 2x4x5:32 (AlphaEvolve) needs ±1/2 coefficients and 4x4x4:48 needs 1/2, 1/4, 1/8, so neither reduces mod 2. The others (2x5x5:40, 3x4x5:47, 3x5x5:58, 4x4x5:61, 4x5x5:76, 5x5x5:93, and 3x3x3:23 with l = 1) load as F₂ starts.

### Record-minus-one hunt (`~/Projects/fg-hunt2`, 18:42–19:42 UTC) → C4
- Hybrid engine (this branch, built at 4a3db3e), starting from the catalogue record via `--init`, target = record − 1.
- Formats: 2x5x5 (40), 3x4x5 (47), 3x5x5 (58), 4x4x5 (61), 4x5x5 (76), 5x5x5 (93). 4 seeds each: seeds 1–2 with `--restart-after 0`, seeds 3–4 with `--restart-after 2e8`. 1800 s per run; median ~20–27 billion flips per run.
- **No run went below the record: all 24 ended exactly at the record rank.** vcheck: 0 failures.
- Interpretation: evidence (**not proof**) that these records are local minima for flip-graph walks over F₂ at this budget. It is **not** evidence of optimality. Recorded as C4 (`tested`).

## Current frontier / next
- Lifting with changed support (zeros allowed to become even), to rescue the ~80% of ⟨3,3,3⟩ rank-23 schemes that fail on the same support.
- ⟨4,4,4⟩ ≤ 47 over F₂: **done** (see the entry above). Open: ⟨4,4,4⟩ at rank 48 with an integer or rational lift, and anything below 47 over F₂ (that would be a new record; not claimed).
- Below the dimension-5 records over F₂: 24 record-minus-one walks from the catalogue records found nothing (C4). Untried: longer runs, other starting schemes (not the record), and larger plus/restart budgets.
- Diagnose the Claude engine's dimension-5 plateau (undiagnosed; restarts and plus-max ruled out).
- Performance, if ⟨5,5,5⟩-sized certificates are wanted: `coeff` is O(index) list lookup. A flattened coefficient list, or precomputing per-term rows, could cut kernel time. Not needed yet.
