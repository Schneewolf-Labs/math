# Lab Notebook — APN permutations

## 2026-12-08 — Phase 0 (Vera): falsification + kernel-feasibility measurement

Machine: 24 cores, 187 GiB RAM. CaDiCaL 2.1.3 at `~/.elan/toolchains/leanprover--lean4---v4.19.0/bin/cadical`, the same binary `sat-kernel-verify` uses.

### Normalizations: exact justifications, each to be proved in Lean

DDT_F[a][b] = #{x : F(x⊕a) ⊕ F(x) = b}. All the facts below are elementary.

- **(N-trans) output translation.** G = F ⊕ c. Then G(x⊕a) ⊕ G(x) = F(x⊕a) ⊕ F(x), so DDT_G = DDT_F. G is a bijection iff F is. → **L1: F(0) = 0.** Take c = F(0).
- **(N-lin) output linear bijection.** G = L∘F with L ∈ GL(n,2). Since L(u) ⊕ L(v) = L(u⊕v), DDT_G[a][L b] = DDT_F[a][b]. The rows are permuted, so the maximum is unchanged. G is a bijection iff F is. Also G(0) = L(0) = 0, so L1 is preserved.
- **(N-indep) for L2.** Let F be a bijection with F(0) = 0 and DU(F) ≤ 2. Then F(1), F(2), F(3) are linearly independent:
  - F(1) ≠ 0 = F(0), by injectivity.
  - F(2) ∉ {0, F(1)}, by injectivity.
  - F(3) ∉ {0, F(1), F(2)}, by injectivity.
  - F(3) ≠ F(1) ⊕ F(2), because otherwise the pairs {0,3} and {1,2} both have input difference 3 and output difference F(3). Then DDT[3][F(3)] ≥ 4, contradicting DU ≤ 2. **This step uses APN, so L2 is not valid for the DU ≤ 4 sanity search.** That search uses L2b instead.

  GL(4,2) acts transitively on ordered linearly independent triples. Extend the triple by any 4th basis vector and take the inverse of the change-of-basis matrix. So some L maps F(1), F(2), F(3) to 1, 2, 4. → **L2: F(0)=0, F(1)=1, F(2)=2, F(3)=4.**
- **L2b: F(0)=0, F(1)=1, F(2)=2.** Same argument with only the pair F(1), F(2). No APN needed.
- **(N-4th) L2+.** After L2, the L's that fix 1, 2, 4 still let us send any vector outside span{1,2,4} = {0..7} to 8. Case 1: F(4) ∉ {0..7}; normalize F(4) = 8. Case 2: F(4) ∈ {0..7} \ {0,1,2,4} = {3,5,6,7}. → **L2+: L2 and F(4) ∈ {3,5,6,7,8}.** In Lean: an explicit matrix in each case, or the general "extend a basis" lemma.
- **L3 (input side, F∘A): see the follow-up section below.** Superseded: L3 and L4 are now defined and used.

### Route B (backtracking): results

Algorithm (`scripts/dim4_backtrack.py`; the C port `dim4_backtrack.c` runs the identical search):
- Assign F(0), F(1), … in order.
- Assigning F(k) = v adds, for each j < k, the unordered pair {j,k}: difference a = j⊕k, output difference F(j)⊕v. Each pair contributes 2 to DDT[a][b].
- Prune if v is already used, or if the pair count for (a,b) would exceed bound/2.
- Node = accepted partial assignment, with the root counted.

The C and Python ports give identical node counts and per-depth profiles at L2+ and L2. The Python checks run in `verify.py` for n=3 L0 and n=4 L2+.

| Level | DU bound | Nodes | Solutions | Time | Notes |
|---|---|---:|---:|---:|---|
| L0 | 2 | **54,322,857,393** | 0 | 16 × ~330–345 s in parallel | run as 16 subtrees F(0)=c, c = 0..15. Each subtree: 3,395,178,587 nodes, 0 sol. Total = 1 + 16·3,395,178,587. Monolithic run killed at 20 min cap (827 s user, incomplete). Logs `logs/dim4_bt_L0_du2_F0_*.log` |
| L1 | 2 | **3,395,178,587** | 0 | 326.6 s (C) | `logs/dim4_bt_L1_du2.log` |
| L2b | 2 | **16,167,520** | 0 | 1.03 s (C) | Python hit its 25 s cap |
| L2 | 2 | **1,347,297** | 0 | 0.087 s (C), 4.8 s (Py) | |
| L2+ | 2 | **602,777** | 0 | 0.039 s (C), 2.2 s (Py) | ~9.6M candidate tests + ~12.0M DDT-cell lookups |
| L0/L1/L2b | 4 | — | ≥1 (stopped at 1) | < 1 ms | first hit `0123467859cfbead` (DU=4 perm) |
| n=3 L0 | 2 | 39,377 | 10,752 | 0.07 s | sanity: APN perms of F_8 exist |

- Every subtree F(0)=c has the same node count as L1. This is expected from (N-trans).
- L1/L2b ≈ 210 = 15·14, the number of (F(1), F(2)) choices. Again expected from (N-lin), since GL acts transitively.
- Per-depth profile at L2+: `[1,1,1,1,1,5,49,358,1696,13568,65232,175376,196992,123624,18816,7056,0]`. **Surprise:** 7,056 partial maps survive to depth 15, so all 15 values fit, but none extends to 16. The obstruction bites at the very last value.
- DU ≤ 4 counts: we did not finish counting. Full enumeration at L2b ran > 60 s and was stopped. Only existence is recorded (sanity PASS).

### Route S (SAT): encoding

Variables:
- x(i,v) ⇔ F(i) = v: 256 variables.
- d(a,p,b) for a = 1..15, p = one of the 8 unordered pairs {x, x⊕a}, b = 0..15: 1,920 variables.
- Total 2,176.

Clauses:
- (P1) every i has some value.
- (P2) every i has at most one value.
- (P3) injectivity, pairwise.
- (D) ¬x(x,v) ∨ ¬x(x⊕a, v⊕b) ∨ d(a,p,b): one-directional definition.
- (A) for each (a,b), at most bound/2 of the 8 d's are true. Naive: every (bound/2+1)-subset is forbidden.
- Symmetry-breaking units as in L1/L2b/L2.

UNSAT soundness: any valid F gives a model with d := the actual pair differences. SAT models are decoded and re-checked with `apn_lib`.

| Instance | Vars | Clauses | Result | Solve wall | LRAT bytes | Additions | Deletions | RAT steps |
|---|---:|---:|---|---:|---:|---:|---:|---:|
| DU≤2, L2 | 2,176 | 41,300 | UNSAT | 10.4–15.5 s | **193,176,420** | 689,288 | 183,239 | **0** |
| DU≤2, L2b | 2,176 | 41,299 | timeout 300 s | — | > 3.49 GB when killed | | | |
| DU≤2, L1 | 2,176 | 41,298 | killed ~5 min | — | > 4.6 GB when killed | | | |
| DU≤2, L0 | | | not run | | | | | |
| DU≤4, L1 | 2,176 | 48,017 | SAT (re-verified DU=4 perm) | 0.016 s | | | | |
| DU≤4, L0 | 2,176 | 48,016 | SAT (re-verified) | 0.021 s | | | | |
| n=3 DU≤2, L0 | 288 | 2,584 | SAT (re-verified APN perm) | 0.002 s | | | | |

- **RAT count = 0** on the L2 certificate, so it fits `checkRup_sound` (RUP-only).
- **Surprise / dead end:** the SAT route is far worse than backtracking. Weakening symmetry breaking from L2 to L2b grows the proof more than 18×, and the solve did not finish. The naive encoding gives CDCL no way to exploit structure.
- Untested ideas: an L2+ split into 5 SAT instances; extra symmetry-breaking predicates; cardinality via sequential counters. The big LRATs were not committed. Regenerate them with `dim4_sat.py`.

### Kernel cost estimate (first pass, L2+; superseded by "Revised kernel cost estimate" below)

Calibration (from repo NOTES):
- **sat-kernel-verify W(3,3):** 821,461-byte LRAT → 132 checking chunks, max 2.29 GiB RSS, 624 s wall for the 268-module build on 4 slots. That is ≈ 6.2 KB of LRAT per ≤3 GiB chunk, ≈ 19 s/chunk-slot.
- **vdW cube leaves:** ~21–29 KB LRAT per leaf, 27–33 s, ≤ 2.93 GiB. This is the optimistic density.
- **graceful-trees n=9:** 240 chunks × 168 certificate rows, 6.7–8.7 s and ≤ 1.68 GiB each. That is ≈ 46 ms of `decide +kernel` per row, where a row is a small all-distinct check over ~9 labels and 8 differences: very roughly 10^2 basic comparisons. So we estimate ~10^3–10^4 basic kernel steps/s, very loose.

**Route S (L2 certificate, 193 MB):**
- At 6.2 KB/chunk: ≈ 31,000 modules × ~19 s ≈ **165 CPU-hours**.
- At 25 KB/chunk: ≈ 7,700 modules × ~30 s ≈ **64 CPU-hours**.
- On top of that, we would have to prove the L1/L2 normalizations anyway. Not recommended.

**Route B (L2+ in-kernel search via `decide +kernel` on a Bool search function):**
- Work ≈ 9.6M candidate tests + 12.0M table lookups ≈ 2.2·10^7 basic steps. Plus the overhead of updating the count table, maybe 2–3×.
- At 10^3–10^4 steps/s: ≈ **1–12 CPU-hours**.
- To bound memory, split by prefix. The 358 depth-7 prefixes at L2+ give ~60k steps per module: ~10–60 s each, so **~360 modules** under 3 GiB. Use ~50 modules if depth-6 prefixes (49) fit.
- A coverage module proves that the prefix list is exactly the set of depth-6 or depth-7 survivors. The search function enumerates them, so this is just another `decide`.
- Wall time on 4 slots: roughly 0.5–3 h. **This is one to two orders of magnitude cheaper than Route S.** It is a far better fit than the 54-billion-node L0 or the 3.4-billion-node L1, which are infeasible for a kernel.

**Recommendation: Route B at L2+, chunked by depth-6/7 prefix.**
- Phase-1 first step: build one chunk and measure the real kernel steps/s before committing to it. The 10^3–10^4 figure is extrapolated from a different workload.
- Lean obligations:
  - (a) Soundness of the search: if `search prefix = false`, then no permutation extending the prefix has DU ≤ 2.
  - (b) N-trans.
  - (c) N-lin, including the existence of a basis-change L.
  - (d) N-indep: F(3) ∉ span{F(1), F(2)} uses DU ≤ 2.
  - (e) N-4th, the F(4) case split.
  - (f) Prefix-coverage.
- A fallback that avoids (c)–(e): L1 only. But that is 3.4·10^9 nodes ≈ 10^11 steps, which is not feasible in the kernel. So the normalization proofs are mandatory.

### Dim-6 provenance (dead end on sourcing)

- The ePrint 2016/539 PDF returned 403.
- sboxU keeps its 6-bit APN functions in a binary `apn6.db`, with no printed table in the source.
- Perrin's website has no table.
- We used the open-butterfly formula instead (see README). Of the 8 values of α, 3 give an APN permutation: α ∈ {2,4,6}, exactly the nonzero trace-0 elements. Variant (R^{-1}_{R_x(y)}(x), R_x(y)) gave DU = 10 for every α. The check certifies the table; the attribution is not verified.

## 2026-12-08 (follow-up) — input-side normalizations L3/L4, SAT at L4, revised cost

### (N-in) Input-side normalizations: exact, Lean-provable justifications

- **(N-in-lin)** For M ∈ GL(4,2), G = F∘M satisfies G(x⊕a) ⊕ G(x) = F(Mx ⊕ Ma) ⊕ F(Mx). As x ranges over everything, so does Mx. Hence DDT_G[a][b] = DDT_F[Ma][b]: the rows are permuted, and DU is preserved. G is a bijection iff F is, and G(0) = F(0).
- **L3: F(0)=0, F(1)=1, F(2)=2, F(3)=4, F(4)=8.** Let F be a bijection with DU ≤ 2.
  1. Apply N-trans to get F(0) = 0.
  2. By N-indep, F(1), F(2), F(3) are independent. Let S = span{F(1), F(2), F(3)}, which has 8 elements.
  3. **Counting lemma:** S contains F(0), …, F(3). The 12 inputs outside {0,1,2,3} have 12 distinct images, and at most 8 − 4 = 4 of them lie in S. So some d (in fact at least 8) has F(d) ∉ S. Necessarily d ∉ span{1,2} = {0,1,2,3}.
  4. Let M be the linear bijection with M(1)=1, M(2)=2, M(4)=d, and M(8)=e for any e ∉ span{1,2,d}. Then F∘M has the values F(1), F(2), F(3) at inputs 1, 2, 3, because M(3) = M(1) ⊕ M(2) = 3. It has the value F(d) at input 4.
  5. The four values F(1), F(2), F(3), F(d) are linearly independent. Let L be the linear bijection sending them to 1, 2, 4, 8. Then G = L∘F∘M satisfies L3, has DU ≤ 2 (by N-lin and N-in-lin), and is a bijection.
- **L4: L3 + F(8) < F(x) for all x ∈ {9,…,15}.** In step 4, e was free among the vectors outside span{1,2,d}. That coset is exactly C = {Mx : 8 ≤ x ≤ 15}, whatever e is, and L does not depend on e.
  - Choose e ∈ C minimizing L(F(e)). G(8) = L(F(e)) is then the minimum of G over {8,…,15}, so F(8) < F(x) for x = 9..15. The inequality is strict by injectivity.
  - In the search this is applied as an equivalent, stronger rule. Positions 9..15 receive exactly the 7 values still unused at depth 8. So "F(8) < all of them" is the same as "F(8) = the least unused value at depth 8".
  - Lean needs only a finite argmin.
- **Lean obligation list (all levels up to L4):**
  - N-trans, N-lin, N-in-lin: DU invariance under output translation, output GL and input GL.
  - N-indep: uses DU ≤ 2.
  - The counting lemma.
  - Existence of M and L from an independent family. This can be done by an explicit basis-completion lemma for (Fin 4 → Bool), or by `decide` over all 20,160 elements of GL(4,2). The `decide` route is likely costly; the lemma route is preferable.
  - Argmin over C.
  - Composition: any APN permutation yields an APN permutation satisfying L4.
- **Non-vacuity check** (`logs/nonvacuity_L4.txt`): with the identical L3/L4 constraints but DU ≤ 4, both backtracking and SAT find solutions. So the constraints alone are satisfiable. Note that L3 is only *justified* for DU ≤ 2.
- Not tried:
  - Further freedom remains: the choice of d among ≥ 8 candidates, the choice of the input 2-flat, and input translation together with the choice of which point plays 0.
  - Inversion F ↦ F^{-1}.

### Route B at all levels (DU ≤ 2, n = 4; all 0 solutions, all complete)

| Level | Normalization | Nodes | Candidate tests | DDT-cell lookups | Time (Py) | Time (C) |
|---|---|---:|---:|---:|---:|---:|
| L0 | none | 54,322,857,393 | — | — | — | 16 × ~340 s parallel |
| L1 | F(0)=0 | 3,395,178,587 | — | — | — | 326.6 s |
| L2b | + F(1)=1, F(2)=2 | 16,167,520 | — | — | > 25 s | 1.03 s |
| L2 | + F(3)=4 | 1,347,297 | 21,556,692 | 26,758,482 | 6.2 s | 0.087 s |
| L2+ | + F(4) ∈ {3,5,6,7,8} | 602,777 | 9,644,361 | 11,992,815 | 2.8 s | 0.039 s |
| **L3** | + F(4)=8 | **106,365** | 1,701,765 | 2,109,387 | 0.49 s | — |
| **L4** | + F(8) = least unused | **15,537** | 244,317 | 306,197 | 0.073 s | — |

Nodes per depth:
- L3: `[1,1,1,1,1,1,9,62,280,2240,10896,29840,35456,22824,3456,1296,0]`
- L4: `[1,1,1,1,1,1,9,62,280,280,1532,4372,5048,3276,496,176,0]`

At every level the obstruction is at the last value. Some partial maps survive to depth 15 (176 at L4), but none completes. Logs: `logs/dim4_bt_{L2,L2+,L3,L4}_du2.json`. `verify.py` now also asserts L4 = 15,537 nodes / 0 solutions (3.0 s total).

### Route S at L3/L4

| Level | Vars | Clauses | Solve | LRAT bytes | Additions | Deletions | RAT |
|---|---:|---:|---:|---:|---:|---:|---:|
| L2 | 2,176 | 41,300 | 10–15 s | 193,176,420 | 689,288 | 183,239 | 0 |
| **L3** | 2,176 | 41,301 | 0.42 s | **8,957,923** | 45,073 | 11,375 | **0** |
| **L4** | 2,176 | 42,141 | 0.095 s | **1,976,505** | 9,826 | 3,310 | **0** |

L4 adds 840 binary clauses ¬x(8,w) ∨ ¬x(x,v), for 9 ≤ x ≤ 15 and v < w. From L2 to L4 the LRAT shrinks **98×**, and it stays RUP-only. Logs: `logs/sat_{L3,L4}_du2.json`. The LRAT files are not committed; regenerate them with `dim4_sat.py --level L4`.

### Revised kernel cost estimate

Calibration:
- **W(3,3):** 821,461 bytes → 132 chunks, at most 2.29 GiB, a 624 s build on 4 slots, ≈ 6.2 KB per chunk, ≈ 19 CPU-s per chunk.
- **vdW cube leaves:** ~25 KB per module, ~30 s, ≤ 2.93 GiB. This is the optimistic density.
- **Schur S(4):** 755 MB → ~10^5 modules, judged infeasible.
- **graceful n=9:** ≈ 46 ms of `decide +kernel` per certificate row of ~10^2 basic comparisons, so ~10^3–10^4 basic steps/s. This is a loose extrapolation from a different workload.

| Route / level | Certificate or work | Modules (≤ 3 GiB) | Kernel CPU | Wall, 4 slots | Verdict |
|---|---|---:|---:|---:|---|
| SAT L2 | 193 MB LRAT | 7,700–31,000 | 64–165 h | 16–41 h | infeasible in practice (1/4 of S(4)) |
| SAT L3 | 8.96 MB | 360–1,450 | 3–7.6 h | 0.8–2 h | feasible, heavy |
| **SAT L4** | **1.98 MB** | **80–320** | **0.7–1.7 h** | **~10–25 min** | **feasible: 2.4× W(3,3), which is already done** |
| BT L2 | 4.8·10^7 basic steps | — | 1.3–13 h | | marginal |
| BT L4 | 5.5·10^5 basic steps | 1–a few | ~1–10 min | | feasible if throughput holds |
| BT L1 / L0 | ~10^11 / ~10^12 steps | | years | | infeasible |

- The question "what reduction would be needed?" is now answered. Relative to L2, the SAT route needed roughly 100× to reach the W(3,3) scale, and L4 delivers 98×. Relative to L1, a kernel backtracker needed about 10^5×, and L4 delivers 2.2·10^5× in nodes.
- **Recommendation: SAT route at L4.**
  - It reuses the proven pipeline as-is: `lrat_to_lean.py`, `chunk_w33.py`-style checkpoint chunking and `checkRup_sound`. The certificate has 0 RAT steps, and its cost is directly calibrated by W(3,3).
  - New Lean work:
    - (a) Encoding lemma: a bijection with DU ≤ 2 satisfying L4 gives a model of the CNF. This is one direction, d := the actual pair differences.
    - (b) The normalization chain above.
  - Route B at L4 is even cheaper in kernel time, but it needs a new soundness proof for a fuel-recursive search, and its throughput is unmeasured. Keep it as the fallback, or as a second, independent proof.
  - Phase-1 first step: chunk the L4 LRAT and build 2–3 chunks to replace the estimates with measurements.

## Current Frontier
- Phase 1: Lean, SAT route at L4. Chunk the 1.98 MB LRAT and measure 2–3 chunks. Then prove the encoding lemma and the normalization chain.
- Search the prior work on formal APN results. It was not done this session because the tool was refused.

## Dead Ends & Obstructions
- SAT with the naive encoding at L1/L2b: proofs of multiple GB. Only L2 is tractable, and it gives 193 MB.
- Monolithic L0 backtracking in C: > 20 min. Done instead as 16 parallel subtrees.

## 2026-12-08 — Phase 1 (BT): kernel checker and dimension-6 checkpoint

- Added structural bounded `checkPermOn` and `checkAPN` with soundness proofs
  against the unchanged trusted definitions. The derivative checker caches its
  input/derivative pairs before checking all pairs.
- Proved `apn_perm_dim6` using the exact phase-0 64-entry table and kernel
  reduction. Also proved that the cubing table over F_8 is an APN permutation,
  and that PRESENT is a permutation but not APN (difference 1, inputs 0 and 4).
- First measured `Dim6` build: 33.85 s wall, 5,974,968 KiB peak RSS. This exceeds
  the CI memory budget; keep it out of the root pending smaller computations.
- `#print axioms`: `apn_perm_dim6` and `cube3_perm_apn` use
  `[propext, Quot.sound]`; `present_not_apn` uses `[propext]`.
- Backtracker soundness implementation is in progress; no change to `Defs.lean`
  or `Normal.lean`.

### Dimension-6 memory reduction and backtracker soundness checkpoint

- Splitting the 63 derivative checks into separate theorems in one module took
  30.24 s and 3,222,704 KiB, still slightly above the 3 GiB budget. Splitting
  those checks between `Dim6Rows1` and `Dim6Rows2` resolved this:
  14.53 s / 1,720,240 KiB and 14.23 s / 1,763,684 KiB respectively. The final
  `Dim6` assembly took 0.82 s / 510,120 KiB. It is now included in the root and
  both headline audits.
- `Backtrack.search_sound` proves prefix coverage by induction on fuel.
  Reused values contradict injectivity. Colliding unordered pairs contradict
  the exact trusted `IsAPN` condition. Each occupied DDT bit carries an
  existential witness in the prefix; inserting the new pairs preserves this.
  No claim about correctness of an external solver enters the proof.
- The search uses `F(8) < F(k)` at `k >= 9`, as allowed in the brief. This visits
  33,086 nodes, 529,301 candidate tests, and 587,375 DDT-cell lookups; depth
  counts are `[1,1,1,1,1,1,9,62,280,2240,5448,9998,8864,5354,632,193,0]`.
  These are larger than phase 0's 15,537 nodes because phase 0 forces the least
  unused value already at depth 8. `generate_bt_chunks.py --measure` reproduces
  the cost count.
- A monolithic kernel search was interrupted after roughly three minutes;
  no completed GNU-time RSS measurement was obtained. A timeout-wrapped retry
  also did not report the compiler child's RSS, so its parent-only figure is
  not a valid resource measurement. The search is instead split at F(5), F(6),
  into 62 retained subtrees. Kernel-checked split lemmas preserve coverage of
  all 16 choices at both levels, including the immediately pruned choices.
- Calibration: subtree `(3,5)` took 9.60 s / 2,246,724 KiB; the largest subtree
  by node count, `(11,9)` with 683 nodes, took 13.68 s / 2,962,880 KiB.
  The subsequent complete chunk build used four workers and an enforced
  3 GiB per-process RSS ceiling.
- Another reduction pitfall: proving the concrete root split by bare `rfl`
  eagerly unfolded the search and exhausted the elaborator heartbeat limit.
  `forced_step` instead proves one symbolic step, and five applications reduce
  the fixed prefix before `root_split` exposes the first free level. The
  supplied initial DDT-mask literal is checked by these kernel equalities.
- The full environment census initially rejected two compiler-generated
  `List.mapTR.loop` specialization declarations, one for `checkDerivative`
  and one for `Backtrack.newKeys`. Neither was in any headline theorem's axiom
  dependency set, but the repository correctly rejects declarations as well.
  The mapped checkers/search functions and their callers now use the house
  `noncomputable def` pattern. This suppresses unused executable compiler
  specializations while preserving structural kernel reduction. A focused
  declaration census passes; all dependent proof modules are rebuilt below.

### Completed kernel proof and resource audit

The exact requested headline statements are proved, without modifying either
trusted definition file:

```lean
theorem SchneewolfMath.APN.dim4_core :
    ∀ F : Nat → Nat, IsPermOn 4 F → IsAPN 4 F → L4Normal F → False

theorem SchneewolfMath.APN.apn_perm_dim6 :
    ∃ F : Nat → Nat, IsPermOn 6 F ∧ IsAPN 6 F
```

Additional results are `checkPermOn_sound`, `checkAPN_sound`,
`cube3_perm_apn : IsPermOn 3 (fun x => cube3Table.getD x 0) ∧
IsAPN 3 (fun x => cube3Table.getD x 0)`,
`present_perm : IsPermOn 4 (fun x => presentTable.getD x 0)`, and
`present_not_apn : ¬ IsAPN 4 (fun x => presentTable.getD x 0)`.
The PRESENT violation has `a=1`, `x=0`, `y=4`, derivative value `9`.

- All 62 search leaves and all nine assembly rows compiled successfully.
  The complete Core dependency build took **182.00 s with four workers**.
  Peak per-module RSS was **2,962,592 KiB (2.825 GiB)**, at `Leaf11_9`;
  its measured wall time was 14.08 s. Core assembly itself took 0.30 s /
  413,132 KiB. Both requested modules qualify for ordinary CI and are imported
  by `SchneewolfMath.lean`; both headline lists include them and the sanity
  anchors. No offline exclusion was needed.
- For a cold rebuild, use the existing scheduler so at most two (CI) or four
  compiler processes run at once:

  ```sh
  python3 scripts/build_lean.py --ci --jobs 2 \
    --target SchneewolfMath.APN.Core --target SchneewolfMath.APN.Dim6
  ```

  A direct cold `lake build` can launch all independent leaf modules at once.
- Full measurements for every search module, including source hashes and cache
  status, are in [logs/phase1_bt_build.json](logs/phase1_bt_build.json). That file
  also records full helper rechecks and the dimension-6 module measurements.
  Final helper rechecks: Checker 0.22 s / 403,436 KiB; Backtrack 0.65 s /
  432,616 KiB; BacktrackSplit 0.26 s / 405,528 KiB; Dim6Table 0.19 s /
  396,528 KiB.
- After suppressing the compiler specializations, the final root rebuild
  completed in **201.06 s with four workers**, with an enforced 3 GiB ceiling
  and peak **2,962,756 KiB**. All search leaves and dimension-6 rows were
  recompiled. Final per-module measurements: Core assembly 0.31 s /
  413,156 KiB; Dim6Rows1 15.49 s / 1,719,556 KiB; Dim6Rows2 15.79 s /
  1,762,408 KiB; Dim6 assembly 1.02 s / 509,364 KiB. The `final_rebuild` records
  in the JSON report match the final source hashes.
- Final validation passed: `lake build SchneewolfMath.APN.Core
  SchneewolfMath.APN.Dim6 SchneewolfMath`; source-policy scan of all **1,441**
  modules; and the complete CI environment census and **122-headline** axiom
  audit (327 imported modules). The latter reports no custom declarations and
  no non-standard headline dependencies. `git diff --check` passes, and both
  protected source files are unchanged from the initial checkpoint.
- A final controlled monolithic calibration was stopped by the 3 GiB RSS guard:
  15.98 s wall, GNU-time peak 3,159,496 KiB; the monitor observed 3,161,576 KiB
  before terminating the compiler. This confirms why the tree is split.
- `#print axioms` output is preserved in
  [logs/phase1_bt_axioms.txt](logs/phase1_bt_axioms.txt):

```text
'SchneewolfMath.APN.dim4_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'SchneewolfMath.APN.apn_perm_dim6' depends on axioms: [propext, Quot.sound]
'SchneewolfMath.APN.checkPermOn_sound' depends on axioms: [propext, Quot.sound]
'SchneewolfMath.APN.checkAPN_sound' depends on axioms: [propext, Quot.sound]
'SchneewolfMath.APN.cube3_perm_apn' depends on axioms: [propext, Quot.sound]
'SchneewolfMath.APN.present_perm' depends on axioms: [propext, Quot.sound]
'SchneewolfMath.APN.present_not_apn' depends on axioms: [propext]
```

Both parts of the BT brief are complete. The separate normalization chain from
arbitrary dimension-4 APN permutations to `L4Normal` remains outside this brief;
`dim4_core` makes exactly the requested normal-form claim.

## 2026-12-08 — Vera's independent audit of phase 0

- **Normalizations re-derived by hand:** N-trans, N-lin, N-indep, the L3 counting/basis step, and the L4 coset-argmin step. Two points matter for L4:
  - The input map M fixes span{1,2,4} pointwise and permutes the coset {8..15}.
  - The output map L depends only on the values of F on span{1,2,4}, so the argmin choice leaves it unchanged.
  - Hence H(8) = min H({8..15}), which equals the least value unused by H(0..7). Sound.
- **Independent backtracker** (`/tmp/vera_apn_check.py`, written from scratch without `apn_lib`): L4 at DU ≤ 2 gives **15,537 nodes and 0 solutions**. This matches the agent's count exactly.
- **Dim-6 table:** independently checked to be a permutation of 0..63 with DU = 2. The table is its own certificate, so the reconstructed provenance does not affect correctness.
- **Non-vacuity:** a random search with the L3 prefix and DU ≤ 4 finds `[0,1,2,4,8,15,12,3,5,13,10,9,6,14,7,11]`.
- `verify.py` runs in 3.1 s.
- **Next, phase 1 (Lean):** chunk the L4 LRAT and build 2–3 chunks to turn the cost estimate into a measurement. Then prove the encoding lemma and the normalization chain (N-trans, N-lin, N-indep, basis completion, coset argmin). Backtracking at L4 is the fallback or second proof.

## 2026-12-08: Phase 1 dual attempt, Vera's verdict

- **Route B (Codex, branch `apn-bt`, MERGED):** `dim4_core : ∀ F, IsPermOn 4 F → IsAPN 4 F → L4Normal F → False`. Axioms are `[propext, Classical.choice, Quot.sound]`. Also merged: `apn_perm_dim6` (`[propext, Quot.sound]`) and the non-vacuity guards `cube3_perm_apn` and `present_not_apn`.
  - Audit: the trusted `Defs.lean` and `Normal.lean` are byte-identical to main.
  - `search_sound` is generic induction on fuel. The true F's next value is always a candidate, and it is always permitted: injectivity, `pairKey_ne` via IsAPN, and the L4Normal `F 8 <` bound. Fuel 0 returns `false`.
  - The 71 leaf modules and 9 row modules are composed through the proved `root_split` / `first_split`, with a final `decide +kernel`. The cover is proved, not assumed.
  - An independent scratch run of `#check` and `#print axioms` (fresh `lake env lean`) matches.
  - `--ci` gate is green: 122 headlines checked, 201 s, 2.83 GiB peak.
- **Route S (Claude, branch `apn-sat`, NOT merged, kept for a possible second proof):**
  - Done: the encoding lemma `dim4_core_of_unsat : apnL4Cnf.Unsat → …`, sorry-free.
  - Blocked: the certificate half. **Dead end:** storing W33-style literal checkpoint clause lists. Each 8k-clause list exceeds the 200k elaboration heartbeats (about 4 min per chunk, 1,209 chunks).
  - Computed checkpoints check chunk 0 in 31.6 s but use 4.8 GiB.
  - Lesson: this instance has a large *live* clause database (8,301 used inputs), unlike W(3,3). Kernel backtracking (15,537 nodes) is simply the better fit here.
- **Still missing for the headline `¬ ∃ F, IsPermOn 4 F ∧ IsAPN 4 F`:** the WLOG chain that reduces any APN permutation to L4 normal form. This is phase 2.

## 2026-12-08: Phase 2 (WLOG), Claude, branch `apn-wlog-claude`

- **Headline proved:** `SchneewolfMath.APN.no_apn_perm_dim4 : ¬ ∃ F : Nat → Nat, IsPermOn 4 F ∧ IsAPN 4 F`
  (`Dim4.lean`). Axioms are `[propext, Classical.choice, Quot.sound]`; `Classical.choice` is inherited from `dim4_core`.
- **Modules** (`lake env lean`, `/usr/bin/time -v`, warm cache):
  | module | wall | max RSS |
  |---|---|---|
  | `APN/Transport.lean` (C1, generic n) | 0.3 s | 0.29 GB |
  | `APN/Lin4.lean` (all finite `decide +kernel` checks) | 11.3 s | 2.12 GB |
  | `APN/Dim4.lean` (assembly) | 0.4 s | 0.43 GB |
- **Deviations from the brief:**
  - *No inverse tables (C2/C3).* Linear maps are `lin4 c0 c1 c2 c3 x`, the XOR of the columns selected by the bits of x. Additivity holds for **all** inputs by a generic `testBit_xor` argument, so no `checkHom` is needed. A permutation then needs only a 16-entry trivial-kernel check (`kerTrivB`).
  - The output map is `invOn 4 A`, the generic first-preimage inverse of `A = lin4 u1 u2 u3 w`. It is proved additive and a permutation in `Transport.lean` (`invOn_hom`, `invOn_perm`). So we never compute `outTable`.
  - The completing vector `w` is shown to exist among `{1,2,4,8}` by one Boolean check over all 16³ triples (`checkOut`, structural `List.all`/`any`).
  - Argmin: we prove that a minimiser exists (`exists_min_le`, induction) instead of defining a fold.
  - Surjectivity (C1(d)) is proved by induction on N with a redirect map, not by list subperm.
- **C1 lemmas** (`Transport.lean`, all n): `IsPermOn.xor_const`, `IsAPN.xor_const`, `hom_comp_perm_apn`, `comp_hom_perm_apn`, `IsPermOn.surj`, `invOn_perm`, `invOn_hom`. Axioms are at most `[propext, Quot.sound]`.
- **Not run:** the full `verify_lean.sh --ci`. The worktree's cache lacks unrelated (Graceful) oleans. The source policy scan (`check_lean_sources.py --ci`) passes: 1444 modules, 126 CI headlines.

## 2026-12-08: Phase 2 (WLOG chain), dual attempt, Vera's verdict
- Both agents proved `no_apn_perm_dim4 : ¬ ∃ F, IsPermOn 4 F ∧ IsAPN 4 F`. Both pass `verify_lean.sh --ci`.
- **Merged: Claude (`apn-wlog-claude`).** It has 3 modules (Transport, Lin4, Dim4) and builds in about 12 s, peak 2.1 GB.
  - `lin4_xor`: column maps are additive for every input (`Nat.testBit_xor` + `ac_rfl`).
  - `invOn`: a first-preimage inverse, proved additive and a permutation for every n.
  - `IsPermOn.surj`: pigeonhole by induction on N, with axioms `[propext, Quot.sound]` (no Choice).
- **Not merged: Codex (`apn-wlog-codex`).** It is verified too, but has 73 modules (64 output-certificate blocks), and its `surj` uses Choice. It stays on its branch as an independent second proof.
- Vera's audit:
  - Protected files (Defs, Normal, Core, Backtrack*) are byte-identical.
  - No sorry, native, axiom, or extern.
  - Read all of Lin4 and the Dim4 chain.
  - Independent scratch `#print axioms`: `no_apn_perm_dim4` uses `[propext, Classical.choice, Quot.sound]`. The Choice comes from `dim4_core`; the WLOG chain itself is Choice-free.
- C1 and C2 are now `lean-verified`. Both are known results, and we claim nothing new about n ≥ 8.


## 2026-12-08 — Dim 8 phase 0

**Recommendation: no-go for exhaustive class-22 or class-30 search with this
engine and these reductions on this machine.** This is a feasibility measurement,
not a nonexistence result. No dimension-8 APN permutation was found in the bounded
runs recorded below. No Lean work, push, or merge was performed.

Literature was committed first (`e09c390`); the validated engine and initial
controls were checkpointed next (`e524757`). The local BBL paper is reference
data. Its Table 1 and companion convention determine the controls below. This
phase does not independently update the literature/novelty survey.

### Implementation and reproducibility

[dim8/README.md](dim8/README.md) has build/run commands and the CLI contract.
[apn8_search.c](dim8/scripts/apn8_search.c) handles arbitrary invertible A,B in
2–8 bits, not just A=B, with fixed representative order, orbit-level DFS,
incremental full DDT, deterministic seeds, node/time limits, prefix subtrees,
and Knuth probes. The node count includes the root and each accepted complete
orbit assignment; rejected candidates are counted separately as attempts.
The order is increasing orbit length, then minimum representative, with 0
handled separately. In class 30 this visits the 31 nonzero fixed points first.

Every unordered assigned pair contributes one to a cell indexed by its input
and output XOR. Actual DDT entries are twice these counts. Rejecting a count
above DU/2 and undoing exactly the insertions made since the candidate began
checks all nonzero differences, including pairs within the newly assigned
orbit. We do not use BBL's even-weight-only optimization or the 51-row
commutation optimization; retaining every row keeps validation simple.

Every log includes its actual A and B lookup tables, orbit representatives,
group, seed, prefix, and limits. [manifest.json](dim8/logs/manifest.json),
[manifest_extra.json](dim8/logs/manifest_extra.json), and
[benchmark_manifest.json](dim8/logs/benchmark_manifest.json) record exact jobs
and C source/binary hashes. [provenance.json](dim8/logs/provenance.json) records
the compiler, source hashes, and hardware. [summary.json](dim8/logs/summary.json)
contains unrounded statistics; raw probes are retained as gzip JSONL files.

Long runs used `setsid nohup` with logs and independent short polls. Each batch
has at most eight single-thread workers; even with overlapping measurements
and validation the phase stayed below 20 busy workers. Each individual search
was capped at 900 seconds or less, including the 600-second randomized probe.
The hardware is an AMD Ryzen 9 7900: **12 physical cores / 24 logical CPUs**,
not 24 physical cores. Speed measurements are pinned to one logical CPU,
sequentially, while two bounded searches were still running. The requested
24-worker projection below optimistically assumes linear scaling; it is not
a measured SMT speedup.

### Matrices and soundness of reductions

BBL uses ones on the subdiagonal and the polynomial coefficients in the last
column. Coordinate i is integer bit i; the first direct-sum block uses low bits.
The independent Python verifier reconstructs these columns and checks each
control against them. The relevant polynomial bitmasks (leading bit included)
are:

| n, class | A blocks | B blocks | A cycles including 0 |
|---|---|---|---|
| 6, 1 | 0x4d | 0x7b | 2 fixed, 2 length 31 |
| 6, 2 | 0x6f | 0x7b | 2 fixed, 2 length 31 |
| 6, 3 | 0x71 | 0x7b | 2 fixed, 2 length 31 |
| 6, 5 | 0x7f | same | 1 fixed, 9 length 7 |
| 8, 2 | 0x1d7 | same | 1 fixed, 15 length 17 |
| 8, 4 | 0x175 | 0x1fd | 2 fixed, 2 length 127 |
| 8, 22 | 0x1f, 0x1f | same | 1 fixed, 51 length 5 |
| 8, 30 | 3, 3, 5, 5, 5 | same | 32 fixed, 112 length 2 |

The class-22 polynomial is irreducible of degree 4; its root zeta has order 5.
Thus the two blocks identify V with F16² and A with multiplication by zeta.
Every binary linear map commuting with A commutes with all polynomials in A,
so it is F16-linear. Conversely every F16-linear map commutes with A. Hence
C(A)=GL(2,16), whose order is (256−1)(256−16)=**61,200**. The C engine enumerates
all invertible 2×2 matrices over F2[X]/(0x1f), checking binary invertibility and
commutation. Python independently enumerates the 65,536 candidates by their
nonzero determinants and obtains 61,200 distinct matrices.

The implemented reductions, and no others, are:

1. **Origin.** If F A=B F, then c=F(0) is fixed by B. Replacing F by F+c
   preserves the relation, bijectivity and every difference, and sets F(0)=0.
   This is an affine CCZ equivalence. In class 22 c is already forced to be 0.
   This argument also covers the fixed-point controls and class 30; we do not
   incorrectly assume that class 30 forces F(0)=0.
2. **Output centralizers.** Choose a finite subgroup H of C(B). If L is in H,
   (L F)A=L B F=B(L F). Its DDT is the same up to an output-column permutation;
   its graph is carried to the new graph by (x,y)↦(x,Ly). Thus bijectivity,
   APN/DU and CCZ class are preserved. At each representative, retain only
   minimum output values under the subgroup fixing all previous representative
   values. Commutation with B means that fixing a representative value fixes
   every value in its assigned orbit. The subgroup is updated to the stabilizer
   of the chosen value.
   Every H-orbit of functions has a lexicographically least representative
   tuple, and each prefix of that tuple passes these tests. This is a complete
   coverage argument, not an assumption about typical solutions.

| Level | Class 22 output group | Class 30 output group |
|---|---|---|
| 0 | identity | identity |
| 1 | 15 nonzero F16 scalar maps | <A>, order 2 |
| 2 | GL(2,16), order 61,200 | GL(2,2) on the two identity coordinates, times (C2³ ⋊ S3) on the three swap blocks, order 6×8×6=288 |

The class-30 block group is closed and invertible, and commutes with A:
independent swaps commute with the swaps defining A, and permuting equal
blocks also commutes. It is deliberately **not** claimed to be the full
centralizer. Level 1 is ineffective on the fixed subspace, explaining its
identical sampled tree to level 0. The level-2 group's effective fixed-subspace
action has order 36; its eight internal swaps act trivially there.
For general matrices, level 1 uses powers of B and level 2 uses the distinct
invertible polynomials in B. These form a group (the units of the finite
algebra generated by B). On the n=6 negative controls both groups have order
31; on n=6 class 5 they have orders 7 and 49, respectively.

No input-centralizer, normalizer, or inverse pruning is implemented. For
reference, L F R with L,R in C(A) preserves commutation; conjugation by a
normalizer of <A> does too, since commuting with A is equivalent to commuting
with a generator A^k. These are linear input/output equivalences. Inversion
preserves commutation for a permutation, transposes its DDT, and swaps graph
coordinates, so it also preserves APN and CCZ class. These facts justify
possible future reductions but are not counted as reductions in our timings.

### Validation (completed before interpreting dimension-8 estimates)

[verification.json](dim8/logs/verification.json) records independent full-DDT
checks with `apn_lib`, independent Python reference-tree counts that rebuild
pair dictionaries from scratch, exact prefix partitioning, deterministic seed
replay, node-limit checks, and invalid-prefix rejection. A 3-bit identity-map
reference tree has 4,922 nodes and 1,344 solutions; its seven first-value
subtrees each have 703 nodes. A 4-bit two-order-3-block DU≤4 test has 14,056
nodes / 6,480 solutions without symmetry and 4,686 / 2,160 at levels 1 and 2.
The nontrivial n=6 class-5 level-2 first-value prefixes 1, 11, 13 also
partition the complete tree: 978,042 + 145,763 + 137,068 + 1 = 1,260,874
nodes. This checks both successful extensions and rollback, not just empty controls.
The warning-clean build and AddressSanitizer/UBSan smoke runs passed.
LeakSanitizer was disabled because the host execution uses ptrace, unsupported
by that checker; this is documented in the README.

| Control | Symmetry level(s) | Complete nodes | Solutions | Result |
|---|---|---:|---:|---|
| n=6 class 1 | 0 / 1 / 2 | 64 / 4 / 4 | 0 | complete at every level |
| n=6 class 2 | 0 / 1 / 2 | 64 / 4 / 4 | 0 | complete at every level |
| n=6 class 3 | 0 / 1 / 2 | 64 / 4 / 4 | 0 | complete at every level |
| n=8 class 4 | 2 | 4 | 0 | complete; independently reproduced in Python |
| n=8 class 22, DU≤4 | 2 | 52 visited | 1 | first-solution stop; independent DU=4 |

The n=6 class-5 positive control found a permutation after 3,612 nodes.
Its 64-entry table is in [n6_c5_positive.jsonl](dim8/logs/n6_c5_positive.jsonl);
Python confirms permutation, DU=2, and F A=A F. Complete searches then gave:

| Level | Complete nodes | Solutions | Seconds | Nodes/s |
|---|---:|---:|---:|---:|
| 0 | 61,782,694 | 8,232 | 57.195 | 1,080,204 |
| 1 | 8,826,100 | 1,176 | 8.056 | 1,095,644 |
| 2 | 1,260,874 | 168 | 1.134 | 1,111,695 |

All 8,232 + 1,176 + 168 saved tables passed independent permutation, DU=2,
and commutation checks. Counts refer to the chosen normalizations; they are
not counts of CCZ classes. Identification of this BBL class with Dillon's
CCZ class comes from the supplied paper, not from a new CCZ classifier.

The class-22 **DU=4 non-vacuity control is guided**, not an unguided discovery:
construct x↦x^251=x^(-4) in GF(256), where 251≡1 mod 5, and change basis to the
two BBL companion blocks. This is the inverse permutation followed by an
invertible Frobenius map. The basis and original table are saved in
[du4_constructed_hint.json](dim8/logs/du4_constructed_hint.json). The search
canonicalizes that hint under its output group and changes candidate visit
order only; it assigns all 51 orbits through the ordinary bijection and DDT
checks, with no prefix and no bypass. Its canonical 256-entry output table is
in [n8_c22_du4_hint_search.jsonl](dim8/logs/n8_c22_du4_hint_search.jsonl), independently
verified by `apn_lib` to have DU exactly 4. It is not an APN claim.

### Knuth estimates and calibration

At a node let b be the number of children surviving **all** the same orbit,
bijection, DDT, and stabilizer checks as DFS. Enumerate those children, choose
one uniformly (unbiased bounded SplitMix64 draw), and continue. A probe returns
T=1+b0+b0*b1+… through its terminal node. The arithmetic mean of T is the
unbiased Knuth estimator for this finite, pruned tree. Prefix probes use the
same definition for a subtree. Taking a median or exponentiating the mean of
log10(T) is not the estimator of total nodes.

Each n=8 class/level has **90,000 probes**: 30,000 per seed, seeds 822/20022/30022
for class 22 and 830/20030/30030 for class 30. The table gives the requested
spread of individual log10(T) observations and separately log10(mean T), used
for the cost projection. The 5th–95th percentile interval is an empirical
90% **probe interval, not a confidence interval for the true tree size**.

| Class | Level | Median log10 T | Mean log10 T | 90% probe interval of log10 T | log10(mean T) |
|---|---:|---:|---:|---|---:|
| 22 | 0 | 41.477 | 41.469 | [40.637, 42.273] | 41.744 |
| 22 | 1 | 40.296 | 40.288 | [39.463, 41.089] | 40.562 |
| 22 | 2 | 35.357 | 35.514 | [34.474, 37.665] | 36.946 |
| 30 | 0 | 22.607 | 22.535 | [21.709, 23.363] | 22.847 |
| 30 | 1 | 22.607 | 22.535 | [21.709, 23.363] | 22.847 |
| 30 | 2 | 20.814 | 20.706 | [19.364, 21.895] | 21.292 |

Calibration on fully enumerated n=6 trees:

| Class / level | Probes | True nodes | Mean estimate | Relative error |
|---|---:|---:|---:|---:|
| 1, 2, 3 / 0 (each) | 20,000 | 64 | 64 | 0% |
| 1, 2, 3 / 1 and 2 (each) | 20,000 | 4 | 4 | 0% |
| 5 / 0 | 30,000 | 61,782,694 | 62,214,644.6 | +0.699% |
| 5 / 1 | 30,000 | 8,826,100 | 8,799,641.9 | -0.300% |
| 5 / 2 | 20,000 | 1,260,874 | 1,263,587.6 | +0.215% |

The small negative-control trees have constant probe estimates, so the
nontrivial class-5 calibration is more informative. Its three means are
within 0.70% of truth. This validates this estimator on those trees; it does
not establish confidence coverage for the much larger n=8 trees.

| Class / level | Seed-1 log10(mean T) | Seed-2 log10(mean T) | Seed-3 log10(mean T) | Observed terminal depths |
|---|---:|---:|---:|---|
| 22 / 0 | 41.744 | 41.745 | 41.742 | 18–28 |
| 22 / 1 | 40.558 | 40.561 | 40.567 | 18–28 |
| 22 / 2 | 36.952 | 36.939 | 36.946 | 20–28 |
| 30 / 0 | 22.844 | 22.851 | 22.847 | 13–26 |
| 30 / 1 | 22.844 | 22.851 | 22.847 | 13–26 |
| 30 / 2 | 21.287 | 21.294 | 21.296 | 13–26 |

**Important limitation:** every sampled class-30 path terminates before all
31 nonzero fixed points have been assigned (maximum observed depth 26).
Thus these samples primarily measure the enormous fixed-subspace search;
they provide little information about rare paths extending to the 112
nontrivial orbits. The full-tree mean can be severely underestimated by
unseen tails. Seed agreement and empirical standard errors cannot exclude
that. Class-22 level 2 is also heavy-tailed: its median log estimate is much
smaller than log10(mean T). We base the no-go on the vast measured search
scale, not a claimed rigorous lower bound or a precise finish-time forecast.

### Throughput and budget

Pinned single-thread DFS benchmarks use 5,000,000 accepted nodes for class 22
and 10,000,000 for class 30 at each level, stopping by the node cap. Node costs
vary by prefix and depth; these measurements are projections, not a guarantee
of constant cost over the unvisited tree. Core-hours = mean(T)/(nodes/s)/3600.
Ideal 24-worker days divide those hours by 24×24. Two weeks at 24 workers is
**8,064 core-hours**; actual SMT/parallel overhead can only weaken that
optimistic comparison.

| Class | Level | Estimated nodes (mean T) | Nodes/s, pinned | Estimated core-hours | Ideal days on 24 workers | Multiple of two-week budget |
|---|---:|---:|---:|---:|---:|---:|
| 22 | 0 | 5.542e+41 | 187,647 | 8.203e+32 | 1.424e+30 | 1.017e+29 |
| 22 | 1 | 3.649e+40 | 203,510 | 4.980e+31 | 8.646e+28 | 6.176e+27 |
| 22 | 2 | 8.826e+36 | 156,654 | 1.565e+28 | 2.717e+25 | 1.941e+24 |
| 30 | 0 | 7.037e+22 | 1,534,237 | 1.274e+13 | 2.212e+10 | 1.580e+09 |
| 30 | 1 | 7.037e+22 | 1,816,401 | 1.076e+13 | 1.868e+10 | 1.334e+09 |
| 30 | 2 | 1.961e+21 | 1,517,485 | 3.589e+11 | 6.231e+08 | 4.450e+07 |

### Bounded search runs

- Class 22 randomized DFS, level 2, seed 20261208: **119,751,334 nodes**, 16,519,998,464 candidate attempts, 600.000 seconds, maximum depth 29, 0 solutions; exhaustive completion = `false`.
- Optional n=8 class-2 negative-control attempt, level 2: **128,992,741 nodes**, 17,645,940,736 candidate attempts, 900.000 seconds, maximum depth 10, 0 solutions; exhaustive completion = `false`.

The class-2 attempt is not needed for the completed n=8 negative control:
class 4 already completed and was independently reproduced. Any timed-out
zero-solution run says only that its visited part contained no solution.
In particular, **we do not conclude that class 22 or class 30 has no APN
permutation**. No 8-bit DU=2 solution certificate was produced.

### What could change the recommendation

- **Class 22:** the full output centralizer already removes the main easy
  factor. Adding an input centralizer can remove at most another 61,200-fold
  equivalence multiplicity; the normalizer's Frobenius quotient has order 4,
  and inversion adds at most a factor 2. Such constant factors do not bridge
  the roughly 10^24 budget gap measured here. A viable route needs a much
  stronger structural constraint or global propagation than this DFS.
- **Class 30:** focus first on the five-dimensional fixed-subspace restriction.
  Let N=A−I. Its image has dimension 3 inside the dimension-5 kernel. A
  commuting linear map must preserve that distinguished image, so arbitrary
  GL(5,2) normalization of the fixed restriction is not justified. In a Jordan
  basis (u=Nv, v, t), commuting maps have blocks
  `[[P,Q,S],[0,P,0],[0,R,U]]`, with P∈GL(3,2), U∈GL(2,2), and Q,R,S arbitrary.
  The full centralizer has order 168×6×2^21=2,113,929,216; its action on the
  fixed space has order 168×6×2^6=64,512. Our 288-element subgroup only gives
  a 36-element action there. Classifying admissible fixed restrictions up to
  *extendable* input/output transformations, with the image marked, could
  radically reduce this wasted prefix search. It needs its own coverage
  argument and fresh measurements; we do not assume it succeeds.
- **SAT / cube-and-conquer:** use an orbit-image/phase domain with all-different
  output orbits and forbidden repeated differential-pair constraints. A solver
  may propagate global inconsistencies that local DFS misses. The existing
  prefix mode supplies deterministic cubes and has a tested partition contract.
  Cubing alone distributes the same work and does not solve the node-count
  problem. Start with the validated controls, then benchmark a representative
  collection of cubes with stronger symmetry and propagation. Proof/logging
  and any Lean work belong to a later phase, if feasibility improves.

## 2026-12-08: Class 30 is not "extendable"; parabolic refinement (Vera)
- Class 30: A = I₂ ⊕ S³, where S swaps coordinate pairs (2,3), (4,5), (6,7).
  - Fix(A) has dimension 5 (32 points). W = Im(A−I) has dimension 3, and W ⊂ Fix(A).
  - The commutant algebra has dimension 34.
- **Computed** (`dim8/scripts/class30_restriction_image.py`): restricting Comm(A)∩GL(8,2) to Fix(A) gives a subgroup of order **64,512**. Every element preserves W.
  - |GL(5,2)| / #(3-dim subspaces) = 9,999,360/155 = 64,512, so the image is **exactly P = Stab(W)**.
- So A is **not** extendable in BBL's sense (Definition 5 needs all of GL(5,2)), and their Lemma 6 trick does not apply as stated. This plausibly explains why class 30 stayed open.
- **Refinement:**
  - If G commutes with A, then G restricted to Fix is an APN permutation h of F₂⁵, and h = M₁∘g₀∘M₂ (plus affine terms) for some affine class representative g₀.
  - Factor M₁ = p₁r₁ and M₂ = r₂p₂, with p_i ∈ P and r_i coset representatives (155 each).
  - The p_i lift to Comm(A), and the translations lie in Fix(A) and commute with A.
  - Hence WLOG G restricted to Fix is r₁∘g₀∘r₂: at most 155²·k cases, all 32 fixed values pinned.
  - The kernel of the restriction (order 2,113,929,216/64,512 = 32,768 per side) is left over for later symmetry breaking.
- Status: informal argument plus a computed group order. The cost of the remaining search (112 two-element orbits) is **unmeasured**; phase 0's probes never left Fix.

## 2026-12-08: Class 30 phase 1

### Classification method and coverage (checkpoint)

`dim8/scripts/apn5_classify.c` enumerates injective APN tables in numeric input
order, with F(0)=0. Output normalization sends the first linearly independent
output differences, in encounter order, to 1,2,4,8,16. Thus, while the assigned
outputs span {0,...,2^r−1}, the only next candidates are unused values in that
span or the single new value 2^r. An invertible output map always achieves this;
subsequent choices fix the span already assigned. In particular the APN pair
condition forces the familiar F(1),F(2),F(3)=1,2,4 normalization.

At complete input subspaces of sizes 8,16,32, enumerate every origin and every
ordered input basis of that subspace. Translate the output at the new origin
to zero and greedily normalize output differences as above. Reject if any
resulting table is lexicographically smaller. Each such input affine map
extends to an affine permutation of the full space, and each partial output
basis extends to an invertible output map. Therefore the globally least table
in every affine class survives every intermediate rejection. At size 32 this
is an EXACT affine-equivalence canonical form: all affine input maps are
examined, and greedy output normalization is the unique least table under
output affine maps. No algebraic-degree, spectrum, or other invariant is used
to deduplicate. Incremental unordered-pair counts reject precisely repeated
(input difference,output difference) pairs. A completed run, together with
this coverage argument, classifies all APN permutations, not just powers.

Initial controls: dimension 3 completes with one representative
`[0,1,2,4,3,6,7,5]` (32 nodes); dimension 4 completes with zero (1,532 nodes).
The five-dimensional enumeration is running; no class count is claimed yet.

### Parabolic reduction and side conventions

Use the Jordan basis (u,v,t), with N=A−I sending v to u, dim u=dim v=3,
dim t=2. Commutation forces matrices
`[[P,Q,S],[0,P,0],[0,R,U]]`. They are invertible exactly when P and U are,
and their restrictions to Fix=span(u,t) are `[[P,S],[0,U]]`.
Consequently the restriction image is exactly the stabilizer of W=span(u),
with order 168×6×64=64,512. All these restrictions lift (choose Q=R=0).
The kernel has order 2^(9+6)=32,768.

Write h(x)=M1 g0(M2 x+d)+c for an affine-class representative fixing zero.
Choose M1=p1 r1 and M2=r2 p2, so r1 represents cosets P r in P\\GL(5,2)
and r2 represents cosets r P in GL(5,2)/P. In standard terminology P r are
RIGHT cosets and r P LEFT cosets; the set notation and the factorizations
specify the side without ambiguity. There are 155 of each. Translations
T_c commute with A precisely when Ac=c: A(x+c)=Ax+c=T_c(Ax).
Remove c by output translation and d by input translation M2^(-1)d, both
in Fix; then remove p1,p2 using commuting lifts. This leaves r1 g0 r2.
It preserves bijectivity, DU, and commutation. The restriction of an APN
permutation to Fix is a bijection of Fix and APN there. Thus the argument is
sound conditional on a COMPLETE affine classification; no extendability of
arbitrary GL(5,2) elements is assumed.

### Classification completed

The complete eight-prefix run found **5 affine classes**, saved as 32-entry
JSON tables in `dim8/phase1/apn5_representatives.json`. All eight workers report
`complete: true`; their exact commands and hashes are in
`classification_manifest.json`. Independent full-DDT checks validate every
representative. The exact affine matcher finds no equivalence between any
pair, verifies randomized input/output affine changes, and places all 25 APN
power permutations (GF(32), polynomial 0x25) in exactly one class each.
`classification_verification.json` records each exponent's class index.
Independent enumeration of all 5,040 zero-fixed 3-bit permutations gives
1,344 APN permutations, all matching the unique 3-bit representative.

Additional input normalization in the completed classifier: for each numeric
input block [2^j,2^(j+1)), require its first output to be the least output in
that block. Replacing the j-th input basis vector by itself plus any vector
in the preceding span fixes all earlier inputs and can choose that minimum.
This is a necessary condition on the globally least affine representative,
so it is compatible with the exact canonical tests. For the last half of the
input space it forces the least unused output at its first position. For
earlier halves it is enforced as later values arrive. No unproved assumption
about images of an input basis is used.

Local literature comparison: BBL2020 cites Brinkmann–Leander (2008), reference
[9], for the dimension-five classification, and says APN functions through
five bits are CCZ-equivalent to monomials. The supplied text does **not** give
a five-bit *affine* class count. We do not substitute a CCZ count or invent a
literature value. The count 5 above is the completed computation's result.

### Cases, preset engine, and controls

The exact coset construction enumerates all 155 three-dimensional subspaces
of F2^5. For each U it chooses M_U with M_U(W)=U. The left-coset representatives
are M_U (cosets M_U P); the right-coset representatives are M_U^(-1) (cosets
P M_U^(-1)). Their distinct image/preimage subspaces independently check both
transversals. We save every triple, without deduplication: **5×155²=120,125
cases** in `phase1/cases.jsonl.gz`, with explicit indices and 32 output values
in the original 8-bit coordinates. `cosets.json` saves both transversals.

`--fixed-values` initializes all fixed entries through the ordinary unordered
pair checker, then removes those domain orbits and restricts the output group
to the pointwise stabilizer of the prescribed values. The remaining class-30
DFS/probe depth is exactly 112. Preset values are not forced through a
canonical-minimum test: that would incorrectly reject arbitrary cases.
The final loader requires DU=2 on the preset even if the full-map bound is
relaxed. Prefixes now refer to the remaining orbits, and hints are canonicalized only
under the group preserving the preset. An n=8 DU=2 solution always stops the
engine, even with `--all`; the measurement driver independently checks such a
table and stops its other workers.

Additional optional mode `--sym 3` enumerates the full restriction kernel:
32,768 maps for n=8, and 512 for n=6. It fixes u and t and sends each v_j to
v_j+Q_j u+R_j t. These maps are invertible, commute with A, and fix Fix
pointwise; the engine verifies invertibility and commutation individually.
This is output symmetry only. `--quotient-order` orders the nonfixed orbits
by x+Ax, then representative; it requires A²=I and changes only visitation
order, so no coverage argument beyond exhaustive orbit assignment is needed.

Validation artifacts:

- `preset_verification.json`: direct DFS with the fixed entries as an ordinary
  prefix agrees with preset DFS on cases 0, 24100, 43245, 48077. Complete tested
  subtrees have 1 or 33 nodes; bounded root comparisons use 10,000 nodes.
  All 100 seeded Knuth observations on each of these four cases agree exactly in
  log estimate, with the expected 31-level depth offset. Grouped-order root
  comparisons also agree, and the orbit list is checked against an independent
  sort by (x+Ax,x). Malformed,
  non-permutation, and differential-invalid presets are rejected. A fully
  preset 3-bit positive control has one node and one APN solution.
- n=6 class 14 has just one preset case because its fixed-space action is
  GL(3,2) and the 3-bit classifier has one class. With quotient ordering it
  completes at **3,481 nodes, zero solutions, maximum remaining depth 3**
  without symmetry. Independent Python reconstruction of every candidate's
  pair dictionary gives exactly the same count (`n6_c14_verification.json`).
  Output-kernel symmetry gives **58 nodes**, also complete. This matches the
  paper's Table 1 result. The original numeric ordering was dramatically
  slower; its bounded diagnostic is not used as a completed control.
- ASan/UBSan preset-control and probe smoke checks pass; leak checking uses
  the same documented ptrace exclusion as phase 0.

### Discrepancy in requested DU≤4 non-vacuity control

For the stated A=I2⊕S³, N=I+A has kernel size 32 and image size 8. For each
nonzero a in Im(N), its 32 preimages form **16 disjoint pairs {x,Ax}**, all
with input difference a. If G is a commuting permutation, their nonzero
output differences are N G(x), hence belong to Im(N)\{0}, only **7** values.
DU≤4 permits at most two unordered pairs for each output difference, a
capacity of **14**, smaller than 16. Thus the requested DU≤4 positive control
is incompatible with the matrix in the brief, independently of any preset.
The finite fibers and all 112 orbit pairs are independently enumerated in
`du4_capacity_check.json`; the resulting lower bound on DU is **6**.
This discrepancy must be resolved before treating the requested validation
suite as fully satisfied. We do not relabel a larger-DU table as a DU≤4 result.

As an additional successful-completion diagnostic, the preset engine found a
**DU=6** commuting 256-entry permutation in 365,760 nodes. Independent Python
checks confirm bijectivity, DU exactly 6, commutation, and DU=2 on its fixed
restriction (`du6_verified.json`). This meets the orbit-pair lower bound and
exercises all 112 remaining assignments. A final-engine hint replay reaches
the same successful depth in 113 nodes and passes independent verification
and ASan/UBSan. It is not an 8-bit APN certificate.
A six-bit DU=4 positive control also completes and passes an independent DDT
and commutation check. No Lean work is part of this phase.

### Remaining-tree measurements and budget

All four modes use the **same 100 uniformly sampled indexed cases**, without
replacement (seed 2026120830), and **20,000 Knuth probes per case**: **8,000,000
probes total**. `phase1/summary.json` consolidates the results. An independent
pass through every compressed raw log verifies case/seed/preset identity, APN
fixed restrictions, 20,000 completed probes, depth ranges, arithmetic means,
and the core-hour formula. All 120,125 cases at this sampling rate would need
2,402,500,000 probes per mode (1,201.25 times this sample), so that was not a
cheap extension within the session.

The following is the distribution **across cases of log10(mean T)**, where
each mean is the arithmetic mean of its 20,000 node estimates. These
percentiles are not confidence intervals.

| Mode | Min | 5% | Median | 95% | Max |
|---|---:|---:|---:|---:|---:|
| Numeric order, no symmetry | 1.519 | 3.325 | 5.307 | 22.116 | 26.149 |
| Numeric order, output kernel | 0.301 | 0.699 | 2.305 | 17.605 | 21.626 |
| Grouped order, no symmetry | 1.519 | 3.325 | 5.307 | 9.608 | 14.179 |
| Grouped order, output kernel | 0.301 | 0.699 | 2.305 | 5.102 | 9.665 |

Each throughput measurement pins DFS to logical CPU 0. We benchmark cases
near the 10th, 50th, and 90th sampled percentiles; the combined mode also
benchmarks the **largest sampled case** for 2,000,000 nodes because large
cases dominate its mean. Rates aggregate accepted nodes divided by summed
elapsed time. Setup is outside the engine timer. Pinning is not CPU isolation;
background load, SMT sharing, and depth-dependent node cost remain limitations.

| Mode | Mean nodes/case | Probe depths / 112 | Pinned nodes/s | Projected core-hours | Budget multiple |
|---|---:|---:|---:|---:|---:|
| Numeric order, no symmetry | 1.4160e+24 | 1–14 | 79,391 | 5.9513e+20 | 7.38e+16× |
| Numeric order, output kernel | 4.2517e+19 | 1–14 | 69,637 | 2.0373e+16 | 2.53e+12× |
| Grouped order, no symmetry | 6.0409e+12 | 1–7 | 87,558 | 2.3022e+09 | 2.85e+05× |
| Grouped order, output kernel | 1.8277e+08 | 1–7 | 119,728 | 5.0938e+04 | 6.32× |

`core-hours = 120125 × mean(case mean T) / nodes_per_second / 3600`.
The budget is **8,064 core-hours** (14 days × 24 hours × 24 workers). The best
measured mode projects **50,938 core-hours**, **6.32×** the budget, or
**88.4 ideal days on 24 workers**: **no-go for the measured implementation**.
This is a sampling-based cost projection, not a rigorous lower bound.

Presetting does reach the nonfixed part, but **no probe reaches full depth**: maximum depth is 14 in numeric order and 7 in grouped order. The latter
visits only the first fiber of x+Ax. The original two modes are extremely
skewed across cases (one case contributes about 99.46% of their sampled
mean); the combined mode’s largest contributor accounts for about 25.27%.
Sampling only 100 of 120,125 cases and observing finite probe tails cannot
exclude rare expensive cases or justify narrow confidence bounds.

Among the proposed further reductions, **the input restriction kernel** is
the useful next benchmark if this DFS exercise continues: an additional
roughly 6.3-fold reduction would meet the nominal budget. Its full order is
32,768, but on the single quotient fiber reached in grouped order its action
factors through only **32 translations**. Neither that full 32-fold gain nor
a 32,768-fold gain is assumed; prefix-compatible exact pruning and new timings
are needed. For this involution the normalizer of <A> equals its centralizer
(the cyclic group of order two has only the identity automorphism), so it
does not supply an additional normalizer quotient. Inversion gives at most
a factor two, insufficient by itself. Resolve the DU≤4 discrepancy above
before interpreting this benchmark as a reason to commit a larger search.

Timed modes use ordinary orbit/DDT checks and the documented output symmetry
and ordering. No eight-bit DU=2 certificate appeared. Source/binary hashes,
commands, sample IDs, and source-version details are recorded in the manifests
and `phase1/provenance.json`. Numeric-order measurements use engine commit
`1f45d9b`; grouped-order measurements use the final stricter preset loader.
Every measured preset is APN, so that additional validation leaves its tree
unchanged. Existing phase-zero regression counts and all 168 saved six-bit
class-5 solutions pass the final engine’s independent checks.

## 2026-12-08: CORRECTION — class 30 is already excluded by the literature (Vera)
- **Codex's catch:** the DU≤4 positive control in my brief was impossible. Class-30 commuting permutations satisfy DU ≥ 6.
  - Proof: take 0 ≠ a ∈ Im(N), where N = I + A. The 16 disjoint pairs {x, Ax} with x + Ax = a all have input difference a.
  - Their output differences G(x) + A·G(x) = N·G(x) lie in Im(N) \ {0}, which has only 7 elements.
  - APN would need 16 distinct output differences, so **no class-30 permutation is APN**.
- **General version:** for an involution A with k = dim Fix(A), APN requires 2^(k−1) ≤ 2^(n−k) − 1. Since k ≥ n/2 always, this forces k = n/2.
  - Checks: random A-commuting permutations have DU 12–22 (min 12 ≥ 6).
  - The bound is consistent with every involution row of BBL Table 1 (n = 6, 7, 8): no excluded class is marked "yes".
- **NOT NEW.** Baudrin, Beierle, Felke, Leander, Neumann, Perrin, Stennes, "Commutative cryptanalysis as a generalization of differential cryptanalysis", *Des. Codes Cryptogr.* 93(8), 2025 (ePrint 2024/1678). It proves, for APN functions with F∘A = B∘F, that dim Fix(A) + dim Fix(B) ≤ n + 1.
  - Source for the quote: arXiv:2611.18358, eq. (2), citing [14, Cor. 3, Rem. 1]. We could not fetch the ePrint PDF (Cloudflare).
  - Class 30 gives 5 + 5 = 10 > 9, so the bound excludes it.
  - So BBL's open case "class 30" is settled by a published 2025 result (two BBL authors are co-authors). Our pigeonhole argument is an independent rederivation of a special case. Its odd-n refinement (k ≤ n/2 rather than ≤ (n+1)/2) only touches classes BBL already excluded, so we claim nothing.
- **Consequence:** the class-30 parabolic reduction and the 50,938 core-hour estimate above are moot. They are kept as engineering artifacts: an exact 5-bit APN affine classification (5 classes), a preset engine, and validation.
- **Remaining open n = 8 case (per BBL Thm 4 + Baudrin et al.): class 22 only.** A = Comp(Φ5)², order 5, Fix = 0, so the Baudrin bound is silent. Plain search is about 10^24× over budget (phase 0).
- **Process lesson:** the novelty check searched for "settles class 22/30" and missed general bounds published by the *same* authors later. Next time, search forward citations of the source paper and the authors' later work before spending compute.

## 2026-12-08 — Dim 7 phase 0

### Tasks 1–2 checkpoint: fixed restrictions and orbit capacity

The targets in the brief are exactly BBL Theorem 3 / n=7 Table 1 classes
**16, 22, 23**, respectively. Each is marked `?` in the supplied paper.
This phase measures and validates only; no Lean, push, or merge.
The independent, reproducible certificates are in
`dim7/results/reductions.json`, generated by `dim7/scripts/reductions.py`.
BBL's subdiagonal companion convention is reconstructed independently in Python.

| Target | Class | Blocks (bitmasks) | Order | Fix basis | Comm algebra dimension | Restriction image | Fixed values (numeric inputs) |
|---|---:|---|---:|---|---:|---:|---|
| T1 | 16 | 3,3,33 | 5 | 1,2,124 | 13 | GL(3,2), 168 | 0,1,2,124,3,126,127,125 |
| T2 | 22 | 3,9,9 | 3 | 1,14,112 | 17 | GL(3,2), 168 | 0,1,14,112,15,126,127,113 |
| T3 | 23 | 7,7,9 | 3 | 112 | 19 | GL(1,2), 1 | 0,112 |

For odd order m, P=I+A+...+A^(m-1) is a commuting projection onto Fix(A),
with kernel Im(I+A). For any L in GL(Fix), the lift
`L'(x)=x+P(x)+L(P(x))` is L on Fix and the identity on ker P. Hence it is
invertible and commutes with A. The script solves the commutant equations
by binary elimination (as in class30_restriction_image.py) and explicitly
checks every one of the 168/168/1 restriction lifts for invertibility,
commutation, and the correct restriction. Thus **all targets are extendable**
in Definition 5. There is one preset case per target by Lemma 6 and the
previously completed three-bit affine classification. No parabolic cosets
are needed. A commuting permutation restricts bijectively to Fix and its
DDT restriction remains APN. Translations used to normalize the restriction
lie in Fix: T_c commutes with A exactly when Ac=c. Arbitrary translations
outside Fix are not used.

For the orbit capacity check, enumerate every unordered pair within every
A-orbit. Its image under a commuting permutation must be a pair within an
A-orbit of the same length. For each nonzero input difference a, union all
possible nonzero output differences of those lengths; at DU d each output
difference accommodates at most d/2 unordered pairs. All 127 difference rows
and their explicit pairs and available output differences are saved.

| Target | Nonempty difference rows | Forced pairs per row | Available differences | Necessary DU |
|---|---:|---:|---:|---:|
| T1 | 15 | 16 | 15 | ≥4 |
| T2 | 15 | 8 | 15 | ≥2 |
| T3 | 63 | 2 | 63 | ≥2 |

**Unexpected T1 capacity obstruction:** W=Im(I+A) has 16 elements. The 24
nonfixed orbits have length 5, giving 24*C(5,2)=240 distinct unordered pairs.
Every such input and output pair difference belongs to W minus zero. The
explicit enumeration gives 16 pairs at each of its 15 nonzero differences,
but APN allows only 15 output differences there. Equivalently 240 required
pairs exceed the 15*15=225 APN cells available. This is a finite necessary
condition, not an exhaustive engine run or a claim of novelty.

Cross-checks: the Baudrin bound recorded in the local literature survey is
2*dim Fix ≤8, giving 6,6,2; it excludes none and does not contradict this
stronger within-orbit count. The capacity checker excludes **none** of the
seven n=7 Table-1 `yes` rows (1,4,5,7,8,9,10), nor n=6 class 5. The `?` for
T1 records an unfinished 2020 search, not an existence assertion. Further
validation and a DU≤4 witness are required before measurement conclusions.

### Task 3 checkpoint: validation gate passed

`dim7/results/validation_gate.json` requires all of the following before any
measurement is accepted. Every saved solution is independently checked with
Python's full DDT, bijectivity, and `F[A[x]] == B[F[x]]`.

| Control | Reduction/order | Nodes | Solutions | Complete |
|---|---|---:|---:|---|
| n=7 class 4 (Table 1 yes, x^63) | F(0)=0 only | 128 | 127 | yes |
| n=7 class 5 (Table 1 yes, x^9) | F(0)=0 only | 128 | 127 | yes |
| class 4 / class 5 | output polynomial group, each | 2 | 1 | yes |
| n=7 class 17 (Table 1 no, Alg. 1) | increasing orbit-span dimension; sym 0 or 3 | 2 | 0 | yes |
| n=7 class 24 (Table 1 no, Alg. 1) | five APN fixed-space presets, kernel, each | 54,326 | 0 | yes |

For class 24, A=I4+Comp(X^3+1) has a five-dimensional fixed space. Odd-order
averaging proves extendability as above. All **five** representatives of the
previous COMPLETE five-bit affine classification were used; their union
covers every fixed restriction. Each of its five logs has `complete: true`.
The manifest and per-case commands are in `complete_negative_validation.json`.
Numeric-order class-17 and class-18 attempts hit their limits; they are NOT
negative results, and class 18 is not used for the gate.

Non-vacuity is stronger than merely matching the matrices: **all three
DU=4 witnesses have exactly the APN fixed-space presets above**, and every
witness is accepted through all four numeric/grouped × kernel/no-kernel
engine modes. T1's seeded randomized DFS found a witness in 29.20 seconds
(12,586,891 accepted nodes). T2/T3 use explicit constructions as hints, which
change only candidate ordering; all ordinary DDT and symmetry checks still
run. The C search takes 25/41/43 nodes respectively to follow these witnesses.
First-solution runs correctly have `complete: false`.

For T3, use (t,x) -> (t,32^t*x^61) over F2×GF64 (polynomial X^6+X+1),
conjugating the order-three scalar action on GF64 to BBL's matrix. For T2,
start with the same inverse-square layers using multiplier 58 in GF4 and
A(t,x)=(t,x^4). Its fixed space is F2×GF4. Correct the output fixed
projection by `g0 o (old fixed restriction)^(-1)` while leaving the invariant
complement unchanged. This correction is nonlinear: **DU preservation is
not assumed**; the full resulting DDT is independently checked and has DU=4.
`construct_t2.py` and `construct_t3.py` save all basis conversions, corrections,
tables, commands, and checks. No APN solution has appeared in these controls.

The existing `dim8/scripts/apn8_search.c` is reused, with three small extensions:

- For n=7, `--sym 3` solves the binary equations XA=AX and X|Fix=0, enumerates
  every I+X, and keeps exactly the invertible maps. Thus it is the full
  output restriction kernel: orders **15, 180, 181,440** for T1/T2/T3.
  The algebra nullities are 4,8,18. All maps commute, fix the prescribed
  outputs, and form a group. Canonical output minima under successive
  stabilizers retain a representative of every orbit of functions.
- `--grouped-order` sorts by orbit length, then
  `min_{x in orbit}(x+Ax)`, then representative. It groups orbits differing
  by a fixed vector. This changes visitation only. The old involution-only
  `--quotient-order` contract is retained.
- `--span-order` first sorts equal-length orbits by the dimension of their
  binary span. This exposes a very small obstruction in control 17; it is
  only an ordering change. It can be combined with grouped ordering.

`engine_checks.json` independently enumerates and verifies all kernel maps,
checks both target orbit orders against Python, and compares 200 seeded
Knuth probes per target against the identical fixed assignments supplied as
an ordinary prefix. All agree exactly (with the expected depth offset).
Address/undefined-behavior sanitizer smoke logs cover the full n=7 T3 kernel,
grouped preset probes, and the complete class-17 negative control.


### Task 4: audited measurement results

**900,000 target probes**: five modes per target, three seeds (7101,7102,7103),
20,000 probes per seed. The four required modes are numeric/grouped ordering,
each with/without the full output restriction kernel. The fifth mode adds
increasing orbit-span dimension to grouped ordering with the kernel.
All **57** raw probe logs (including 240,000 calibration probes) completed;
`measurement/audit.json` independently rereads every probe and recomputes all
means, depth ranges, speed measurements, and projections.

T is accepted complete-orbit-assignment nodes including the preset root,
excluding ancestors represented by the fixed preset. Reported log10(mean T)
is the log of the **arithmetic** Knuth mean, never the mean of logs.
Times use three independently seeded, sequential, CPU-pinned three-second
DFS runs per mode, capped at two million nodes each. Throughput is total
accepted nodes divided by total elapsed search time. No hint is used in
any APN measurement. Setup/group construction time is excluded by the engine;
for exhaustive projections it is a one-time cost per prefix.

| Target | Mode | log10(mean T) | Depth / full | Pinned nodes/s | Core-hours | ×8,064 |
|---|---|---:|---|---:|---:|---:|
| T1 | numeric | 16.920 | 9–14 / 24 | 429,986 | 5.37e+07 | 6.66e+03 |
| T1 | grouped | 17.093 | 9–14 / 24 | 429,930 | 8e+07 | 9.92e+03 |
| T1 | numeric + kernel | 15.742 | 9–15 / 24 | 427,471 | 3.59e+06 | 445 |
| T1 | grouped + kernel | 15.918 | 9–15 / 24 | 442,619 | 5.2e+06 | 644 |
| T2 | numeric | 28.471 | 15–25 / 40 | 502,975 | 1.63e+19 | 2.02e+15 |
| T2 | grouped | 28.839 | 15–25 / 40 | 549,497 | 3.49e+19 | 4.33e+15 |
| T2 | numeric + kernel | 26.213 | 15–25 / 40 | 565,956 | 8.02e+16 | 9.95e+12 |
| T2 | grouped + kernel | 26.593 | 15–25 / 40 | 554,541 | 1.96e+17 | 2.44e+13 |
| T3 | numeric | 22.439 | 13–20 / 42 | 176,659 | 4.32e+13 | 5.36e+09 |
| T3 | grouped | 23.212 | 9–22 / 42 | 190,575 | 2.37e+14 | 2.94e+10 |
| T3 | numeric + kernel | 17.174 | 13–20 / 42 | 178,495 | 2.32e+08 | 2.88e+04 |
| T3 | grouped + kernel | 17.984 | 9–22 / 42 | 208,206 | 1.28e+09 | 1.59e+05 |
| T1 | span + grouped + kernel | 16.130 | 7–15 / 24 | 390,237 | 9.61e+06 | 1.19e+03 |
| T2 | span + grouped + kernel | 26.781 | 15–25 / 40 | 529,831 | 3.17e+17 | 3.93e+13 |
| T3 | span + grouped + kernel | 13.348 | 11–16 / 42 | 154,180 | 4.01e+04 | 4.97 |

T1's raw search measurements deliberately do not enable its capacity
obstruction. They describe an obsolete tree, retained as an engineering
comparison. All fixed-space and output-kernel reductions remain enabled as
specified by each mode. None of the 900,000 target probes reached a full
assignment, and no target APN solution appeared in probes or speed runs.
This finite observation gives no nonexistence conclusion for T2 or T3.

Calibration uses the same 3×20,000 schedule per control:

| Complete control tree | Exact nodes | Estimated mean | Estimate/exact |
|---|---:|---:|---:|
| n=7 class 4 | 2 | 2.000000 | 1.000000000 |
| n=7 class 5 | 2 | 2.000000 | 1.000000000 |
| n=7 class 17 | 2 | 2.000000 | 1.000000000 |
| n=7 class 24 | 54,326 | 54,325.156133 | 0.999984467 |

Class 24's relative error is −0.001553%; its three individual estimates/exact
are 0.999859822, 1.000063137, 1.000030440. The other three controls have
constant two-node probe estimates (agreement to the logged precision).
These controls validate the estimator and preset accounting; they do not
establish a confidence bound on enormous, differently shaped target trees.

All required seeds and the extra span-order mode completed. Per-seed means,
sample relative standard errors, maximum individual estimates, and timing
ranges are preserved in the JSON results. For the best T3 mode, the three
log10 means are 13.332726, 13.352877, 13.357005; the measured speed range is
153,209–155,402 nodes/s. Finite sampling can still miss heavy tails. Pinning
is not CPU isolation, and throughput can depend on the depths visited.
The AMD Ryzen 9 7900 has 12 physical cores / 24 logical CPUs. There were at
most 13 worker processes at once, below the requested 16; full-kernel probe
jobs sharing CPU pins took longer but still completed their requested counts.
Measurement engine time limits were ≤1,100 seconds; bounded validation
searches used at most 600 seconds. Quick smoke/reference checks retained the
engine default 1,200-second cap, also below 25 minutes. Detached jobs used log
files and retained/polled shells where
required by the execution host. All jobs have now exited.

### Tasks 5–6: final decisions and artifacts

| Target | Decision | Best measured projection | Budget multiple |
|---|---|---:|---:|
| T1 / class 16 | **No-go: independently checked DU≥4 orbit-capacity obstruction** | raw tree 3,585,352 core-hours | raw tree 444.6× |
| T2 / class 22 | **No-go for these modes** | 8.023×10^16 core-hours | 9.949×10^12× |
| T3 / class 23 | **No-go for these modes** | 40,117.6 core-hours | 4.975× |

The best T3 mode is span + grouped + full output kernel. It is roughly
5,785 times cheaper in projected time than the numeric + kernel mode, but
still exceeds the 8,064-core-hour budget. Input-centralizer canonical pruning
and inverse-map pruning are **not implemented**; these projections apply
only to the measured trees, not to all possible algorithms or reductions.
The within-orbit capacity certificate is a necessary-condition result; no
novelty claim and no completed target DFS nonexistence claim are made.

**No pilot was launched:** no measured target/mode projects ≤50 core-hours.
`measurement/pilot_decision.json` records the threshold, best modes, and empty
eligible-target list. There is consequently no pilot prefix manifest or
solution count to report. Monomial-invariant comparison was not triggered:
all target witnesses were DU=4, and no target APN solution appeared.

Reproduction commands are in `dim7/README.md`. Exact jobs, seeds, pins, and
source/binary hashes are in `measurement/manifest.json`, `span_manifest.json`,
and `results/provenance.json`; all raw probe logs are retained as gzip JSONL.
The gate is `validation_gate.json`, not the earlier unsuccessful-attempt
summary `validation.json`. Complete negative runs are separately recorded
in `complete_negative_validation.json`; capped attempts are explicitly
`complete: false`. `span_checks.json` also records a fully independent Python
class-17 DFS with two nodes and zero solutions, plus all target span-order
checks. No Lean files were touched, and nothing was pushed or merged.

Checkpoints: `014fb4a` (tasks 1–2) and `5ac8267` (required validation before
measurement). The final phase-0 checkpoint adds these audited measurements,
all completed logs, reproduction instructions, and the go/no-go decisions.

## 2026-12-08 — Phase 1 (C5 orbit-pair capacity, Lean), branch `apn7-c16-lean`

- `SchneewolfMath/APN/SelfEquiv.lean` (statement-level): `bblN7C16`, `bblN8C30` (explicit bit formulas),
  `CommutesOn`, iterate `bblN7C16Iter`, kernel sanity theorems (columns, additive [n=7 only], permutation,
  5th power / square = id, not id, 8 / 32 fixed points).
- `SelfEquivC16.lean`: `no_apn_perm_dim7_bbl_class16 : ¬ ∃ F, IsPermOn 7 F ∧ IsAPN 7 F ∧ CommutesOn 7 F bblN7C16`.
  Row a = 12: 16 literal pairs (x, i), output differences in the 15-element W\{0} (decide over v<128, i<5),
  pairwise distinct by IsAPN (decide on literal separation), list pigeonhole lemma (erase induction).
- `SelfEquivC30.lean`: `no_apn_perm_dim8_bbl_class30` (known, Baudrin et al. 2025), same argument, 16 vs 7.
- Axioms: both headlines `[propext, Classical.choice, Quot.sound]`.
- Cost (`lake env lean`, this machine): SelfEquiv 8.8 s / 1.33 GB; SelfEquivC16 0.7 s / 0.39 GB;
  SelfEquivC30 0.3 s / 0.32 GB. In CI.
- Dead end: brute-force additivity of `bblN8C30` over 256² pairs (`decide +kernel`, either the
  `Nat.decidableBallLT` instance or a structural Bool `allLt` checker) times out at 200k heartbeats with
  5–7 GB RSS. Dropped: it is a sanity theorem only; the headline does not use additivity.
- Not done: the general row/summed-form lemma for all n in Lean.

## 2026-12-08 — Class 23 two-sided engine (`apn7-c23-engine`)

### Soundness checkpoint

The new opt-in `--two-sided` mode retains coverage of every solution orbit;
it is a partial lex-leader test, not a claim of one unique representative per
full group orbit. Order the values at the engine's orbit representatives
lexicographically. A global minimum in each finite symmetry orbit survives
all the tests below, as well as the existing output stabilizer minima.

For class 23 write V = Fix(A) ⊕ W, W = ker(I+A+A²) ≅ GF(4)³,
with A acting as multiplication by omega. The fixed vector is f=112. For
R,L in C(A), L G R still commutes with A and is a permutation. Invertible
linear pre/postcomposition permutes DDT rows/columns, hence preserves DU.
The coordinate Frobenius sigma, in binary basis (1,2,4,8,48,80,112), has
images (1,3,4,12,48,96,112). It is an involution and sigma A sigma = A².
Thus sigma G sigma commutes with A and preserves permutation and DU. These
operations preserve G(0)=0, G(f)=f. Inversion also preserves commutation,
and its DDT is the transpose of G's DDT; it is sound but not implemented
in this checkpoint. Fixed translations commute with A; an arbitrary
commuting permutation can be normalized to G(0)=0 by translating its output
by G(0) in {0,f}, after which G(f)=f. The residual transformation
G(x) -> G(x+f)+f is sound; the current implementation does not test it.

The first five representatives (1,4,5,6,7) are precisely the five GF(4)
lines of the plane generated by 1 and 4. Enumerate independent p,q in W,
choosing p minimal in its A-orbit: 21*60 = 1,260 restrictions. Each extends
to R in GL(3,4). Images of the five representatives are
(p,q,p+q,Ap+q,p+Ap+q). A further 1,260 semilinear restrictions replace Ap
by A²p and apply sigma to their output values. Removing the common input
scalar loses no lex comparison: G commutes with A and output C(A) absorbs
that scalar. Every restriction is checked once, at the first depth where
all its images and the original five representatives are assigned.

For each restriction, normalize its five output values under the FULL
output C(A). Their fixed projections t are immutable. Maintain an isomorphism
on the GF(4) span of their W components. A dependent component has a forced
image; an independent one can go to any vector outside the current image
span, so choose the numerically least t+w available. The resulting partial
GF(4)-linear isomorphism extends to GL(3,4), proving that this greedy
normalization is exact. Reject only when the normalized five-tuple is
strictly smaller than the current first five values. Every rejection
therefore exhibits a symmetry producing a smaller full solution, regardless
of its unassigned values. The global minimum survives. Checking only these
five values may leave duplicates and cannot over-prune. Arbitrary prefix
jobs partition this *same pruned tree*; a prefix outside that tree is invalid.

For other matrices the flag checks complete leaves against invertible
polynomials in the input A and the enumerated output group. Input maps must
fix all preset inputs pointwise and output maps all preset outputs. This
also covers A != B controls. DFS, Knuth candidate counts, and prefix replay
share one orbit acceptance function and identical rollback.

### Validation and measurement checkpoint

All required complete controls pass with `--two-sided`: n=7 classes 4 and 5
have one independently verified APN solution each (two nodes each); n=6 class 5
has 24 independently verified APN solutions (1,260,730 nodes). Class 17
completes at two nodes with zero solutions; all five fixed-restriction cases
of class 24 complete at 54,326 nodes with zero solutions each. The generic
input pruning removes 144 of the 168 previously output-normalized Dillon
solutions. It is a partial reduction and makes no uniqueness assertion.

Three complete class-23 suffix trees use prefixes of lengths 39, 40, 41 and
DU bounds 4, 6, 6. They retain respectively 1, 3, 2 independently verified
solutions with identical raw sets, hence identical quotients by the group.
These suffix tests share canonical prefixes. To test the early cuts rather
than relying only on suffix equality, the independent structural audit
normalizes *all* 2,522 admissible first-plane APN prefixes under 120
linear/semilinear restrictions: there are exactly 32 orbits, exactly the 32
prefixes retained by C. An original DU=4 witness is rejected, while a
constructed group-equivalent normalization is accepted through every depth.

Python independently constructs all 181,440 centralizer maps as images of a
GF(4) basis, checks bijectivity and commutation, and compares 80 independent
five-value normalizations against exhaustive output minima. The full positive
Dillon tree also agrees with its complete prefix partition in both accepted
node count and solution set. Address/undefined-behavior sanitizer smoke
checks pass; LeakSanitizer itself is disabled because this execution host
runs under ptrace. No Lean files were changed.

Three independent target seeds (23001–23003), 20,000 probes each, estimate
95.874, 89.166, and 82.094 billion nodes, in seed order.
The arithmetic mean is about 89.045 billion. Seed relative standard errors
are 8.25–11.30%; finite sampling can miss heavy tails. Pinned three-second
DFS timings give 98,950.69 accepted nodes/second and **249.969 core-hours**,
about 160.5 times below phase 0's 40,117.6-hour projection. This is a timing
estimate, not an exhaustive result. Setup costs and CPU contention can change
actual wall time.

Calibration repeats the same 3×20,000 schedule on classes 4, 5, 17, 24 and
n=6 class 5. Estimate/exact ratios are 1, 1, 1, 0.999975945 and 0.994282184.
All 360,000 probes finish; the target contributes 60,000. A separate raw-log
audit recomputes counts, arithmetic means, speed and the decision. Validation
and measurements used at most six engine workers (below the 12-core limit).
The 1,500-core-hour decision rule permits launching the exhaustive run; its
manifest, stop-on-solution behavior and resume command are documented in the
dim7 README. No target DU=2 solution has appeared in validation or measurement.

### Exhaustive run launched; still in progress

The audited gate permits the full run. It was launched with the prescribed
`setsid nohup` wrapper and a retained shell, using **12 workers**, below the
20-worker final-run ceiling. The complete depth-seven frontier contains
**57,452 disjoint prefixes** (the splitter visited 59,028 nodes). All prefixes
are in the same validated pruned tree; zero leaves were encountered while
building this frontier. The launch snapshot records 39 completed prefixes,
12 running, and 57,401 pending. This is **not a completed exhaustive run**.
No target APN solution had appeared at that snapshot.

Artifacts: `dim7/results/c23/launch.json`, `launch_manifest.json.gz`, and the
live `full/manifest.json` plus `full/journal.jsonl`. The runner appends durable
per-prefix transitions and snapshots the manifest every 60 seconds, avoiding
large rewrites after every small task. An interrupted prefix is retried;
a timed-out prefix is completely repartitioned. These may repeat work but
cannot omit branches. Each new attempt has its own log. The scheduler uses
a deterministic SHA256-prefix order to disperse related work across workers.

Operational checks in `resume_test.json`: clean stop succeeded; resume skipped
16 completed prefixes with identical attempt counts, log hashes and mtimes;
a concurrent resume failed at the advisory lock. The final run was resumed
after these checks and left running. Use the README's detached resume command
and stop-file command. Only a manifest with every prefix `complete` licenses
the statement “run complete: 0 solutions”. Stop on the first target solution,
save and verify it, and treat matching monomial CCZ invariants as necessary
conditions only. Nothing was pushed or merged.

## 2026-12-08 — Class 23 SAT route (measurement only), branch `apn7-c23-sat`

Independent of `apn8_search.c`: `dim7/c23sat/c23_sat.py` recomputes the companion matrices, orbits,
centralizers and verification itself (own DDT check, bijectivity, `G∘A = B∘G`). There is no Lean, push,
or merge. Raw results are in `dim7/c23sat/results/`.

**Facts (asserted in code):** Fix(A) = {0,112}; there are 42 orbits of length 3; the commutant has
dimension 19; |C(A)| = 181,440 (all 2^19 commutant elements enumerated, invertible ones kept).

### Encoding
- y(r,v) for each A-orbit rep r and each v with the same B-orbit length; G(A^i r)=B^i v is implicit.
  G(0)=0 by S0 below. G permutes Fix, so G(112)=112 follows by propagation.
- o(r,·): 7 output bits per rep, linked to y in both directions. Bit patterns that are not allowed are
  forbidden. Per-point bits o(x)=B^i o(r) are shared Tseitin XOR chains.
- Bijection: for each B-orbit of values, exactly one y(r,v) with v in it (ALO plus seq-counter AMO),
  plus row ALO. Injectivity within an orbit is automatic (orbit lengths match).
- APN: a-reps = 43 representatives of A-orbits on nonzero differences. For each of the 64 pairs
  {x,x^a}: e = 7 XOR bits of G(x)^G(x^a). The clause (e=b) → d(p,b) is one-directional; e=0 is
  forbidden. For each (a-rep, b), a Sinz sequential counter enforces at most bound/2 of d(·,b).
  Restricting to a-reps is lossless: the pairs in cell (A^j a, B^j b) are exactly the A^j-images of
  the pairs in cell (a,b).
- Counts, DU≤2: 2,752 encoded pairs, 5,296 y-vars, 11,022 core vars; **723,833 vars /
  1,515,155 clauses (S0), 1,515,515 (S0–S2)**, 41 MB. DU≤4: 1,067,876 vars / 2,198,140 clauses.

### Symmetry breaking (each step preserves perm + commutation + DU and the earlier steps)
- **S0:** G(0)=G(A0)=B G(0), so G(0) ∈ Fix(B). x ↦ G(x)+G(0) still commutes (B is linear and fixes
  G(0)) and has the same DDT.
- **S1 (output, C(B)):** L∘G for L ∈ C(B) commutes and permutes DDT columns, and L(0)=0. Choose L so
  that G(r0) is the minimum of its C(B)-orbit. Here r0=1, and the values allowed for G(r0) are
  {1, 16}: two C(A)-orbits of size 63, namely W\0 and 112+W\0, with W = Im(I+A).
- **S2 (input, Stab_C(A)(r0), order 2880, 10 orbits):** G∘M with M ∈ C(A), M r0 = r0 commutes, permutes
  DDT rows, keeps G(0)=0 and G(r0). Let u(v0) be the least value of the same length outside
  v0's B-orbit (u=4 for v0=1, u=1 for v0=16). Choose M so that G^{-1}(u) is the minimum of its
  Stab-orbit. This gives binary clauses ¬y(r0,v0) ∨ ¬[G(x)=u] for the 118 non-minimal x.
- Smoke test of soundness: the saved DU=4 T3 witness was normalized through S0→S1→S2 using explicit
  group elements and still satisfies the sym-2 CNF (see validation (d)).

### Validation (all SAT models decoded and re-verified independently)
| Instance | Sym | Result | Time |
|---|---|---|---:|
| n=7 class 4 (x^63), DU≤2 | S0–S2 | SAT, verified DU=2 | 0.02 s |
| n=7 class 5 (x^9), DU≤2 | S0–S2 | SAT, verified DU=2 | 0.02 s |
| n=6 class 5 (Dillon), DU≤2 | S0–S2 / S0 | SAT, verified DU=2 | 7.1 / 9.5 s |
| n=6 class 1, class 2 (no, Alg. 1) | S0–S2 / S0 | UNSAT / UNSAT | 0.02 / 0.19 s |
| class 23 DU≤4, free solve | S0–S2 | **UNKNOWN at 1200 s** | — |
| class 23 DU≤4, normalized witness, all 44 orbits as units | S0–S2 | SAT | 0.94 s |
| class 23 DU≤4, witness on first 30 orbits only | S0–S2 | SAT (new model, verified DU=4) | 36 s |
| class 23 DU≤4, witness on first 20 orbits only | S0–S2 | UNKNOWN at 300 s | — |

Item (d) is therefore met only through partial witness cubes. CDCL does not find a DU≤4 model from
scratch within 20 min.

### Measurement (CaDiCaL 4.19.0-toolchain binary; ≤ 8 cores alongside the other agent's C search)
- **Full DU≤2 S0–S2 instance: UNKNOWN at the 1,200 s cap.** No LRAT was produced.
- Cube-and-conquer at depth 2 (G(r0) ∈ {1,16} × the y-value of the next orbit): 246 cubes. A uniform
  sample of 50 (seed 2312) was run with a 300 s cap and 6 parallel: **40 UNSAT and 10 timeouts**.
  Median 0.59 s, max 300.1 s (cap).
  - All 26 sampled cubes with G(r0)=1 were UNSAT in about 0.6 s, i.e. by unit propagation.
  - Explanation (a hand lemma, checked to be consistent with this): for r ∈ W\0, r+Ar+A²r = 0, so
    {0,r,Ar,A²r} is a 2-flat. If G(r) ∈ W, its image {0,v,Bv,B²v} is also a zero-sum quadruple, so
    two pairs share cell (r, v) and the map is not APN. For r ∈ 112+W the quadruple is
    {112,r,Ar,A²r}, which needs G(r) ∈ W. **G must swap W\0 and 112+W\0.** This is a cheap,
    valid extra constraint; it is not yet added as clauses. It halves r0's options to G(r0)=16.
  - G(r0)=16 branch: 14/24 UNSAT (fast), **10/24 timed out at 300 s**.
- Projection: depth 2 is too shallow. A lower bound for the G(r0)=16 half is about
  (10/24)·123·300 s ≈ 4.3 core-hours, and the true cost is unknown because of the timeouts. **No
  total core-hour projection can be claimed from this sample.**
- Next steps: add the W-swap lemma as units/clauses, go to depth 3 on G(r0)=16 only (≈ 123×~115
  cubes), sample 50 with a 5-min cap, and compare with the C route's T3 projection (4.0e4 core-h).
- No UNSAT for class 23 was obtained and no nonexistence claim is made. This is one route; a second
  independent route would be needed regardless.

## 2026-12-08 (evening): Vera's verdict on class 23, both routes
- **Engine route (Codex):** a two-sided partial lex-leader prunes with input C(A) ≅ GL(3,4) and Frobenius σ, on top of the output kernel. The projection drops from 40,118 to **≈250 core-hours** (Knuth, 3×20k probes).
  - Validation: positive controls are still found (n=7 classes 4 and 5, Dillon); negative controls still give 0.
  - The relaxed-DU suffix trees agree under pruning. All 2,522 first-plane prefixes fall into exactly 32 orbits, and C keeps exactly 32.
  - The soundness argument reads correctly. Every rejection exhibits a group element mapping the full solution to a strictly lex-smaller one under the same order as the other tests, so the global lex-min of each orbit survives.
- **Exhaustive run status:** launched 19:15 EST. The workers DIED at ~19:20, when the agent's session ended and killed its process group. Vera resumed it at 19:50 EST with setsid, using a persistent copy of the binary (`~/apn7-c23-bin/apn7_c23`, sha256 76c8c226…, matches the manifest).
  - Background task `watch-apn7-c23-run` checks every 2 h, resumes if dead, and stops on any solution.
  - Expected wall time ≈ 21 h on 12 workers. **NOT complete; no claim.**
- **SAT route (Claude):**
  - Validated encoding: 724k vars / 1.5M clauses.
  - The full instance is unknown at 20 min. Cubes: 40 of 50 UNSAT, 10 timeouts, so no projection is possible.
  - **Structural lemma (informal, checked by Vera):** for 0 ≠ r ∈ W = ker(I+A+A²), the set {0, r, Ar, A²r} is a 2-dim subspace (r+Ar+A²r = 0).
    - If G(r) ∈ W, the four images also sum to 0, which violates APN (no 2-flat sums to 0).
    - Hence G swaps W\{0} with (112+W)\{112}.
    - The engine's DDT check already catches this at the moment the orbit is assigned (pairs {0,r} and {Ar,A²r} collide), so no engine speedup. Useful for SAT.
    - Likely known in some form (cf. arXiv:2611.18358 Lemma 7 for quadratic functions); we don't claim it.
- **Before any claim if the run completes with 0 solutions:**
  - (1) audit the manifest: every prefix `complete`, partition coverage, total nodes ≈ estimate;
  - (2) get a second independent confirmation. Either the SAT route closes (swap lemma + deeper cubes), or an independent re-implementation re-runs a random sample of prefixes with matching node counts, plus a full rerun if budget allows.

## 2026-12-08 — Phase 1 (C5 general row form in Lean), branch `apn-c5-general`
- New file `SchneewolfMath/APN/OrbitCapacity.lean` (imports `SelfEquivC16`, `Dim6`; no edits to trusted files).
- `iterN f k x` (structural recursion) with `iterN_lt`, `iterN_add`, `iterN_mod` (period reduction), `iterN_comm`
  (`F∘A = B∘F` on `[0,2^n)` lifts to all iterates).
- `orbit_pair_row`: the row form for general `n, F, A, B`, exactly the brief's statement. Hypotheses are unchanged;
  `hA` (A preserves `[0,2^n)`) is used to iterate the commutation, and `B` needs no hypotheses at all.
  Proof: the output difference `F(x⊕a)⊕F x = Bⁱ(F x) ⊕ F x` is nonzero by injectivity, so it lies in `S`;
  APN + `hsep` make these differences pairwise distinct; then list pigeonhole (`nodup_length_le_of_subset`).
- `orbit_diff_mem_of_period`: discharges `hS` from a finite check over `i < p` when `B^[p] = id`.
- `no_apn_perm_dim7_bbl_class16_via_row`: re-derived from `orbit_pair_row`, reusing `c16Pairs`, `c16W`, `c16Pairs_spec`,
  `c16_diff_mem`, `c16Pairs_sep`, `bblN7C16_pow5`. The original theorem is untouched.
- Non-vacuity: `cube3_frobenius_row` uses F = `cube3Table` (x³ on F₂[X]/(X³+X+1)) and
  A = B = `frob3Table = [0,1,4,5,6,7,2,3]` (x²). Commutation (`cube3_frob3_comm`), order 3 (`frob3_order3`) and
  `frob3_isHom` are checked by `decide`. With a = 6, the pairs (2,1), (3,1) and S = [2,4,6] = Im(I+Frob)\{0}, it gives 2 ≤ 3.
- Build: `lake build SchneewolfMath.APN.OrbitCapacity` took 14 s wall and 1.37 GB max RSS, including rebuilding the
  `Dim6` deps. The file alone takes < 1 s. Axioms `[propext, Classical.choice, Quot.sound]`. It is in the CI headlines.
- Summed form (Σ C(|O|,2) ≤ (2^{rA}−1)(2^{rB}−1)) was not attempted: it needs orbit/Finset machinery that we don't have
  without Mathlib.
