# NOTES — wowii-graffiti

## 2026-12-10

- Picked targets from formal-conjectures @ e45e048: WOWII conjectures tagged
  `research open` with no pending-submission note in the file. Conjectures
  with a pending note (111, 133, 137, 157, 169, 177, 183, 189, 356, 392e, 394,
  395a, 40) are skipped: someone already has a proof or counterexample in.
- Prior work: several 2026 papers report WOWII counterexamples, smallest at
  10+ vertices. Expect the survivors to hold for all graphs on <= 10 vertices;
  the interesting range is n = 11 and structured families.
- nauty 2.9.3 built in ~/opt/nauty2_9_3 (`geng -c 7` gives 853).
- Conj 84 (tree >= 2 rad / delta): for delta >= 2 it follows from
  tree >= path >= 2 rad - 1 (Erdős–Saks–Sós) when 2 rad - 1 >= rad, i.e.
  always. So only delta = 1 is open, where it reads tree >= 2 rad.
  Status: informal, not checked against the literature yet.

## 2026-12-10 (afternoon): checkers, exhaustive n <= 10, n = 11 sweep, conjecture 402

### Tooling (all on branch `wowii-c`; Python reference on branch `wowii-py`)
- `scripts/wowii_check.c`: C brute force, graph6 on stdin, n <= 14, `--dump` format documented
  in `scripts/README_c.md`. `scripts/wowii_ref.py` (branch `wowii-py`): independent Python
  reference written from the same Lean statements by a different agent.
- Cross-check: `geng -c n | wowii_check --dump` vs `results/ref_dump_n{3..8}.txt` from the
  Python reference: 0 differing lines on all 12,111 connected graphs with 3 <= n <= 8.
- Mathlib `center` = {u | eccent u = radius}, `ediam` = sup of eccentricities: read in Mathlib
  source (Diam.lean), matches what both checkers assumed for 434d/434e.
- `scripts/wowii_local_search.py` + `wowii_check_stream`: tabu/plateau local search for
  n = 11..14, with a positive control (`test_tree`). Only smoke-tested, no long runs yet.
- Source of truth for original wording: the UHD register JSON
  (`https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json`,
  also `definitions.json`, `comments.json`). Field `substatus: pendingreview` marks submitted
  solutions.

### Results
- **tested**: all 13 targets (84, 180, 190, 199, 298, 384b, 389a + floor/ceil variants, 392f,
  399c, 402, 418b, 434d, 434e) hold on every connected graph with n <= 10
  (`results/summary_n9.txt`, `results/summary_n10.txt`: 261,080 and 11,716,571 graphs,
  0 violations). Trees with 11 <= n <= 14: 0 violations.
- **n = 11 sweep** (`scripts/run_n11.sh`, 20 geng parts, outputs in `results/n11/`): STILL
  RUNNING when this was written (0/20 parts finished). Partial output already shows
  violations of c402 (10 graphs so far) and of c389af, the floor reading of 389a (555 so far).
  No other conjecture has a violation so far. Final counts: read `results/n11/summary_*.txt`
  once all 20 `done_*.txt` files exist.
- **Conjecture 402 is false (refuted, NOT new)**. gamma_2 <= 2(isolates(G[A_delta]) +
  |{v : |N(v) ∩ A_Delta| = 1}| + gamma_t). Ten 11-vertex graphs in
  `results/c402_n11_partial.txt` have gamma_2 = 5 and right side 4. Confirmed two ways: the C
  checker, and `scripts/check402.py` (stand-alone, written from the register wording). The
  Python reference `wowii_ref.py` has not been run on these n = 11 graphs. Example
  `J?ABBDW~Fw?`.
  PRIOR WORK: evanmroche/graffiti-lean, `lean/WOWIIDisproofs/Wowii402.lean`, committed
  2026-12-08, has a Lean disproof with an 11-vertex graph and also says none exists on <= 10
  vertices. So this is an independent rediscovery, two days late. The UHD register still lists
  402 as open.
- Infinite family for 402 (status: **informal**, proof below, not machine-checked, not checked
  against evanmroche's repo for overlap): G_t, t >= 2, on 4t+5 vertices: two non-adjacent
  twins z1, z2 with common neighbourhood W = {c} ∪ {w_j, w_j' : j = 1..t+1}; edges w_j w_j';
  t pendant triangles c a_i a_i'. Then A_delta = the a's (degree 2, each adjacent to its
  partner, so no isolates), A_Delta = {z1, z2} (degree 2t+3 > deg c = 2t+2), every vertex has
  0 or 2 neighbours in A_Delta, gamma_t = 2 via {c, z1}; right side = 4. gamma_2 = t+3:
  every pair {a_i, a_i'} meets D; if z1, z2 ∈ D then c ∈ D or all 2t a's are in D; if some
  z is not in D then every pair {w_j, w_j'} meets D (t+1 >= 3 more). Upper bound
  D = {a_i} ∪ {c, z1, z2}. So the gap gamma_2 − RHS = t − 1 is unbounded.
- 389a floor reading (`conjecture389a.variants.floor`, index max(1, ⌊n/4⌋)) fails at n = 11.
  This is a rounding variant invented in formal-conjectures (the register does not say how to
  round n/4); the ceil reading has slack >= 2 so far and the main statement needs 4 | n
  (first non-trivial test n = 12). Not yet verified independently, not checked for prior work.

### Already settled by others (found while checking prior work; do not spend time here)
- 84: proofs submitted (formal-conjectures PR #8494, ommehta0022/conjecture84-resolution).
- 434a, 434b, 434d, 434e: proved in MarkClaf/wowii-results (Lean).
- 392e/392f for min degree >= 3: formal-conjectures PR #10155 (2026-12-10).
- 199: partial results only (kappa <= 1 case, split graphs); still open.
- Lesson: this list is being worked through by many agents. Search GitHub code for
  `conjecture<N>` and `Wowii<N>` BEFORE spending time on a number.

### Next steps
1. When the n = 11 sweep finishes: collect per-conjecture counts, confirm no violations
   beyond c402 / c389af, re-verify c389af hits with the Python reference.
2. Still without any known resolution after today's check: 180, 190, 298, 384b, 389a (main),
   399c, 418b. Run `wowii_local_search.py` on these at n = 12..14 (many seeds).
3. Check evanmroche/graffiti-lean for the infinite family; if absent it may be worth a note.
4. Merge `wowii-py` and `wowii-c` into `wowii-graffiti`; nothing is pushed yet.
