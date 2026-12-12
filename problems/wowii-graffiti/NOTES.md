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

## 2026-12-10 (late afternoon): n = 11 sweep complete; conjecture 399c refuted

### n = 11 sweep, final
All 20 parts exit 0; 1,006,700,565 graphs read, which is the known number of connected graphs
on 11 vertices. Totals in `results/summary_n11.json`, violating graphs in
`results/c402_n11.txt`, `results/c399c_n11.txt`, `results/c389af_n11.txt`.
- 402: 555 violating graphs (all 555 re-confirmed by `scripts/check402.py`). Known since
  2026-12-08 (evanmroche/graffiti-lean); see above.
- **399c: exactly 2 violating graphs.** New as far as we can tell; see below.
- 389a floor variant: 613 violating graphs (C checker only; a rounding variant, not the
  register's wording).
- 84, 180, 190, 199, 298, 384b, 389a ceil variant, 392f, 418b, 434d, 434e: 0 violations on
  every connected graph with n <= 11. (389a main needs 4 | n: untested beyond n = 8.)

### Conjecture 399c is false (status: lean-verified for the 11-vertex counterexample)
Register wording (UHD `conjectures.json`, fetched 2026-12-10, status open, no pending review):
"If G is a connected graph on n > 2 vertices, then γ_2 ≤ (2/3)WP(G) + 2|M|, where M is the
set vertices of minimum local independence." Def 113: WP(G) is the largest k with
k + d_k ≤ n for the nondecreasing degree sequence d_1 ≤ ... ≤ d_n. Def 4: local independence
λ(v) = α(G[N(v)]). Def 90: γ_2 = 2-domination number.

Plain picture: WP counts "how many low-degree vertices there are", and it is known that
γ_2 ≤ WP + 1 (DeLaViña–Pepper 2012, via α_2). The conjecture tries to pay only 2/3 of WP and
make up for it with 2|M|. But |M| can be 1: hang a single pendant vertex somewhere and it is
the only vertex whose neighbourhood has independence number 1. Then the right side is
(2/3)WP + 2, and any graph with γ_2 = WP (or WP + 1) and WP large enough breaks it.

- **Smallest counterexamples: 11 vertices, exactly two of them** (exhaustive: none on
  n ≤ 10, two on n = 11):
  - `J?bMT]nneZ_`: 31 edges, degrees [1,3,3,6,7,7,7,7,7,7,7], WP = 4, M = {3},
    γ_2 = 5 > 14/3.
  - `J?AAD?c{Ds?`: 15 edges, degrees [1,2,2,2,2,2,2,4,4,4,5], WP = 7, M = {4},
    γ_2 = 7 > 20/3.
  Checked three ways: C checker (`wowii_check.c`, from the Lean statement), stand-alone
  `scripts/check399c.py` (from the register wording), and Lean.
- **Lean:** `lean/Wowii399c.lean`, theorem `conjecture399c_false`: the negation of the
  formal-conjectures statement `conjecture399c` (body copied character for character;
  `IsKDominating`, `kDominationNumber`, `degreeSequence`, `indepNeighborsCard` copied verbatim
  from formal-conjectures @ e45e048, no deviations), witness graph `J?bMT]nneZ_`.
  `lean/check.sh`: compiles in ~6 s, axioms [propext, Classical.choice, Quot.sound], no
  native_decide. Vera's audit: statement shape read; copied definitions compared with the
  source lines; adjacency in the Lean file equals the graph6 decode; independent compile with
  `#check` / `#print axioms` gives the same axioms.
  Caveats: compiled against the Mathlib of ~/Projects/grh-corollaries (Lean v4.35.0), NOT
  inside the formal-conjectures repo; quantifies over `α : Type` (enough, the witness is
  `Fin 11`). Proof by Codex; Claude's parallel attempt proved the three facts but did not
  finish the final assembly (kept in history at 8837c16).
- **Infinite family (status: informal proof + brute force for k ≤ 6).** H_k: cocktail-party
  graph on pairs {x_i, y_i}, i < k (x_i, y_i non-adjacent, everything else in Q adjacent);
  u_i adjacent to x_i and y_i; one pendant p at x_0. n = 3k + 1.
  - Degrees: p 1; u_i 2; x, y 2k − 1 (x_0: 2k). So WP = k + 2.
  - λ(p) = 1, λ(u_i) = 2 (x_i, y_i non-adjacent), λ(x), λ(y) ≥ 3. So M = {p} for k ≥ 2.
  - γ_2 = k + 2: p is forced; each triple {u_i, x_i, y_i} needs u_i or both x_i, y_i; taking
    exactly one vertex per triple means all u_i, and then x_j (j ≥ 1) sees only u_j. So
    ≥ k + 2, and {p, x_0, y_0, u_1, ..., u_{k−1}} works.
  - Violation iff k + 2 > (2/3)(k + 2) + 2 iff k ≥ 5 (n = 16); the gap (k + 2)/3 − 2 is
    unbounded.
  - `scripts/family399c.py k...` prints graph6; `check399c.py` gives WP = γ_2 = k + 2,
    M = {p} for k = 2..6, violations at k = 5, 6. 
- **Prior work searched 2026-12-10:** GitHub code search for `conjecture399c`, `Wowii399c`,
  `Wowii399`, `wowii-399`; formal-conjectures PRs and issues mentioning 399c (only the PR
  that added the statement); web search; MarkClaf/wowii-results, evanmroche/graffiti-lean,
  creelie/eCY, 791107689/AI-Assisted-Mathematics listings (no 399c). Nothing found. This is
  "not found", not proof of priority; the list is being worked by many agents right now.
- **Not done / needs Nina:** nothing is published. Options: PR to
  google-deepmind/formal-conjectures (mark 399c refuted, link the Lean file), a note to
  DeLaViña for the register, a small public repo. Before a PR the Lean file should be
  compiled inside formal-conjectures itself. Note for merging to main: the repo CI checks
  theorem names cited in `claims/*.md`; this problem has no claim files yet, and the Lean
  file needs Mathlib, which the main repo does not have, so it must stay outside the
  `SchneewolfMath/` build.
