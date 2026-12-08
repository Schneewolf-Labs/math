# C3: every tree on at most eight vertices is graceful, kernel-only

- **Status:** `lean-verified`, **N = 8**, Lean 4.19.0; no Mathlib, custom axioms, or compiled proof shortcuts.
- **Exact statement**, in namespace `SchneewolfMath.Graceful`:

  ```lean
  theorem every_tree_graceful_le_N :
      ∀ n ≤ 8, ∀ par : ParentArray n, TreeIsGraceful par
  ```

- **Named milestones:** `every_tree_graceful_le_6` (committed first) , `every_tree_graceful_le_7`, and `every_tree_graceful_le_8`; `allTrees_graceful` is the explicitly parameterized form.
- **Definitions:** `SchneewolfMath/Graceful/Defs.lean`. A parent array is built from the singleton root by attaching each new vertex to any earlier vertex. Zero vertices has a separate empty constructor. `IsGracefulLabeling` requires bijections from vertices onto 0..n−1 and from nonroot-indexed edge differences onto 1..n−1.
- **Coverage:** `allParentArrays_complete` proves, for arbitrary n and every parent array, membership in the structural enumeration. The counts at n = 1..7 are 1, 1, 2, 6, 24, 120, 720, or (n−1)! (874 arrays total; one additional empty case). `parentArray_counts_le_6` and `parentArray_counts_le_7` also kernel-check these sizes. Counts are receipts, not coverage assumptions.
- **Checker:** `checkGraceful_iff` characterizes the mathematical predicate; `checkGraceful_sound` and `checkCertificates_sound` lift Boolean checks to existence of a graceful labeling. The table checker pairs every enumerated array with exactly one row, checking the key, label length, and labeling. Missing, extra, malformed, and incorrect rows are rejected.
- **Certificates:** `SchneewolfMath/Graceful/Certificates6.lean` and `Certificates7.lean`, emitted by `problems/graceful-trees/scripts/gen_parent_arrays.py --max-n 6` and `--max-n 7`. Each row contains list literals; no strings are parsed by the kernel. Each table is proved by `decide +kernel`.
- **Split extension (n=8):** 5,040 arrays in 24 modules of 210 rows, one chunk per five-vertex prefix. `extendBy_partition` proves concatenation structurally, and `chunks8_flatten` identifies it with the complete enumeration. The finite prefix list is checked by `rfl`. `allParentArrays8_graceful` combines chunk soundness with completeness. All n≤8 modules and headlines are hosted-CI enabled. Per-module measurements are in `logs/lean_n8_detached/results.json`; see NOTES for the measured maximum.
- **Axiom audit:** `#print axioms SchneewolfMath.Graceful.every_tree_graceful_le_N` and the completeness/checker lemmas report `[propext, Quot.sound]`, Lean's standard logical foundations. No `Classical.choice` dependency.
- **Tree interpretation:** root any finite nonempty tree and order vertices with each parent before its children (e.g. BFS). The resulting array is covered, and carrying its labeling back preserves every absolute edge difference. This explains the ordinary-tree interpretation. The formal statement uses the parent-array representation directly; no graph-library isomorphism theorem is claimed or required for its enumeration proof.
- **Scope:** complete for n ≤ 8 by construction. C1's computational n ≤ 24 is not upgraded. The full Graceful Tree Conjecture remains C2. Larger formal bounds remain subject to measured certificate-checking cost.
- **Validation:** generator reproducibility; kernel-checked positive and negative controls in `CheckerTests.lean`; `./scripts/verify_lean.sh --ci`. Timing receipts are in `logs/lean_n6.time` and `logs/lean_n7.time`; the notebook records the results and the N=6 checkpoint commit.
