# Isomorphism-class enumeration: stopped de-risk experiment

This directory is **outside the active Lean library**. The arbitrary-order
isomorphism equivalence and graceful-invariance proofs are accepted in
`SchneewolfMath/Graceful/Iso.lean`; this attempted canonical enumerator is not
claimed correct. In particular, soundness/completeness of `isoTest`, uniqueness
of representatives, and completeness up to isomorphism have not been proved.

`Canonical.lean` proposes the earliest parent array in structural enumeration
order as each class representative. It searches vertex maps by finite
backtracking, preserving equality and adjacency among assigned vertices and
pruning unequal degrees; each completed map is independently checked for
injectivity, surjectivity, and adjacency preservation/reflection. `classReps`
removes the first representative's class before continuing. Recursion is
structural/fuel-based, with no compiled proof evaluation.

A monolithic count attempt was stopped for memory growth. Separate class-removal
lemmas reduced the work into kernel-checkable stages. Without degree pruning,
the n=6 first stage hit the 3 GiB per-process guard. With degree pruning, all
n≤6 stages passed, and `PartialCounts.lean` assembled the counts
`1, 1, 1, 2, 3, 6` for n=1..6. Its largest headline (`canonical_count_6`) uses
only `propext`. This checks the algorithm's numeric output at those sizes; it
does not prove that the algorithm has exactly one representative per Iso class.

The zero-based n=7 stage 5 (`N7Step5`) hit the guard at 3,169,336 KiB RSS
(limit 3,145,728 KiB); GNU time reports a 3,168,056 KiB peak and 12.13 seconds.
The guard terminated Lean with signal 15 (exit 143). The scheduler's complete
run failed after 82.18 seconds. Stages 0..4, 6, and 10 passed; stages 7..9 and
the final n=7 assembly were not checked. **No count mismatch or mathematical
counterexample was found.** The limit is a chosen resource budget, not a proof
that the approach cannot work with further changes or more memory.

Following the requested stop-on-stall policy, this phase stopped before
completeness and before any canonical graceful theorem. There is no formal
cross-check of a canonical n≤7 theorem against the existing n≤9 theorem.

The untrusted generator uses a rooted-tree string key only to propose the
intermediate lists. Every proposed removal, including negative iso decisions,
is recomputed by `decide +kernel`. The generator's keys and counts are not
trusted by Lean. All 33 generated count/stage sources reproduce byte-for-byte.

To generate the attempted sources without changing the active library:

```bash
python3 problems/graceful-trees/scripts/gen_canonical_counts.py --out /tmp/iso-attempt
python3 problems/graceful-trees/scripts/gen_canonical_counts.py --out /tmp/iso-attempt --check
```

To reproduce the guarded failure, use a **scratch checkout** of this commit:

```bash
python3 problems/graceful-trees/scripts/gen_canonical_counts.py --out SchneewolfMath/Graceful
setsid nohup python3 scripts/build_lean.py --jobs 2 \
  --target SchneewolfMath.Graceful.CanonicalCounts \
  --profile /tmp/iso-count-profile --max-rss-mib 3072 --enforce-rss \
  > /tmp/iso-count-build.log 2>&1 < /dev/null &
```

This deliberately installs unfinished modules in that scratch checkout and can
make its gate fail. The delivered branch keeps them outside the library, so its
CI gate audits only the completed isomorphism work. Receipts are in
`../../logs/lean_iso/`.
