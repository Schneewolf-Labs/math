# C3: four-state TNF computational survey

**Status:** `tested`.

Python survey of the 4-state TNF tree in the current Lean conventions:
**56,927,744 leaves, maximum observed halting time 107, and 8,472 leaves
undecided by the existing deciders**.

The 2,996,197 branch nodes use all 20 actions and partition all
25,600,000,000 total transition tables. Nonhalting verdicts use the all-live
shortcut, the radius-1/64-pop abstract invariant, or independently checked
history-2 3-gram certificates. The supplied champion halts in 107 steps.
The full histogram, verdicts, represented-table weights and timings are in
[bb4_survey.json](../bb4_survey.json); the complete unresolved list is in
[bb4_undecided.txt](../bb4_undecided.txt). See [NOTES](../NOTES.md) for parameters,
provenance and limitations of the recorded comparison checker.

The detached survey completed with exit status zero. The script's `--selftest`
reproduces the established BB2/BB3 cross-checks and champion runtime.
This claim does **not** assert that all four-state machines have been decided,
and does not upgrade `BB(4) = 107` to a Lean-verified upper bound. No Lean changes
are part of this milestone.

The phase-3b follow-up is also **`tested`**: the reduced Python TNF has
858,909 leaves and matches the released Coq-BB5 leaf set and halting partition
exactly. The baseline with cycle comparison leaves 232 unresolved; longer
cycle simulation and tuned fixed/LRU-history n-grams reduce this to two.
Thus **858,907 of the 858,909 reduced leaves receive local Python verdicts**,
with maximum observed halting time 107. The two unresolved leaves are exactly
the published REPWL cases, but external classifications are not imported as
local proofs. See [bb4_tnf2.json](../bb4_tnf2.json) and
[bb4_tnf2_remaining.txt](../bb4_tnf2_remaining.txt).

The reductions require runtime-preserving halt normalization, state renaming,
reflection, and generic all-live pruning lemmas in a later Lean port; their
precise obligations and computational checks are documented in NOTES.
