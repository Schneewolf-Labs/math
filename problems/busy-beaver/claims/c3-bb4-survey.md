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
