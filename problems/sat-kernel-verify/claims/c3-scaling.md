# C3: monolithic kernel-only W(2,4) certificate scaling

- **Status:** `tested` for resource use; the instance theorem is `lean-verified`.
- **Dependencies:** C1 and the four-term encoding in C2. No checker changes or
  certificate splitting are needed for this instance.
- **Statement:** `SchneewolfMath.Sat.vdw2_4_35_unsat` kernel-checks the complete
  W(2,4) upper-bound refutation monolithically. The 34,363-byte LRAT file has
  637 records: 477 pure-RUP additions and 160 deletion records, not 637 additions.
- **Evidence:** direct Lean 4.19.0 re-elaboration with warm imports takes
  **35.30 s wall, 33.84 s user, 3,628,804 KiB peak RSS (3.46 GiB)**, exit 0.
  The first successful Lake module build takes 35.14 s and 3,628,280 KiB.
  See [NOTES](../NOTES.md) and the raw GNU-time receipts. These are empirical
  resource measurements, not formal complexity or memory bounds.
- **Limits:** the theorem locally lifts the default heartbeat limit; recursion
  depth is unchanged. No RAT, compaction, or chunk composition was introduced.
  These limits describe the W(2,4) result. Phase 3 introduces proved chunk
  composition and deletion checkpoints for W(3,3).
- **Novelty:** the values and SAT-to-Lean import are prior work. This result
  demonstrates feasible kernel reduction for this certificate with the small
  structural checker. It is not a controlled benchmark against other checkers.

## W(3,3) memory-limit experiment

The 821,461-byte W(3,3) certificate did **not** complete monolithically within
the budget: 644.54 s wall, 630.13 s user, 29,361,628 KiB peak RSS, exit 1 when
the 28 GiB guard stopped Lean. This is a failed measurement, not a verified
monolithic proof. The successful `w33_27_unsat` uses 132 checked prefixes with
at most 1,032 clauses per checkpoint and a 3 GiB guard per checking module.
All 132 chunks passed: 2,405,384 KiB (2.29 GiB) maximum RSS,
624.00 s for the four-worker chunk/database/assembly build. See C4 and the
complete timing/profile receipts in NOTES. Neither the measured
memory nor the generator's cost estimate is a formal complexity bound.
