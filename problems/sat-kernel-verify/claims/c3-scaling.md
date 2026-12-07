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
  Cost-partitioned modules for larger certificates remain future work.
- **Novelty:** the values and SAT-to-Lean import are prior work. This result
  demonstrates feasible kernel reduction for this certificate with the small
  structural checker. It is not a controlled benchmark against other checkers.
