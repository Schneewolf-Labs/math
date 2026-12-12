# C3 / C4: exhaustive check on all connected graphs with at most 11 vertices

**Status:** `tested` (2026-12-10). Computational evidence only.

Numbers of connected graphs: 261,080 (n = 9), 11,716,571 (n = 10), 1,006,700,565 (n = 11). The n = 11 total matches the known count, and all 20 parts of the sweep exited cleanly. Totals: `results/summary_n9.txt`, `results/summary_n10.txt`, `results/summary_n11.json`.

| Conjecture | n ≤ 10 | n = 11 | Remark |
|---|---|---|---|
| 84, 180, 190, 199, 298, 384b, 392f, 418b, 434d, 434e | 0 violations | 0 violations | 84, 434d, 434e have since been proved by others |
| 389a, ceil variant | 0 | 0 | |
| 389a, main statement | 0 | not applicable | needs 4 ∣ n; tested at n = 4, 8 only |
| 389a, floor variant | 0 | 613 graphs | a rounding variant from formal-conjectures; C checker only |
| 399c | 0 | 2 graphs | see `c1-conj399c.md` |
| 402 | 0 | 555 graphs | **C3. Known:** evanmroche/graffiti-lean, 2026-12-08 |

**C3, conjecture 402:** γ₂ ≤ 2(isolates(G[A_δ]) + #{v : v has exactly one neighbour of maximum degree} + γ_t). All 555 graphs in `results/c402_n11.txt` have γ₂ = 5 against a right side of 4, re-confirmed by `scripts/check402.py`, written from the register wording. Example: `J?ABBDW~Fw?`. This is an independent rediscovery, two days after the first refutation.

**Trust.** The two checkers agree on all graphs with n ≤ 8. For n = 9, 10, 11 only the C checker ran. Its violations for 399c and 402 were re-checked independently; its "0 violations" verdicts for the other conjectures at n ≥ 9 rest on the C checker alone.
