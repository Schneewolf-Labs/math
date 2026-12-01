# C4: Record-minus-one flip-graph walks from the catalogue records found no improvement

- **Status:** `tested` (a negative search result at the stated budget only). This is **not** a lower bound and **not** evidence that any record is optimal.
- **Dependencies:** C2 (the flip-graph moves), the hybrid engine `engine/fg` on branch `engine-hybrid` and `engine/import_fmm.py` (catalogue import, `engine/README.md`).
- **Statement.** Record-minus-one flip-graph walks from the catalogue records for ⟨2,5,5⟩, ⟨3,4,5⟩, ⟨3,5,5⟩, ⟨4,4,5⟩, ⟨4,5,5⟩ and ⟨5,5,5⟩ found no improvement (24 runs, ~5×10¹¹ flips total). Every run ended exactly at the record rank.

  | Format | Catalogue record (start rank) | Target | Final rank, seeds 1–4 |
  |---|---:|---:|---|
  | ⟨2,5,5⟩ | 40 | 39 | 40, 40, 40, 40 |
  | ⟨3,4,5⟩ | 47 | 46 | 47, 47, 47, 47 |
  | ⟨3,5,5⟩ | 58 | 57 | 58, 58, 58, 58 |
  | ⟨4,4,5⟩ | 61 | 60 | 61, 61, 61, 61 |
  | ⟨4,5,5⟩ | 76 | 75 | 76, 76, 76, 76 |
  | ⟨5,5,5⟩ | 93 | 92 | 93, 93, 93, 93 |

- **Exact parameters.**
  - Run by Vera on 2026-12-01, 18:42–19:42 UTC, in `~/Projects/fg-hunt2` (**not in this repo**; `SUMMARY.md` there has the details).
  - Engine: the hybrid engine of this branch (`fg-hybrid 1.0`), built at commit `4a3db3e`; binary sha256 `7de7449a…7bc4570`. Ring F₂.
  - Start: the catalogue record scheme from fmm.univ-lille.fr, imported by `import_fmm.py` and reduced mod 2 (`engine/fmm_init/<fmt>.json`), loaded with `--init` (which re-checks every Brent equation mod 2).
  - Command per run: `fg --format N M P --target <record−1> --seed S --init fmm_init/<fmt>.json --restart-after R --time-limit 1800 --quiet --out …`, with R = 0 for seeds 1–2 and R = 2·10⁸ for seeds 3–4. All other options at the engine defaults (`--plus-after 5000 --plus-max 1 --path-limit 1000000 --check-every 10000`, unlimited flips). Up to 12 runs in parallel.
  - 4 seeds × 6 formats = 24 runs, 1800 s each. Median ~20–27 billion flips per run (`meta.flips`), about 5 × 10¹¹ in total.
- **Evidence.**
  - All 24 runs report `reached=0`; each output scheme is identical, as a term multiset, to its starting scheme.
  - An independent naive mod-2 Brent checker (`vcheck.py`) found 0 failures on all 24 outputs.
- **Interpretation.** Evidence, not proof, that these records are local minima for flip-graph walks over F₂ (flips, reductions, plus transitions with `--plus-max 1`) at this budget. It says nothing about other rings, other starting schemes, larger budgets or other search methods.
- **Not shown:** that any of these ranks is optimal over F₂ or any other ring; any lower bound; anything about ⟨2,4,5⟩ (rank-32 record needs ±1/2, not reducible mod 2) or ⟨4,4,4⟩ (rank-48 record needs 1/2, 1/4, 1/8), which were not part of this hunt.
