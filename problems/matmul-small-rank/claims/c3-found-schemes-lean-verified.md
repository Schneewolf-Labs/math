# C3: Schemes found by the flip-graph search are kernel-verified in Lean

- **Status:** `lean-verified`, for each of C3.1–C3.7 separately.
- **Dependencies:** C1 (`checkBrent_sound`, `checkBrentMod_sound` in `SchneewolfMath/MatMul.lean`) and C2 (the search that produced them).
- **Provenance rule.** Every scheme was produced by `scripts/flipgraph.py`, an F₂ search starting from the standard algorithm. Int schemes were then lifted by `scripts/lift.py`. `scripts/to_lean.py` generated the Lean files from the JSON in `../runs/`. None were entered or edited by hand. `scripts/reproduce.sh` regenerates all of them. Each file's docstring records the JSON path, its sha256 prefix, the seed, the flip count and the git commit of the search code.
- **Statements.** All of these live in namespace `SchneewolfMath.MatMulSchemes`, in files `SchneewolfMath/MatMulSchemes/<Module>.lean`. Each Int theorem is `∀ (A : Matrix n m) (B : Matrix m p), runScheme s A B = matMul A B`, proved as `checkBrent_sound s s_ok` with `s_ok : checkBrent s = true := by decide +kernel`. The F₂ theorem is `∀ A B i j, 2 ∣ runScheme s A B i j - matMul A B i j`, proved as `checkBrentMod_sound 2 s s_ok`.

  | ID | Theorem | Format, rank | Ring | Module | Kernel check time* |
  |---|---|---|---|---|---|
  | C3.1 | `scheme_2x2x2_r7_int_correct` | ⟨2,2,2⟩, 7 | Int | `Scheme2x2x2R7Int` | < 0.5 s |
  | C3.2 | `scheme_2x2x3_r11_int_correct` | ⟨2,2,3⟩, 11 | Int | `Scheme2x2x3R11Int` | < 1 s |
  | C3.3 | `scheme_2x3x3_r15_int_correct` | ⟨2,3,3⟩, 15 | Int | `Scheme2x3x3R15Int` | ~1.5 s |
  | C3.4 | `scheme_3x3x3_r23_int_correct` | ⟨3,3,3⟩, 23 | Int | `Scheme3x3x3R23Int` | ~4 s (2.4 s idle) |
  | C3.5 | `scheme_3x3x3_r23_f2_correct` | ⟨3,3,3⟩, 23 | F₂ (mod 2) | `Scheme3x3x3R23F2` | ~4 s (2.5 s idle) |
  | C3.6 | `scheme_2x3x4_r20_int_correct` | ⟨2,3,4⟩, 20 | Int | `Scheme2x3x4R20Int` | ~3 s |
  | C3.7 | `scheme_3x3x4_r29_int_correct` | ⟨3,3,4⟩, 29 | Int | `Scheme3x3x4R29Int` | ~8.4 s (5.0 s idle) |

  \* This is the wall time of `lake env lean` on the single file, including elaboration. It was measured while 20 search processes were running on the same machine.

  Note on C3.5: this F₂ scheme (seed 1) provably has **no** integer lift with the same support, because its Z₂→Z₄ Hensel system is inconsistent. So it is genuinely an F₂ certificate. C3.4 is a different rank-23 scheme (seed 3). All Int schemes have coefficients in {−1, 0, 1}.
- **Evidence (2026-12-01):**
  - `./scripts/verify_lean.sh` → `OK: lake build passed with zero sorry/admit and no custom or non-standard axioms.` It took 6.9 s on an idle machine with all seven scheme modules rebuilt (1.6 s cached). Idle per-file times: C3.4 2.4 s, C3.5 2.5 s, C3.7 5.0 s.
  - `#print axioms`: `scheme_3x3x3_r23_int_correct`, `scheme_3x3x3_r23_f2_correct` and `scheme_2x2x2_r7_int_correct` depend on `[propext, Quot.sound]`. `scheme_3x3x3_r23_int_ok` depends on no axioms.
  - Negative controls, run in a scratch file and not committed:
    - Flipping one sign in the generated ⟨3,3,3⟩ Int scheme gives `checkBrent … = false` and `checkBrentMod 2 … = true` (both by `decide +kernel`).
    - `checkBrent scheme_3x3x3_r23_f2 = false`: the F₂ scheme is not an integer scheme as written.
- **Scope:** correctness of these particular schemes only. Nothing here is a lower bound, and nothing is a new record.
