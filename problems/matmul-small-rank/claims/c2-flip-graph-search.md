# C2: A flip-graph search reproduces the known small ranks

- **Status:** `conjectured` (next phase; no search code exists yet)
- **Dependencies:** C1 (the verifier `checkBrent` / `checkBrent_sound` and the scheme format in `../README.md`).
- **Statement.** A flip-graph random walk, started from the naive rank-nmp scheme, finds schemes of rank:
  - 7 for ⟨2,2,2⟩;
  - ≤ 23 for ⟨3,3,3⟩;
  - ≤ 47 for ⟨4,4,4⟩ over F₂.

  The method is that of Kauers–Moosbauer, "Flip graphs for matrix multiplication" (2022), recalled from memory and not re-checked: a random walk using "flips" (rank-preserving moves) and "reductions" (rank −1 moves). Every scheme found is emitted as a Lean file in the README format and closed by `checkBrent … = true := by decide +kernel` (or `checkBrentMod 2` for F₂).
- **Success criterion:** each rank above is reached, with a Lean file per scheme that passes `./scripts/verify_lean.sh`.
- **Known feasibility data:** kernel checking of Strassen² (⟨4,4,4⟩, rank 49) with `decide +kernel` takes about 27–39 s, so ⟨4,4,4⟩-sized certificates are affordable (`NOTES.md`).
- **Open design points:**
  - Lifting F₂ schemes to Z (Hensel-style) to get Int-verified schemes.
  - Whether to also prove `checkBrent` over Int for ⟨3,3,3⟩ rank 23 schemes found mod 2.
