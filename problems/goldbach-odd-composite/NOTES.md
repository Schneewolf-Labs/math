# NOTES — odd composite = p + 2k²

## 2026-11-30 — computational falsification
- Claim: every odd composite n can be written as n = p + 2k², p prime, k ≥ 1.
- `scripts/verify.py 1000000`: checked all 421,502 odd composites in [9, 10^6] (0.2 s).
- **REFUTED.** Exactly two counterexamples up to 10^6: **5777 = 53·109** and **5993 = 13·461**.
  The script prints the full k-table (every n − 2k² factored) for each one, so it can be checked by hand.
- This is Goldbach's "other conjecture" (1752). 5777 and 5993 are its known counterexamples,
  found by M. A. Stern and students in 1856 (from memory; source not re-checked this session).
  The primes not of this form are the "Stern primes" — a separate thing, not counterexamples here.
- Edge note: allowing k = 0 changes nothing for composites (n − 0 = n is not prime).
- Next: Lean statement of the negation, closed by `decide`/`native_decide`-free computation
  (avoid `native_decide`: it adds the `Lean.ofReduceBool` axiom).

## 2026-11-30 — Lean formalization (lean-verified)
- File: `SchneewolfMath/GoldbachOther.lean` (pure Lean 4 v4.19.0, no Mathlib), imported from `SchneewolfMath.lean`.
- Definition: `SchneewolfMath.IsPrime p := 2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p` (textbook).
- Theorems:
  - `SchneewolfMath.goldbach_other_counterexample_5777`:
    `5777 % 2 = 1 ∧ 53 * 109 = 5777 ∧ ¬ IsPrime 5777 ∧ ∀ k, 1 ≤ k → 2*k*k < 5777 → ¬ IsPrime (5777 - 2*k*k)`
  - `SchneewolfMath.goldbach_other_conjecture_false`:
    `¬ (∀ n, n % 2 = 1 → 1 < n → ¬ IsPrime n → ∃ p k, IsPrime p ∧ 1 ≤ k ∧ n = p + 2*k*k)`
- Proof approach:
  - `not_prime_of_dvd`: a divisor `d` with `1 < d < m` refutes `IsPrime m`.
  - `hasFactor m f : Bool` searches divisors `2..f` by *structural* recursion on fuel `f`
    (kernel-unfoldable); `hasFactor_sound` proves it sound.
  - `allK n : Bool` checks `hasFactor (5777 - 2k²) 80` for all `1 ≤ k ≤ n` (structural);
    `allK_sound` proves soundness; `allK_53 : allK 53 = true := by decide` (kernel evaluation, GMP Nat).
    Fuel 80 suffices since every composite ≤ 5775 has a factor ≤ ⌊√5775⌋ = 75.
  - Bound `k ≤ 53`: if `k ≥ 54` then `2*54*54 ≤ 2*k*k` (`Nat.mul_le_mul`), contradicting `< 5777` via `omega`.
  - Corollary: instantiate `n := 5777`; from `IsPrime p` get `p ≥ 2`, so `t := 2k² < 5777` and `p = 5777 - t` (`omega`), then apply the first theorem.
  - `5777` itself: divisor witness `53` with `⟨109, by decide⟩`.
- `./scripts/verify_lean.sh`: exit 0 — "OK: lake build passed with zero sorry/admit and no custom axioms."
- `grep -rn native_decide SchneewolfMath/`: empty. Whole file elaborates in < 1 s.
- `#print axioms` (via `lake env lean /tmp/goldbach_audit.lean`):
  ```
  'SchneewolfMath.goldbach_other_counterexample_5777' depends on axioms: [propext, Classical.choice, Quot.sound]
  'SchneewolfMath.goldbach_other_conjecture_false' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- Not formalized: 5993 (second counterexample) — same machinery would apply (k ≤ 54).
