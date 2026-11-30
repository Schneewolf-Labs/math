namespace SchneewolfMath

/-!
# Goldbach's "other conjecture" is false: 5777

Goldbach (1752) conjectured that every odd composite `n` can be written as
`n = p + 2k²` with `p` prime and `k ≥ 1`. The number `5777 = 53 · 109` is a
counterexample (Stern, 1856).

Proof strategy (fully kernel-checked; no compiled-code evaluation):
* `k ≥ 54` is impossible since `2·54·54 = 5832 > 5777`.
* For `1 ≤ k ≤ 53`, a Bool checker `allK` (structural recursion) verifies that
  `5777 - 2k²` has a nontrivial divisor `≤ 80`; `allK 53 = true` is closed by
  `decide`, and the checker is proved sound.
-/

/-- Textbook primality: at least 2, and the only divisors are 1 and itself. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ m : Nat, m ∣ p → m = 1 ∨ m = p

/-- A nontrivial divisor `d` (with `1 < d < m`) rules out primality of `m`. -/
theorem not_prime_of_dvd (d m : Nat) (h1 : 1 < d) (h2 : d < m) (hd : d ∣ m) :
    ¬ IsPrime m := by
  intro hp
  rcases hp.2 d hd with h | h <;> omega

/-- `hasFactor m f` is `true` iff some `d` with `1 < d ≤ f`, `d < m` divides `m`.
Structural recursion on the fuel `f`, so the kernel can unfold it. -/
def hasFactor (m : Nat) : Nat → Bool
  | 0 => false
  | d + 1 => (decide (1 < d + 1) && decide (d + 1 < m) && m % (d + 1) == 0) || hasFactor m d

theorem hasFactor_sound (m : Nat) :
    ∀ f, hasFactor m f = true → ∃ d, 1 < d ∧ d < m ∧ d ∣ m := by
  intro f
  induction f with
  | zero => intro h; simp [hasFactor] at h
  | succ d ih =>
    intro h
    simp only [hasFactor, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · exact ⟨d + 1, h1, h2, Nat.dvd_of_mod_eq_zero h3⟩
    · exact ih h

theorem not_prime_of_hasFactor (m f : Nat) (h : hasFactor m f = true) : ¬ IsPrime m := by
  obtain ⟨d, h1, h2, hd⟩ := hasFactor_sound m f h
  exact not_prime_of_dvd d m h1 h2 hd

/-- `allK n` checks that `5777 - 2k²` has a small nontrivial factor for every
`1 ≤ k ≤ n`. -/
def allK : Nat → Bool
  | 0 => true
  | k + 1 => hasFactor (5777 - 2 * (k + 1) * (k + 1)) 80 && allK k

theorem allK_sound : ∀ n, allK n = true →
    ∀ k, 1 ≤ k → k ≤ n → hasFactor (5777 - 2 * k * k) 80 = true := by
  intro n
  induction n with
  | zero => intro _ k hk1 hk2; omega
  | succ n ih =>
    intro h k hk1 hk2
    simp only [allK, Bool.and_eq_true] at h
    by_cases hk : k = n + 1
    · subst hk; exact h.1
    · exact ih h.2 k hk1 (by omega)

theorem allK_53 : allK 53 = true := by decide

theorem goldbach_other_counterexample_5777 :
    5777 % 2 = 1 ∧ 53 * 109 = 5777 ∧ ¬ IsPrime 5777 ∧
    ∀ k : Nat, 1 ≤ k → 2 * k * k < 5777 → ¬ IsPrime (5777 - 2 * k * k) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · exact not_prime_of_dvd 53 5777 (by decide) (by decide) ⟨109, by decide⟩
  · intro k hk1 hk2
    have hk53 : k ≤ 53 := by
      apply Classical.byContradiction
      intro hk
      have h54 : 54 ≤ k := by omega
      have : 2 * 54 * 54 ≤ 2 * k * k := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h54) h54
      omega
    exact not_prime_of_hasFactor _ 80 (allK_sound 53 allK_53 k hk1 hk53)

theorem goldbach_other_conjecture_false :
    ¬ (∀ n : Nat, n % 2 = 1 → 1 < n → ¬ IsPrime n →
        ∃ p k : Nat, IsPrime p ∧ 1 ≤ k ∧ n = p + 2 * k * k) := by
  intro h
  obtain ⟨h1, -, hnp, hall⟩ := goldbach_other_counterexample_5777
  obtain ⟨p, k, hp, hk, hn⟩ := h 5777 h1 (by decide) hnp
  have hp2 : 2 ≤ p := hp.1
  generalize ht : 2 * k * k = t at hn
  have hlt : t < 5777 := by omega
  have hpeq : p = 5777 - t := by omega
  subst hpeq
  have := hall k hk (by rw [ht]; exact hlt)
  rw [ht] at this
  exact this hp

end SchneewolfMath
