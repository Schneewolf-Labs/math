/-- The equation `a² = 2b²` has only the zero solution in natural numbers. -/
theorem sqrt2_irrational (a b : Nat) (h : a * a = 2 * (b * b)) : a = 0 ∧ b = 0 := by
  by_cases ha : a = 0
  · exact ⟨ha, by simpa [ha, Nat.mul_eq_zero] using h.symm⟩
  -- An odd square is odd, so `a` must be even.
  have ha_even : a % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one a with ha_even | ha_odd
    · exact ha_even
    · have hmod := congrArg (fun n : Nat => n % 2) h
      simp [Nat.mul_mod, ha_odd] at hmod
  obtain ⟨c, hac⟩ : ∃ c, a = 2 * c := ⟨a / 2, by omega⟩
  subst a
  -- Cancel a factor of two to obtain the same equation for `(b, c)`.
  have hscaled : 2 * (2 * (c * c)) = 2 * (b * b) := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm] using h
  have hsmaller : b * b = 2 * (c * c) :=
    (Nat.mul_left_cancel (by decide) hscaled).symm
  obtain ⟨hb, hc⟩ := sqrt2_irrational b c hsmaller
  simp [hb, hc]
termination_by a + b
decreasing_by omega
