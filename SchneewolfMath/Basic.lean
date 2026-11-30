namespace SchneewolfMath

/-- Sanity theorem to verify the Lean 4 toolchain and Lake build pipeline. -/
theorem add_zero_right (n : Nat) : n + 0 = n := by
  rfl

end SchneewolfMath
