namespace SchneewolfMath

/-- `sumOdds n` is the sum of the first `n` odd numbers, `1 + 3 + ⋯ + (2n - 1)`.
Defined by structural recursion: `sumOdds 0 = 0` and
`sumOdds (n+1) = sumOdds n + (2n + 1)`. -/
def sumOdds : Nat → Nat
  | 0 => 0
  | n + 1 => sumOdds n + (2 * n + 1)

/-- The sum of the first `n` odd numbers is `n²`. -/
theorem sumOdds_eq_sq (n : Nat) : sumOdds n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    -- Inductive step: sumOdds (n+1) = n*n + (2n + 1), and
    -- (n+1)*(n+1) expands to n*n + n + n + 1. With `n*n` treated as an
    -- atom, the remaining goal is linear and `omega` closes it.
    rw [sumOdds, ih, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

example : sumOdds 0 = 0 := rfl
example : sumOdds 5 = 25 := by decide
example : sumOdds 10 = 100 := rfl

end SchneewolfMath
