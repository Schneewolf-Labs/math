/-!
# APN permutations: trusted definitions

TRUSTED STATEMENT FILE. Every headline theorem about APN functions is stated
in terms of these definitions, so changes need a human audit.

Vectors of `𝔽₂ⁿ` are encoded as naturals `0 ≤ x < 2^n`, and vector addition is
bitwise XOR (`^^^`). A function `F : 𝔽₂ⁿ → 𝔽₂ⁿ` is a `Nat → Nat` that we only
look at on `[0, 2^n)`.

* `IsPermOn n F`: `F` maps `[0,2^n)` injectively into itself, so it restricts
  to a bijection of that finite set.
* `IsAPN n F`: for every nonzero difference `a`, the equation
  `F (x ⊕ a) ⊕ F x = b` has at most the two "forced" solutions `x` and `x ⊕ a`.
  Equivalently, every off-zero entry of the difference distribution table is
  at most 2, i.e. differential uniformity 2 (Nyberg).
-/

namespace SchneewolfMath.APN

/-- `F` restricts to a permutation of `{0, …, 2^n - 1}` (injective self-map of
a finite set). -/
def IsPermOn (n : Nat) (F : Nat → Nat) : Prop :=
  (∀ x, x < 2 ^ n → F x < 2 ^ n) ∧
  (∀ x y, x < 2 ^ n → y < 2 ^ n → F x = F y → x = y)

/-- `F` is almost perfect nonlinear on `𝔽₂ⁿ`: for `a ≠ 0`, two inputs with the same
derivative value `F (x ⊕ a) ⊕ F x` are equal or differ by `a`. -/
def IsAPN (n : Nat) (F : Nat → Nat) : Prop :=
  ∀ a x y, 0 < a → a < 2 ^ n → x < 2 ^ n → y < 2 ^ n →
    F (x ^^^ a) ^^^ F x = F (y ^^^ a) ^^^ F y → y = x ∨ y = x ^^^ a

end SchneewolfMath.APN
