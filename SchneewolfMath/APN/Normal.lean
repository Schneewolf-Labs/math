import SchneewolfMath.APN.Defs

/-!
# The L4 normal form for dimension 4 (intermediate target, not trusted)

`L4Normal F` is the symmetry-broken shape used by the phase-0 searches:
`F 0..4 = 0,1,2,4,8` and `F 8` is the least of `F 8..15`.

The finite core `dim4_core` proves that no APN permutation is in L4 normal form.
A separate WLOG chain (output translation, output/input linear maps, basis
completion, coset argmin) reduces the headline nonexistence theorem to it.
Neither proof relies on this file being "right"; the definition only has to
match between the two halves.
-/

namespace SchneewolfMath.APN

def L4Normal (F : Nat → Nat) : Prop :=
  F 0 = 0 ∧ F 1 = 1 ∧ F 2 = 2 ∧ F 3 = 4 ∧ F 4 = 8 ∧
  ∀ x, 9 ≤ x → x < 16 → F 8 < F x

end SchneewolfMath.APN
