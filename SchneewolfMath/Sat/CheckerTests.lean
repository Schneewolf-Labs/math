import SchneewolfMath.Sat.RupChecker

namespace SchneewolfMath.Sat

-- A real conflict, invalid references, nonunit hints, an unfinished proof,
-- and a corrupted sign. These exercise rejection independently of the emitter.
example : checkRup [[(0, true)], [(0, false)]] [([], [0, 1])] = true := by decide +kernel
example : checkRup [[(0, true)]] [] = false := by decide +kernel
example : checkRup [[(0, true)]] [([], [0, 9])] = false := by decide +kernel
example : checkRup [[(0, true), (1, true)]] [([], [0])] = false := by decide +kernel
example : checkRup [[(0, true)]] [([(0, true)], [0])] = false := by decide +kernel
example : checkRup [[(0, true)], [(0, true)]] [([], [0, 1])] = false := by decide +kernel
example : checkRup [[]] [([], [0]), ([], [0])] = false := by decide +kernel

end SchneewolfMath.Sat

namespace SchneewolfMath.Sat

-- Prefix acceptance proves only preservation of models, not a refutation.
example : checkRupPrefix [[(0, true)]] [] = true := by decide +kernel
example : checkRupPrefix [[(0, true)]] [([], [0])] = false := by decide +kernel
example : checkRupPrefix [[(0, true)], [(0, false)]] [([], [0, 1])] = true := by decide +kernel
example : retainClauses [[(0, true)], [(0, false)]] [false, true] = [[(0, false)]] := by
  decide +kernel
example : retainClauses [[(0, true)]] [] = [] := by decide +kernel
example : Cnf.Unsat [[(0, true)], [(0, false)]] := by
  apply checkRupChunk_sound _ [([], [0, 1])] [true, false, false] [[]]
    (by decide +kernel) (by decide +kernel)
  intro a ha
  have h := ha [] (by simp)
  simp [Clause.Holds] at h

end SchneewolfMath.Sat
