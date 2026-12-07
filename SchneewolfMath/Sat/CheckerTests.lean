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
