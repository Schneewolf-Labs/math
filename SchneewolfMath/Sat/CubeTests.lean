import SchneewolfMath.Sat.CubeAndConquer

namespace SchneewolfMath.Sat

-- The empty cube covers everything; an empty cube list covers nothing.
example : (negatedCubes [[]]).Unsat :=
  checkRup_sound _ [([], [0])] (by decide +kernel)

example : ¬ (negatedCubes []).Unsat := by
  intro h
  exact h (fun _ => false) (by simp [satisfies, negatedCubes])

-- An omitted branch leaves an explicit uncovered assignment.
example : ¬ (negatedCubes [[(1, true)]]).Unsat := by
  intro h
  apply h (fun _ => false)
  simp [satisfies, negatedCubes, negateCube, Lit.neg, Clause.Holds, Lit.Holds]

-- Contradictory cubes may refute leaves, but do not establish a cover.
example : ¬ (negatedCubes [[(1, true), (1, false)]]).Unsat := by
  intro h
  apply h (fun _ => false)
  simp [satisfies, negatedCubes, negateCube, Lit.neg, Clause.Holds, Lit.Holds]

example : checkRup (negatedCubes [[(1, true)], [(1, false)]])
    [([], [0, 1])] = true := by decide +kernel

-- Reusing that cover proof after dropping a branch must fail.
example : checkRup (negatedCubes [[(1, true)]])
    [([], [0, 1])] = false := by decide +kernel

end SchneewolfMath.Sat
