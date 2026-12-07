import SchneewolfMath.Sat.Certificates.Php43

namespace SchneewolfMath.Sat

-- Twelve variables: 3*p+h+1 for pigeon p in hole h. Four positive
-- occupancy clauses and eighteen pairwise exclusion clauses; no symmetry cuts.
theorem php43_unsat : phpCnf.Unsat :=
  checkRup_sound phpCnf phpProof (by decide +kernel)

end SchneewolfMath.Sat
