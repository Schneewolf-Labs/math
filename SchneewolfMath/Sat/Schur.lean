import SchneewolfMath.Sat.SchurLower
import SchneewolfMath.Sat.Certificates.Schur45Input

namespace SchneewolfMath.Sat

/-- Exact external input, ready for the later certificate run at 45. -/
theorem schur45_cnf_eq : encodeSchur 45 = schur45Cnf := by decide +kernel

/-- Conditional upper bound only: no UNSAT certificate at 45 is supplied here. -/
theorem schur4_upper_of_unsat : (encodeSchur 45).Unsat →
    ∀ coloring : Fin 45 → Fin 4, HasMonoSchur coloring := encodeSchur_sound 45

end SchneewolfMath.Sat
