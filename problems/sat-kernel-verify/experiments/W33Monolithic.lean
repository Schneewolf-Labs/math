import SchneewolfMath.Sat.VdW3Encoding
import SchneewolfMath.Sat.Certificates.W33

namespace SchneewolfMath.Sat

/-- Exact agreement with the external input, including variable/clause order. -/
theorem w33_cnf_eq : encodeVdW3_3 27 = w33Cnf := by decide +kernel

set_option maxHeartbeats 0 in
/-- The entire RUP refutation is checked by one kernel reduction. -/
theorem w33_27_unsat : (encodeVdW3_3 27).Unsat := by
  rw [w33_cnf_eq]
  exact checkRup_sound w33Cnf w33Proof (by decide +kernel)

theorem vdw3_3_upper : ForcesMonoAP3 27 := encodeVdW3_3_sound 27 w33_27_unsat

end SchneewolfMath.Sat
