import SchneewolfMath.Sat.VdW3Encoding
import SchneewolfMath.Sat.Certificates.W33Input
import SchneewolfMath.Sat.W33Chunks.Assembly

namespace SchneewolfMath.Sat

/-- Exact agreement with the external input, including variable/clause order. -/
theorem w33_cnf_eq : encodeVdW3_3 27 = w33Cnf := by decide +kernel

/-- Checked RUP prefixes and deletion checkpoints compose to refute the input. -/
theorem w33_27_unsat : (encodeVdW3_3 27).Unsat := by
  rw [w33_cnf_eq]
  have he : w33Cnf = w33Db000 := by decide +kernel
  rw [he]
  exact w33Chunks_unsat

theorem vdw3_3_upper : ForcesMonoAP3 27 := encodeVdW3_3_sound 27 w33_27_unsat

end SchneewolfMath.Sat
