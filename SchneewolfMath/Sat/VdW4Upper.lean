import SchneewolfMath.Sat.VdW4Encoding
import SchneewolfMath.Sat.Certificates.VdW35

namespace SchneewolfMath.Sat

/-- The external input, including its variable and clause order, is exactly
the verified encoder's output. -/
theorem vdw35_cnf_eq : encodeVdW2_4 35 = vdw35Cnf := by decide +kernel

set_option maxHeartbeats 0 in
/-- One monolithic kernel reduction checks all 477 RUP additions. The text LRAT
file has 637 records, including 160 deletion records ignored by the checker. -/
theorem vdw2_4_35_unsat : (encodeVdW2_4 35).Unsat := by
  rw [vdw35_cnf_eq]
  exact checkRup_sound vdw35Cnf vdw35Proof (by decide +kernel)

theorem vdw2_4_upper : ForcesMonoAP4 35 := encodeVdW2_4_sound 35 vdw2_4_35_unsat

end SchneewolfMath.Sat
