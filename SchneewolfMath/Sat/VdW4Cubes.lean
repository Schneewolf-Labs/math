import SchneewolfMath.Sat.VdW4Encoding
import SchneewolfMath.Sat.VdW35Cubes.Assembly

namespace SchneewolfMath.Sat

/-- A fresh exact-input bridge; no import of the earlier upper-bound proof. -/
theorem vdw35Cubes_cnf_eq : encodeVdW2_4 35 = vdw35CubesCnf := by decide +kernel

/-- A second, independent proof: four leaf RUP certificates and one cover RUP
certificate, composed entirely in the kernel. -/
theorem vdw2_4_35_unsat_via_cubes : (encodeVdW2_4 35).Unsat := by
  rw [vdw35Cubes_cnf_eq]
  exact vdw35Cubes_unsat

theorem vdw2_4_upper_via_cubes : ForcesMonoAP4 35 :=
  encodeVdW2_4_sound 35 vdw2_4_35_unsat_via_cubes

end SchneewolfMath.Sat
