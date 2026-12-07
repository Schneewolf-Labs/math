import SchneewolfMath.Sat.VdW35Cubes.Input
import SchneewolfMath.Sat.VdW35Cubes.CoverData

namespace SchneewolfMath.Sat

theorem vdw35CubesCover_cnf_eq : (negatedCubes vdw35CubesCubes) = vdw35CubesCoverCnf := by decide +kernel

set_option maxHeartbeats 0 in
theorem vdw35CubesCover_unsat : (negatedCubes vdw35CubesCubes).Unsat := by
  rw [vdw35CubesCover_cnf_eq]
  exact checkRup_sound vdw35CubesCoverCnf vdw35CubesCoverProof (by decide +kernel)

end SchneewolfMath.Sat
