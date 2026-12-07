import SchneewolfMath.Sat.VdW35Cubes.Input
import SchneewolfMath.Sat.VdW35Cubes.Leaf003Data

namespace SchneewolfMath.Sat

theorem vdw35CubesLeaf003_cnf_eq : (vdw35CubesCnf ++ cubeClauses vdw35CubesCube003) = vdw35CubesLeaf003Cnf := by decide +kernel

set_option maxHeartbeats 0 in
theorem vdw35CubesLeaf003_unsat : (vdw35CubesCnf ++ cubeClauses vdw35CubesCube003).Unsat := by
  rw [vdw35CubesLeaf003_cnf_eq]
  exact checkRup_sound vdw35CubesLeaf003Cnf vdw35CubesLeaf003Proof (by decide +kernel)

end SchneewolfMath.Sat
