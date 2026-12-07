import SchneewolfMath.Sat.VdW35Cubes.Input
import SchneewolfMath.Sat.VdW35Cubes.Leaf000Data

namespace SchneewolfMath.Sat

theorem vdw35CubesLeaf000_cnf_eq : (vdw35CubesCnf ++ cubeClauses vdw35CubesCube000) = vdw35CubesLeaf000Cnf := by decide +kernel

set_option maxHeartbeats 0 in
theorem vdw35CubesLeaf000_unsat : (vdw35CubesCnf ++ cubeClauses vdw35CubesCube000).Unsat := by
  rw [vdw35CubesLeaf000_cnf_eq]
  exact checkRup_sound vdw35CubesLeaf000Cnf vdw35CubesLeaf000Proof (by decide +kernel)

end SchneewolfMath.Sat
