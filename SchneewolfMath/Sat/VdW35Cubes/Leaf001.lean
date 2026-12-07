import SchneewolfMath.Sat.VdW35Cubes.Input
import SchneewolfMath.Sat.VdW35Cubes.Leaf001Data

namespace SchneewolfMath.Sat

theorem vdw35CubesLeaf001_cnf_eq : (vdw35CubesCnf ++ cubeClauses vdw35CubesCube001) = vdw35CubesLeaf001Cnf := by decide +kernel

set_option maxHeartbeats 0 in
theorem vdw35CubesLeaf001_unsat : (vdw35CubesCnf ++ cubeClauses vdw35CubesCube001).Unsat := by
  rw [vdw35CubesLeaf001_cnf_eq]
  exact checkRup_sound vdw35CubesLeaf001Cnf vdw35CubesLeaf001Proof (by decide +kernel)

end SchneewolfMath.Sat
