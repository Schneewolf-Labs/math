import SchneewolfMath.Sat.VdW35Cubes.Input
import SchneewolfMath.Sat.VdW35Cubes.Leaf002Data

namespace SchneewolfMath.Sat

theorem vdw35CubesLeaf002_cnf_eq : (vdw35CubesCnf ++ cubeClauses vdw35CubesCube002) = vdw35CubesLeaf002Cnf := by decide +kernel

set_option maxHeartbeats 0 in
theorem vdw35CubesLeaf002_unsat : (vdw35CubesCnf ++ cubeClauses vdw35CubesCube002).Unsat := by
  rw [vdw35CubesLeaf002_cnf_eq]
  exact checkRup_sound vdw35CubesLeaf002Cnf vdw35CubesLeaf002Proof (by decide +kernel)

end SchneewolfMath.Sat
