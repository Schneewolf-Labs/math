import SchneewolfMath.Sat.VdW35Cubes.Cover
import SchneewolfMath.Sat.VdW35Cubes.Leaf000
import SchneewolfMath.Sat.VdW35Cubes.Leaf001
import SchneewolfMath.Sat.VdW35Cubes.Leaf002
import SchneewolfMath.Sat.VdW35Cubes.Leaf003

namespace SchneewolfMath.Sat

theorem vdw35Cubes_unsat : vdw35CubesCnf.Unsat := by
  apply cubeAndConquer_sound vdw35CubesCnf vdw35CubesCubes ?_ vdw35CubesCover_unsat
  intro cube hc
  simp only [vdw35CubesCubes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact vdw35CubesLeaf000_unsat
  · exact vdw35CubesLeaf001_unsat
  · exact vdw35CubesLeaf002_unsat
  · exact vdw35CubesLeaf003_unsat

end SchneewolfMath.Sat
