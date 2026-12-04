import SchneewolfMath.BusyBeaver.BB4.Part188C03271Check000
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def c3271 : VerifiedNonhalting4 := ⟨c3271M,
  GhostNGram.check_neverHalts c3271M c3271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3271t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part188
