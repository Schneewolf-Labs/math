import SchneewolfMath.BusyBeaver.BB4.Part176C00999Check085
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
