import SchneewolfMath.BusyBeaver.BB4.Part175C00266Check002
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
