import SchneewolfMath.BusyBeaver.BB4.Part138C04975Check079
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c4975 : VerifiedNonhalting4 := ⟨c4975M,
  GhostNGram.check_neverHalts c4975M c4975S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4975t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
