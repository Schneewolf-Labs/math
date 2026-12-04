import SchneewolfMath.BusyBeaver.BB4.Part138C03275Check002
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c3275 : VerifiedNonhalting4 := ⟨c3275M,
  GhostNGram.check_neverHalts c3275M c3275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3275t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
