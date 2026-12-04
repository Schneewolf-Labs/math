import SchneewolfMath.BusyBeaver.BB4.Part075C00899Check001
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part075
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part075
