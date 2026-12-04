import SchneewolfMath.BusyBeaver.BB4.Part150C00056Check003
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part150
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part150
