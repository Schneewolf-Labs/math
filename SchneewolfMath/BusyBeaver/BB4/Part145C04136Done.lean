import SchneewolfMath.BusyBeaver.BB4.Part145C04136Check002
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c4136 : VerifiedNonhalting4 := ⟨c4136M,
  GhostNGram.check_neverHalts c4136M c4136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4136t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
