import SchneewolfMath.BusyBeaver.BB4.Part193C03375Check002
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c3375 : VerifiedNonhalting4 := ⟨c3375M,
  GhostNGram.check_neverHalts c3375M c3375S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3375t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
