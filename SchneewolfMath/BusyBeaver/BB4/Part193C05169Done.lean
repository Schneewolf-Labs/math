import SchneewolfMath.BusyBeaver.BB4.Part193C05169Check001
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c5169 : VerifiedNonhalting4 := ⟨c5169M,
  GhostNGram.check_neverHalts c5169M c5169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5169t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
