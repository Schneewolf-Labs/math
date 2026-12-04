import SchneewolfMath.BusyBeaver.BB4.Part075C00897Check001
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part075
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part075
