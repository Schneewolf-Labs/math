import SchneewolfMath.BusyBeaver.BB4.Part168C00874Check010
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
