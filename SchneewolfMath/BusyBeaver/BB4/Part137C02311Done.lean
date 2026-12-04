import SchneewolfMath.BusyBeaver.BB4.Part137C02311Check001
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
