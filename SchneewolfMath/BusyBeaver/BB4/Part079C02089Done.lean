import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check085
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
