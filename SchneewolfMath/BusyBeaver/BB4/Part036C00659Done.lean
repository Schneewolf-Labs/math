import SchneewolfMath.BusyBeaver.BB4.Part036C00659Check085
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part036
