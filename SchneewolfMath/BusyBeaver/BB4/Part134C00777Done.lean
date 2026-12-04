import SchneewolfMath.BusyBeaver.BB4.Part134C00777Check002
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part134
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part134
