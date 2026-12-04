import SchneewolfMath.BusyBeaver.BB4.Part169C00522Check001
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
