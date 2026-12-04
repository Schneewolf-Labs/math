import SchneewolfMath.BusyBeaver.BB4.Part124C00430Check010
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part124
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part124
