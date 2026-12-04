import SchneewolfMath.BusyBeaver.BB4.Part151C03159Check001
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c3159 : VerifiedNonhalting4 := ⟨c3159M,
  GhostNGram.check_neverHalts c3159M c3159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3159t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
