import SchneewolfMath.BusyBeaver.BB4.Part137C02778Check002
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
