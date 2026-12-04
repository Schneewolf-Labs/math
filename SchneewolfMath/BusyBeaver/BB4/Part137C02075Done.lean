import SchneewolfMath.BusyBeaver.BB4.Part137C02075Check037
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
