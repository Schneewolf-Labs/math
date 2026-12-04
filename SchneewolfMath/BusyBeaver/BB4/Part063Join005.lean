import SchneewolfMath.BusyBeaver.BB4.Part063Join004
import SchneewolfMath.BusyBeaver.BB4.Part063Tree003
import SchneewolfMath.BusyBeaver.BB4.Part063Tree008
import SchneewolfMath.BusyBeaver.BB4.Part063Tree019
import SchneewolfMath.BusyBeaver.BB4.Part063Tree027
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part063
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3506840
noncomputable def d0 : SubtreeDB4 := (.node 3617972 ⟨4,3,false,p4185,b4185⟩ (.node 3571667 ⟨4,3,false,p2181,b2181⟩ (.node 3543884 ⟨4,3,false,p771,b771⟩ (.node 3534623 ⟨4,3,false,p770,b770⟩ (.node 3525362 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 3553145 ⟨4,4,false,p1204,b1204⟩ .empty .empty)) (.node 3590189 ⟨4,3,false,p2183,b2183⟩ (.node 3580928 ⟨4,3,false,p2182,b2182⟩ .empty .empty) (.node 3599450 ⟨4,4,false,p2888,b2888⟩ .empty .empty))) (.node 3664277 ⟨4,3,false,p6829,b6829⟩ (.node 3636494 ⟨4,3,false,p4971,b4971⟩ (.node 3627233 ⟨4,3,false,p4970,b4970⟩ .empty .empty) (.node 3645755 ⟨4,4,false,p5532,b5532⟩ .empty .empty)) (.node 3682799 ⟨4,3,false,p7711,b7711⟩ (.node 3673538 ⟨4,3,false,p6830,b6830⟩ .empty .empty) (.node 3692060 ⟨4,4,false,p8624,b8624⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part063
