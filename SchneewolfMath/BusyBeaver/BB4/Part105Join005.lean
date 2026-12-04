import SchneewolfMath.BusyBeaver.BB4.Part105Join004
import SchneewolfMath.BusyBeaver.BB4.Part105Tree000
import SchneewolfMath.BusyBeaver.BB4.Part105Tree005
import SchneewolfMath.BusyBeaver.BB4.Part105Tree013
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part105
noncomputable def p0 : PartialMachine 4 := unpackPartial4 130995
noncomputable def d0 : SubtreeDB4 := (.node 2464767 ⟨4,3,false,p2553,b2553⟩ (.node 1492362 ⟨4,3,false,p741,b741⟩ (.node 908919 ⟨4,3,false,p3,b3⟩ (.node 714438 ⟨4,3,false,p2,b2⟩ (.node 519957 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 1103400 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 1881324 ⟨4,3,false,p1303,b1303⟩ (.node 1686843 ⟨4,3,false,p1302,b1302⟩ .empty .empty) (.node 2075805 ⟨4,4,false,p1720,b1720⟩ .empty .empty))) (.node 3437172 ⟨4,3,false,p4445,b4445⟩ (.node 2853729 ⟨4,3,false,p3339,b3339⟩ (.node 2659248 ⟨4,3,false,p3338,b3338⟩ .empty .empty) (.node 3048210 ⟨4,4,false,p3340,b3340⟩ .empty .empty)) (.node 3826134 ⟨4,3,false,p6271,b6271⟩ (.node 3631653 ⟨4,3,false,p5710,b5710⟩ .empty .empty) (.node 4020615 ⟨4,4,false,p7088,b7088⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part105
