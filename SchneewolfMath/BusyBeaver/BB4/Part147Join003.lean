import SchneewolfMath.BusyBeaver.BB4.Part147Join002
import SchneewolfMath.BusyBeaver.BB4.Part147Tree000
import SchneewolfMath.BusyBeaver.BB4.Part147Tree003
import SchneewolfMath.BusyBeaver.BB4.Part147Tree004
import SchneewolfMath.BusyBeaver.BB4.Part147Tree010
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part147
noncomputable def p0 : PartialMachine 4 := unpackPartial4 5478
noncomputable def d0 : SubtreeDB4 := (.node 116610 ⟨4,2,false,p1255,b1255⟩ (.node 70305 ⟨4,2,false,p836,b836⟩ (.node 33261 ⟨4,2,false,p2,b2⟩ (.node 24000 ⟨4,2,false,p1,b1⟩ .empty .empty) (.node 42522 ⟨4,3,false,p3,b3⟩ .empty .empty)) (.node 88827 ⟨4,3,false,p838,b838⟩ (.node 79566 ⟨4,2,false,p837,b837⟩ .empty .empty) .empty)) (.node 162915 ⟨4,2,false,p2602,b2602⟩ (.node 135132 ⟨4,3,false,p1257,b1257⟩ (.node 125871 ⟨4,2,false,p1256,b1256⟩ .empty .empty) .empty) (.node 181437 ⟨4,3,false,p2604,b2604⟩ (.node 172176 ⟨4,2,false,p2603,b2603⟩ .empty .empty) .empty)))
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part147
