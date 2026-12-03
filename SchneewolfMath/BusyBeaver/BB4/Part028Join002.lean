import SchneewolfMath.BusyBeaver.BB4.Part028Join001
import SchneewolfMath.BusyBeaver.BB4.Part028Tree000
import SchneewolfMath.BusyBeaver.BB4.Part028Tree003
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part028
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1948787
noncomputable def d0 : SubtreeDB4 := (.node 1031142239 ⟨4,4,false,p9,b9⟩ (.node 602311634 ⟨4,4,false,p5,b5⟩ (.node 345013271 ⟨4,4,false,p3,b3⟩ (.node 259247150 ⟨4,4,false,p2,b2⟩ (.node 173481029 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 430779392 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 773843876 ⟨4,4,false,p7,b7⟩ (.node 688077755 ⟨4,4,false,p6,b6⟩ .empty .empty) (.node 859609997 ⟨4,4,false,p8,b8⟩ .empty .empty))) (.node 1459972844 ⟨4,4,false,p797,b797⟩ (.node 1202674481 ⟨4,4,false,p587,b587⟩ (.node 1116908360 ⟨4,4,false,p314,b314⟩ .empty .empty) (.node 1288440602 ⟨4,4,false,p796,b796⟩ .empty .empty)) (.node 1631505086 ⟨4,4,false,p799,b799⟩ (.node 1545738965 ⟨4,4,false,p798,b798⟩ .empty .empty) (.node 1717271207 ⟨4,4,false,p800,b800⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part028
