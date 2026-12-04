import SchneewolfMath.BusyBeaver.BB4.Part053Join003
import SchneewolfMath.BusyBeaver.BB4.Part053Tree000
import SchneewolfMath.BusyBeaver.BB4.Part053Tree001
import SchneewolfMath.BusyBeaver.BB4.Part053Tree005
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part053
noncomputable def p0 : PartialMachine 4 := unpackPartial4 978587
noncomputable def d0 : SubtreeDB4 := (.node 1030172039 ⟨4,4,false,p697,b697⟩ (.node 601341434 ⟨4,4,false,p5,b5⟩ (.node 344043071 ⟨4,4,false,p3,b3⟩ (.node 258276950 ⟨4,4,false,p2,b2⟩ (.node 172510829 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 429809192 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 772873676 ⟨4,4,false,p423,b423⟩ (.node 687107555 ⟨4,4,false,p422,b422⟩ .empty .empty) (.node 858639797 ⟨4,4,false,p424,b424⟩ .empty .empty))) (.node 1459002644 ⟨4,4,false,p1277,b1277⟩ (.node 1201704281 ⟨4,4,false,p1275,b1275⟩ (.node 1115938160 ⟨4,4,false,p1274,b1274⟩ .empty .empty) (.node 1287470402 ⟨4,4,false,p1276,b1276⟩ .empty .empty)) (.node 1630534886 ⟨4,4,false,p4399,b4399⟩ (.node 1544768765 ⟨4,4,false,p3038,b3038⟩ .empty .empty) (.node 1716301007 ⟨4,4,false,p5088,b5088⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part053
