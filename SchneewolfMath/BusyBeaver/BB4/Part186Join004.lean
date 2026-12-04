import SchneewolfMath.BusyBeaver.BB4.Part186Join003
import SchneewolfMath.BusyBeaver.BB4.Part186Tree001
import SchneewolfMath.BusyBeaver.BB4.Part186Tree005
import SchneewolfMath.BusyBeaver.BB4.Part186Tree024
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part186
noncomputable def p0 : PartialMachine 4 := unpackPartial4 591840
noncomputable def d0 : SubtreeDB4 := (.node 702972 ⟨4,3,false,p1737,b1737⟩ (.node 656667 ⟨4,3,false,p1445,b1445⟩ (.node 628884 ⟨4,3,false,p419,b419⟩ (.node 619623 ⟨4,3,false,p418,b418⟩ (.node 610362 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 638145 ⟨4,4,false,p724,b724⟩ .empty .empty)) (.node 675189 ⟨4,3,false,p1447,b1447⟩ (.node 665928 ⟨4,3,false,p1446,b1446⟩ .empty .empty) (.node 684450 ⟨4,4,false,p1448,b1448⟩ .empty .empty))) (.node 749277 ⟨4,3,false,p6221,b6221⟩ (.node 721494 ⟨4,3,false,p3499,b3499⟩ (.node 712233 ⟨4,3,false,p2538,b2538⟩ .empty .empty) (.node 730755 ⟨4,4,false,p4220,b4220⟩ .empty .empty)) (.node 767799 ⟨4,3,false,p6223,b6223⟩ (.node 758538 ⟨4,3,false,p6222,b6222⟩ .empty .empty) (.node 777060 ⟨4,4,false,p6224,b6224⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part186
