import SchneewolfMath.BusyBeaver.BB4.Part071Join003
import SchneewolfMath.BusyBeaver.BB4.Part071Tree000
import SchneewolfMath.BusyBeaver.BB4.Part071Tree001
import SchneewolfMath.BusyBeaver.BB4.Part071Tree019
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part071
noncomputable def p0 : PartialMachine 4 := unpackPartial4 980792
noncomputable def d0 : SubtreeDB4 := (.node 21614043284 ⟨4,4,false,p905,b905⟩ (.node 12608600579 ⟨4,4,false,p501,b501⟩ (.node 7205334956 ⟨4,4,false,p3,b3⟩ (.node 5404246415 ⟨4,4,false,p2,b2⟩ (.node 3603157874 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 9006423497 ⟨4,4,false,p276,b276⟩ .empty .empty)) (.node 16210777661 ⟨4,4,false,p503,b503⟩ (.node 14409689120 ⟨4,4,false,p502,b502⟩ .empty .empty) (.node 18011866202 ⟨4,4,false,p728,b728⟩ .empty .empty))) (.node 30619485989 ⟨4,4,false,p4925,b4925⟩ (.node 25216220366 ⟨4,4,false,p3051,b3051⟩ (.node 23415131825 ⟨4,4,false,p1786,b1786⟩ .empty .empty) (.node 27017308907 ⟨4,4,false,p3900,b3900⟩ .empty .empty)) (.node 34221663071 ⟨4,4,false,p4927,b4927⟩ (.node 32420574530 ⟨4,4,false,p4926,b4926⟩ .empty .empty) (.node 36022751612 ⟨4,4,false,p4928,b4928⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part071
