import SchneewolfMath.BusyBeaver.BB4.Part118Join003
import SchneewolfMath.BusyBeaver.BB4.Part118Tree000
import SchneewolfMath.BusyBeaver.BB4.Part118Tree005
import SchneewolfMath.BusyBeaver.BB4.Part118Tree014
import SchneewolfMath.BusyBeaver.BB4.Part118Tree023
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def p0 : PartialMachine 4 := unpackPartial4 53095095
noncomputable def d0 : SubtreeDB4 := (.node 55428867 ⟨4,3,false,p2553,b2553⟩ (.node 54456462 ⟨4,3,false,p629,b629⟩ (.node 53873019 ⟨4,3,false,p3,b3⟩ (.node 53678538 ⟨4,3,false,p2,b2⟩ (.node 53484057 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 54067500 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 54845424 ⟨4,3,false,p1479,b1479⟩ (.node 54650943 ⟨4,3,false,p1478,b1478⟩ .empty .empty) (.node 55039905 ⟨4,4,false,p1480,b1480⟩ .empty .empty))) (.node 56401272 ⟨4,3,false,p4765,b4765⟩ (.node 55817829 ⟨4,3,false,p3691,b3691⟩ (.node 55623348 ⟨4,3,false,p3690,b3690⟩ .empty .empty) (.node 56012310 ⟨4,4,false,p3692,b3692⟩ .empty .empty)) (.node 56790234 ⟨4,3,false,p6015,b6015⟩ (.node 56595753 ⟨4,3,false,p6014,b6014⟩ .empty .empty) (.node 56984715 ⟨4,4,false,p6880,b6880⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part118
