import SchneewolfMath.BusyBeaver.BB4.Part045Join003
import SchneewolfMath.BusyBeaver.BB4.Part045Tree000
import SchneewolfMath.BusyBeaver.BB4.Part045Tree003
import SchneewolfMath.BusyBeaver.BB4.Part045Tree007
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part045
noncomputable def p0 : PartialMachine 4 := unpackPartial4 134954
noncomputable def d0 : SubtreeDB4 := (.node 2468726 ⟨4,3,false,p1897,b1897⟩ (.node 1496321 ⟨4,3,false,p469,b469⟩ (.node 912878 ⟨4,3,false,p3,b3⟩ (.node 718397 ⟨4,3,false,p2,b2⟩ (.node 523916 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 1107359 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 1885283 ⟨4,3,false,p871,b871⟩ (.node 1690802 ⟨4,3,false,p870,b870⟩ .empty .empty) (.node 2079764 ⟨4,4,false,p1272,b1272⟩ .empty .empty))) (.node 3441131 ⟨4,3,false,p2861,b2861⟩ (.node 2857688 ⟨4,3,false,p1899,b1899⟩ (.node 2663207 ⟨4,3,false,p1898,b1898⟩ .empty .empty) (.node 3052169 ⟨4,4,false,p1900,b1900⟩ .empty .empty)) (.node 3830093 ⟨4,3,false,p4591,b4591⟩ (.node 3635612 ⟨4,3,false,p3630,b3630⟩ .empty .empty) (.node 4024574 ⟨4,4,false,p5344,b5344⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part045
