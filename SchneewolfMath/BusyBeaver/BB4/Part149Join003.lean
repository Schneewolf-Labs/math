import SchneewolfMath.BusyBeaver.BB4.Part149Join002
import SchneewolfMath.BusyBeaver.BB4.Part149Tree000
import SchneewolfMath.BusyBeaver.BB4.Part149Tree003
import SchneewolfMath.BusyBeaver.BB4.Part149Tree008
import SchneewolfMath.BusyBeaver.BB4.Part149Tree012
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part149
noncomputable def p0 : PartialMachine 4 := unpackPartial4 5562
noncomputable def d0 : SubtreeDB4 := (.node 116694 ⟨4,2,false,p2087,b2087⟩ (.node 70389 ⟨4,2,false,p868,b868⟩ (.node 33345 ⟨4,2,false,p2,b2⟩ (.node 24084 ⟨4,2,false,p1,b1⟩ .empty .empty) (.node 42606 ⟨4,3,false,p3,b3⟩ .empty .empty)) (.node 88911 ⟨4,3,false,p870,b870⟩ (.node 79650 ⟨4,2,false,p869,b869⟩ .empty .empty) .empty)) (.node 162999 ⟨4,2,false,p3082,b3082⟩ (.node 135216 ⟨4,3,false,p2089,b2089⟩ (.node 125955 ⟨4,2,false,p2088,b2088⟩ .empty .empty) .empty) (.node 181521 ⟨4,3,false,p3084,b3084⟩ (.node 172260 ⟨4,2,false,p3083,b3083⟩ .empty .empty) .empty)))
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part149
