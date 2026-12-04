import SchneewolfMath.BusyBeaver.BB4.Part112Join003
import SchneewolfMath.BusyBeaver.BB4.Part112Tree000
import SchneewolfMath.BusyBeaver.BB4.Part112Tree002
import SchneewolfMath.BusyBeaver.BB4.Part112Tree004
import SchneewolfMath.BusyBeaver.BB4.Part112Tree018
import SchneewolfMath.BusyBeaver.BB4.Part112Tree022
import SchneewolfMath.BusyBeaver.BB4.Part112Tree025
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part112
noncomputable def p0 : PartialMachine 4 := unpackPartial4 20422287
noncomputable def d0 : SubtreeDB4 := (.node 1049615739 ⟨4,4,false,p1161,b1161⟩ (.node 620785134 ⟨4,4,false,p581,b581⟩ (.node 363486771 ⟨4,4,false,p307,b307⟩ (.node 277720650 ⟨4,4,false,p2,b2⟩ (.node 191954529 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 449252892 ⟨4,4,false,p580,b580⟩ .empty .empty)) (.node 792317376 ⟨4,4,false,p935,b935⟩ (.node 706551255 ⟨4,4,false,p582,b582⟩ .empty .empty) (.node 878083497 ⟨4,4,false,p1160,b1160⟩ .empty .empty))) (.node 1478446344 ⟨4,4,false,p4669,b4669⟩ (.node 1221147981 ⟨4,4,false,p3803,b3803⟩ (.node 1135381860 ⟨4,4,false,p2938,b2938⟩ .empty .empty) (.node 1306914102 ⟨4,4,false,p4668,b4668⟩ .empty .empty)) (.node 1649978586 ⟨4,4,false,p5567,b5567⟩ (.node 1564212465 ⟨4,4,false,p5566,b5566⟩ .empty .empty) (.node 1735744707 ⟨4,4,false,p6336,b6336⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part112
