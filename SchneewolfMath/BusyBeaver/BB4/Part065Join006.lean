import SchneewolfMath.BusyBeaver.BB4.Part065Join005
import SchneewolfMath.BusyBeaver.BB4.Part065Tree011
import SchneewolfMath.BusyBeaver.BB4.Part065Tree037
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part065
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3895802
noncomputable def d0 : SubtreeDB4 := (.node 21616958294 ⟨4,4,false,p4617,b4617⟩ (.node 12611515589 ⟨4,4,false,p2885,b2885⟩ (.node 7208249966 ⟨4,4,false,p1795,b1795⟩ (.node 5407161425 ⟨4,4,false,p994,b994⟩ (.node 3606072884 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 9009338507 ⟨4,4,false,p2596,b2596⟩ .empty .empty)) (.node 16213692671 ⟨4,4,false,p2887,b2887⟩ (.node 14412604130 ⟨4,4,false,p2886,b2886⟩ .empty .empty) (.node 18014781212 ⟨4,4,false,p3880,b3880⟩ .empty .empty))) (.node 30622400999 ⟨4,4,false,p9309,b9309⟩ (.node 25219135376 ⟨4,4,false,p7179,b7179⟩ (.node 23418046835 ⟨4,4,false,p6090,b6090⟩ .empty .empty) (.node 27020223917 ⟨4,4,false,p8316,b8316⟩ .empty .empty)) (.node 34224578081 ⟨4,4,false,p11279,b11279⟩ (.node 32423489540 ⟨4,4,false,p9310,b9310⟩ .empty .empty) (.node 36025666622 ⟨4,4,false,p12416,b12416⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part065
