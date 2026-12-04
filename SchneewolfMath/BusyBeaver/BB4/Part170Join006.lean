import SchneewolfMath.BusyBeaver.BB4.Part170Join005
import SchneewolfMath.BusyBeaver.BB4.Part170Tree000
import SchneewolfMath.BusyBeaver.BB4.Part170Tree006
import SchneewolfMath.BusyBeaver.BB4.Part170Tree043
import SchneewolfMath.BusyBeaver.BB4.Part170Tree054
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def p0 : PartialMachine 4 := unpackPartial4 20426697
noncomputable def d0 : SubtreeDB4 := (.node 1049620149 ⟨4,4,false,p6409,b6409⟩ (.node 620789544 ⟨4,4,false,p1589,b1589⟩ (.node 363491181 ⟨4,4,false,p1027,b1027⟩ (.node 277725060 ⟨4,4,false,p2,b2⟩ (.node 191958939 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 449257302 ⟨4,4,false,p1588,b1588⟩ .empty .empty)) (.node 792321786 ⟨4,4,false,p4583,b4583⟩ (.node 706555665 ⟨4,4,false,p3174,b3174⟩ .empty .empty) (.node 878087907 ⟨4,4,false,p5416,b5416⟩ .empty .empty))) (.node 1478450754 ⟨4,4,false,p10925,b10925⟩ (.node 1221152391 ⟨4,4,false,p9931,b9931⟩ (.node 1135386270 ⟨4,4,false,p8666,b8666⟩ .empty .empty) (.node 1306918512 ⟨4,4,false,p10924,b10924⟩ .empty .empty)) (.node 1649982996 ⟨4,4,false,p13647,b13647⟩ (.node 1564216875 ⟨4,4,false,p13646,b13646⟩ .empty .empty) (.node 1735749117 ⟨4,4,false,p15216,b15216⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part170
