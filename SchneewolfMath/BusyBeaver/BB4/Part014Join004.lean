import SchneewolfMath.BusyBeaver.BB4.Part014Join003
import SchneewolfMath.BusyBeaver.BB4.Part014Tree000
import SchneewolfMath.BusyBeaver.BB4.Part014Tree010
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part014
noncomputable def p0 : PartialMachine 4 := unpackPartial4 2918987
noncomputable def d0 : SubtreeDB4 := (.node 1032112439 ⟨4,4,false,p1657,b1657⟩ (.node 603281834 ⟨4,4,false,p5,b5⟩ (.node 345983471 ⟨4,4,false,p3,b3⟩ (.node 260217350 ⟨4,4,false,p2,b2⟩ (.node 174451229 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 431749592 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 774814076 ⟨4,4,false,p951,b951⟩ (.node 689047955 ⟨4,4,false,p486,b486⟩ .empty .empty) (.node 860580197 ⟨4,4,false,p1304,b1304⟩ .empty .empty))) (.node 1460943044 ⟨4,4,false,p2733,b2733⟩ (.node 1203644681 ⟨4,4,false,p2731,b2731⟩ (.node 1117878560 ⟨4,4,false,p2730,b2730⟩ .empty .empty) (.node 1289410802 ⟨4,4,false,p2732,b2732⟩ .empty .empty)) (.node 1632475286 ⟨4,4,false,p6159,b6159⟩ (.node 1546709165 ⟨4,4,false,p4526,b4526⟩ .empty .empty) (.node 1718241407 ⟨4,4,false,p7488,b7488⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part014
