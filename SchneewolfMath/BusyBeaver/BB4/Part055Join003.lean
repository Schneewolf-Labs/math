import SchneewolfMath.BusyBeaver.BB4.Part055Join002
import SchneewolfMath.BusyBeaver.BB4.Part055Tree000
import SchneewolfMath.BusyBeaver.BB4.Part055Tree001
import SchneewolfMath.BusyBeaver.BB4.Part055Tree003
import SchneewolfMath.BusyBeaver.BB4.Part055Tree006
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part055
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1562030
noncomputable def d0 : SubtreeDB4 := (.node 1673162 ⟨4,3,false,p361,b361⟩ (.node 1626857 ⟨4,3,false,p133,b133⟩ (.node 1599074 ⟨4,3,false,p3,b3⟩ (.node 1589813 ⟨4,3,false,p2,b2⟩ (.node 1580552 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 1608335 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 1645379 ⟨4,3,false,p135,b135⟩ (.node 1636118 ⟨4,3,false,p134,b134⟩ .empty .empty) (.node 1654640 ⟨4,4,false,p136,b136⟩ .empty .empty))) (.node 1719467 ⟨4,3,false,p893,b893⟩ (.node 1691684 ⟨4,3,false,p363,b363⟩ (.node 1682423 ⟨4,3,false,p362,b362⟩ .empty .empty) (.node 1700945 ⟨4,4,false,p364,b364⟩ .empty .empty)) (.node 1737989 ⟨4,3,false,p1727,b1727⟩ (.node 1728728 ⟨4,3,false,p894,b894⟩ .empty .empty) (.node 1747250 ⟨4,4,false,p1728,b1728⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part055
