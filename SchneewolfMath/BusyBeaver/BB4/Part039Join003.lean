import SchneewolfMath.BusyBeaver.BB4.Part039Join002
import SchneewolfMath.BusyBeaver.BB4.Part039Tree000
import SchneewolfMath.BusyBeaver.BB4.Part039Tree001
import SchneewolfMath.BusyBeaver.BB4.Part039Tree005
import SchneewolfMath.BusyBeaver.BB4.Part039Tree008
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part039
noncomputable def p0 : PartialMachine 4 := unpackPartial4 42344
noncomputable def d0 : SubtreeDB4 := (.node 2376116 ⟨4,3,false,p505,b505⟩ (.node 1403711 ⟨4,3,false,p245,b245⟩ (.node 820268 ⟨4,3,false,p3,b3⟩ (.node 625787 ⟨4,3,false,p2,b2⟩ (.node 431306 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 1014749 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 1792673 ⟨4,3,false,p247,b247⟩ (.node 1598192 ⟨4,3,false,p246,b246⟩ .empty .empty) (.node 1987154 ⟨4,4,false,p248,b248⟩ .empty .empty))) (.node 3348521 ⟨4,3,false,p1309,b1309⟩ (.node 2765078 ⟨4,3,false,p507,b507⟩ (.node 2570597 ⟨4,3,false,p506,b506⟩ .empty .empty) (.node 2959559 ⟨4,4,false,p508,b508⟩ .empty .empty)) (.node 3737483 ⟨4,3,false,p2111,b2111⟩ (.node 3543002 ⟨4,3,false,p1310,b1310⟩ .empty .empty) (.node 3931964 ⟨4,4,false,p2112,b2112⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part039
