import SchneewolfMath.BusyBeaver.BB4.Part114Join002
import SchneewolfMath.BusyBeaver.BB4.Part114Tree000
import SchneewolfMath.BusyBeaver.BB4.Part114Tree001
import SchneewolfMath.BusyBeaver.BB4.Part114Tree006
import SchneewolfMath.BusyBeaver.BB4.Part114Tree010
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part114
noncomputable def p0 : PartialMachine 4 := unpackPartial4 32674590
noncomputable def d0 : SubtreeDB4 := (.node 35008362 ⟨4,3,false,p489,b489⟩ (.node 34035957 ⟨4,3,false,p309,b309⟩ (.node 33452514 ⟨4,3,false,p3,b3⟩ (.node 33258033 ⟨4,3,false,p2,b2⟩ (.node 33063552 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 33646995 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 34424919 ⟨4,3,false,p311,b311⟩ (.node 34230438 ⟨4,3,false,p310,b310⟩ .empty .empty) (.node 34619400 ⟨4,4,false,p312,b312⟩ .empty .empty))) (.node 35980767 ⟨4,3,false,p2605,b2605⟩ (.node 35397324 ⟨4,3,false,p1547,b1547⟩ (.node 35202843 ⟨4,3,false,p1546,b1546⟩ .empty .empty) (.node 35591805 ⟨4,4,false,p1548,b1548⟩ .empty .empty)) (.node 36369729 ⟨4,3,false,p2607,b2607⟩ (.node 36175248 ⟨4,3,false,p2606,b2606⟩ .empty .empty) (.node 36564210 ⟨4,4,false,p2608,b2608⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part114
