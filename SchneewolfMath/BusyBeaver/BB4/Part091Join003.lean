import SchneewolfMath.BusyBeaver.BB4.Part091Join002
import SchneewolfMath.BusyBeaver.BB4.Part091Tree000
import SchneewolfMath.BusyBeaver.BB4.Part091Tree002
import SchneewolfMath.BusyBeaver.BB4.Part091Tree006
import SchneewolfMath.BusyBeaver.BB4.Part091Tree010
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part091
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1152
noncomputable def d0 : SubtreeDB4 := (.node 112284 ⟨4,2,false,p1735,b1735⟩ (.node 65979 ⟨4,2,false,p756,b756⟩ (.node 28935 ⟨4,2,false,p2,b2⟩ (.node 19674 ⟨4,2,false,p1,b1⟩ .empty .empty) (.node 38196 ⟨4,3,false,p3,b3⟩ .empty .empty)) (.node 84501 ⟨4,3,false,p758,b758⟩ (.node 75240 ⟨4,2,false,p757,b757⟩ .empty .empty) .empty)) (.node 158589 ⟨4,2,false,p2714,b2714⟩ (.node 130806 ⟨4,3,false,p1737,b1737⟩ (.node 121545 ⟨4,2,false,p1736,b1736⟩ .empty .empty) .empty) (.node 177111 ⟨4,3,false,p2716,b2716⟩ (.node 167850 ⟨4,2,false,p2715,b2715⟩ .empty .empty) .empty)))
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part091
