import SchneewolfMath.BusyBeaver.BB4.Part024Join001
import SchneewolfMath.BusyBeaver.BB4.Part024Tree000
import SchneewolfMath.BusyBeaver.BB4.Part024Tree003
import SchneewolfMath.BusyBeaver.BB4.Part024Tree004
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part024
noncomputable def p0 : PartialMachine 4 := unpackPartial4 976382
noncomputable def d0 : SubtreeDB4 := (.node 1030169834 ⟨4,4,false,p9,b9⟩ (.node 601339229 ⟨4,4,false,p5,b5⟩ (.node 344040866 ⟨4,4,false,p3,b3⟩ (.node 258274745 ⟨4,4,false,p2,b2⟩ (.node 172508624 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 429806987 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 772871471 ⟨4,4,false,p7,b7⟩ (.node 687105350 ⟨4,4,false,p6,b6⟩ .empty .empty) (.node 858637592 ⟨4,4,false,p8,b8⟩ .empty .empty))) (.node 1459000439 ⟨4,4,false,p829,b829⟩ (.node 1201702076 ⟨4,4,false,p827,b827⟩ (.node 1115935955 ⟨4,4,false,p490,b490⟩ .empty .empty) (.node 1287468197 ⟨4,4,false,p828,b828⟩ .empty .empty)) (.node 1630532681 ⟨4,4,false,p831,b831⟩ (.node 1544766560 ⟨4,4,false,p830,b830⟩ .empty .empty) (.node 1716298802 ⟨4,4,false,p1088,b1088⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part024
