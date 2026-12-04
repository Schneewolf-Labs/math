import SchneewolfMath.BusyBeaver.BB4.Part061Join004
import SchneewolfMath.BusyBeaver.BB4.Part061Tree000
import SchneewolfMath.BusyBeaver.BB4.Part061Tree018
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def p0 : PartialMachine 4 := unpackPartial4 2923397
noncomputable def d0 : SubtreeDB4 := (.node 1032116849 ⟨4,4,false,p3577,b3577⟩ (.node 603286244 ⟨4,4,false,p5,b5⟩ (.node 345987881 ⟨4,4,false,p3,b3⟩ (.node 260221760 ⟨4,4,false,p2,b2⟩ (.node 174455639 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 431754002 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 774818486 ⟨4,4,false,p1975,b1975⟩ (.node 689052365 ⟨4,4,false,p1046,b1046⟩ .empty .empty) (.node 860584607 ⟨4,4,false,p2856,b2856⟩ .empty .empty))) (.node 1460947454 ⟨4,4,false,p4733,b4733⟩ (.node 1203649091 ⟨4,4,false,p4731,b4731⟩ (.node 1117882970 ⟨4,4,false,p4730,b4730⟩ .empty .empty) (.node 1289415212 ⟨4,4,false,p4732,b4732⟩ .empty .empty)) (.node 1632479696 ⟨4,4,false,p8911,b8911⟩ (.node 1546713575 ⟨4,4,false,p6878,b6878⟩ .empty .empty) (.node 1718245817 ⟨4,4,false,p10576,b10576⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part061
