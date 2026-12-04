import SchneewolfMath.BusyBeaver.BB4.Part130Join003
import SchneewolfMath.BusyBeaver.BB4.Part130Tree004
import SchneewolfMath.BusyBeaver.BB4.Part130Tree027
import SchneewolfMath.BusyBeaver.BB4.Part130Tree031
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def p0 : PartialMachine 4 := unpackPartial4 976392
noncomputable def d0 : SubtreeDB4 := (.node 1030169844 ⟨4,4,false,p1097,b1097⟩ (.node 601339239 ⟨4,4,false,p1093,b1093⟩ (.node 344040876 ⟨4,4,false,p643,b643⟩ (.node 258274755 ⟨4,4,false,p418,b418⟩ (.node 172508634 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 429806997 ⟨4,4,false,p868,b868⟩ .empty .empty)) (.node 772871481 ⟨4,4,false,p1095,b1095⟩ (.node 687105360 ⟨4,4,false,p1094,b1094⟩ .empty .empty) (.node 858637602 ⟨4,4,false,p1096,b1096⟩ .empty .empty))) (.node 1459000449 ⟨4,4,false,p6909,b6909⟩ (.node 1201702086 ⟨4,4,false,p5147,b5147⟩ (.node 1115935965 ⟨4,4,false,p3514,b3514⟩ .empty .empty) (.node 1287468207 ⟨4,4,false,p6012,b6012⟩ .empty .empty)) (.node 1630532691 ⟨4,4,false,p6911,b6911⟩ (.node 1544766570 ⟨4,4,false,p6910,b6910⟩ .empty .empty) (.node 1716298812 ⟨4,4,false,p7808,b7808⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part130
