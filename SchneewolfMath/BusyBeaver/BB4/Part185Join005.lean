import SchneewolfMath.BusyBeaver.BB4.Part185Join004
import SchneewolfMath.BusyBeaver.BB4.Part185Tree000
import SchneewolfMath.BusyBeaver.BB4.Part185Tree008
import SchneewolfMath.BusyBeaver.BB4.Part185Tree034
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def p0 : PartialMachine 4 := unpackPartial4 397359
noncomputable def d0 : SubtreeDB4 := (.node 397611 ⟨4,3,false,p2873,b2873⟩ (.node 397506 ⟨4,3,false,p2229,b2229⟩ (.node 397443 ⟨4,3,false,p563,b563⟩ (.node 397422 ⟨4,3,false,p2,b2⟩ (.node 397401 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 397464 ⟨4,4,false,p1108,b1108⟩ .empty .empty)) (.node 397548 ⟨4,3,false,p2231,b2231⟩ (.node 397527 ⟨4,3,false,p2230,b2230⟩ .empty .empty) (.node 397569 ⟨4,4,false,p2232,b2232⟩ .empty .empty))) (.node 397716 ⟨4,3,false,p8781,b8781⟩ (.node 397653 ⟨4,3,false,p5483,b5483⟩ (.node 397632 ⟨4,3,false,p3994,b3994⟩ .empty .empty) (.node 397674 ⟨4,4,false,p6636,b6636⟩ .empty .empty)) (.node 397758 ⟨4,3,false,p8783,b8783⟩ (.node 397737 ⟨4,3,false,p8782,b8782⟩ .empty .empty) (.node 397779 ⟨4,4,false,p8784,b8784⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part185
