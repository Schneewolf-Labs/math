import SchneewolfMath.BusyBeaver.BB4.Part160Tree019
import SchneewolfMath.BusyBeaver.BB4.Part160Tree020
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part160
noncomputable def p4975 : PartialMachine 4 := unpackPartial4 1711327419
noncomputable def d4975 : SubtreeDB4 := (.node 1713661191 ⟨2,4,false,p5032,b5032⟩ (.node 1712688786 ⟨2,4,false,p5012,b5012⟩ (.node 1712105343 ⟨2,4,false,p4994,b4994⟩ (.node 1711910862 ⟨2,4,false,p4993,b4993⟩ (.node 1711716381 ⟨2,4,false,p4976,b4976⟩ .empty .empty) .empty) (.node 1712299824 ⟨2,4,false,p4995,b4995⟩ .empty .empty)) (.node 1713077748 ⟨2,4,false,p5030,b5030⟩ (.node 1712883267 ⟨2,4,false,p5013,b5013⟩ .empty .empty) (.node 1713272229 ⟨2,4,false,p5031,b5031⟩ .empty .empty))) (.node 1714633596 ⟨2,4,false,p5084,b5084⟩ (.node 1714050153 ⟨2,4,false,p5050,b5050⟩ (.node 1713855672 ⟨2,4,false,p5049,b5049⟩ .empty .empty) (.node 1714244634 ⟨2,4,false,p5067,b5067⟩ .empty .empty)) (.node 1715022558 ⟨2,4,false,p5086,b5086⟩ (.node 1714828077 ⟨2,4,false,p5085,b5085⟩ .empty .empty) (.node 1715217039 ⟨2,4,false,p5087,b5087⟩ .empty .empty))))
theorem b4975 : SubtreeBound4 3 4 false p4975 :=
  checkPartition4_sound d4975 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part160
