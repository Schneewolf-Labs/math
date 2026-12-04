import SchneewolfMath.BusyBeaver.BB4.Part137Join004
import SchneewolfMath.BusyBeaver.BB4.Part137Tree004
import SchneewolfMath.BusyBeaver.BB4.Part137Tree014
import SchneewolfMath.BusyBeaver.BB4.Part137Tree023
import SchneewolfMath.BusyBeaver.BB4.Part137Tree037
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def p0 : PartialMachine 4 := unpackPartial4 2726721
noncomputable def d0 : SubtreeDB4 := (.node 51735933 ⟨4,3,false,p4665,b4665⟩ (.node 31315428 ⟨4,3,false,p2101,b2101⟩ (.node 19063125 ⟨4,3,false,p1075,b1075⟩ (.node 14979024 ⟨4,3,false,p1074,b1074⟩ (.node 10894923 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 23147226 ⟨4,4,false,p1076,b1076⟩ .empty .empty)) (.node 39483630 ⟨4,3,false,p3639,b3639⟩ (.node 35399529 ⟨4,3,false,p2870,b2870⟩ .empty .empty) (.node 43567731 ⟨4,4,false,p3640,b3640⟩ .empty .empty))) (.node 72156438 ⟨4,3,false,p7341,b7341⟩ (.node 59904135 ⟨4,3,false,p5995,b5995⟩ (.node 55820034 ⟨4,3,false,p5994,b5994⟩ .empty .empty) (.node 63988236 ⟨4,4,false,p5996,b5996⟩ .empty .empty)) (.node 80324640 ⟨4,3,false,p9311,b9311⟩ (.node 76240539 ⟨4,3,false,p8462,b8462⟩ .empty .empty) (.node 84408741 ⟨4,4,false,p9312,b9312⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part137
