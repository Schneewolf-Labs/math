import SchneewolfMath.BusyBeaver.BB4.Part169Join003
import SchneewolfMath.BusyBeaver.BB4.Part169Tree000
import SchneewolfMath.BusyBeaver.BB4.Part169Tree008
import SchneewolfMath.BusyBeaver.BB4.Part169Tree018
import SchneewolfMath.BusyBeaver.BB4.Part169Tree026
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def p0 : PartialMachine 4 := unpackPartial4 16342596
noncomputable def d0 : SubtreeDB4 := (.node 18676368 ⟨4,3,false,p3561,b3561⟩ (.node 17703963 ⟨4,3,false,p373,b373⟩ (.node 17120520 ⟨4,3,false,p3,b3⟩ (.node 16926039 ⟨4,3,false,p2,b2⟩ (.node 16731558 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 17315001 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 18092925 ⟨4,3,false,p2263,b2263⟩ (.node 17898444 ⟨4,3,false,p1366,b1366⟩ .empty .empty) (.node 18287406 ⟨4,4,false,p2264,b2264⟩ .empty .empty))) (.node 19648773 ⟨4,3,false,p5661,b5661⟩ (.node 19065330 ⟨4,3,false,p4699,b4699⟩ (.node 18870849 ⟨4,3,false,p4698,b4698⟩ .empty .empty) (.node 19259811 ⟨4,4,false,p4700,b4700⟩ .empty .empty)) (.node 20037735 ⟨4,3,false,p6623,b6623⟩ (.node 19843254 ⟨4,3,false,p6622,b6622⟩ .empty .empty) (.node 20232216 ⟨4,4,false,p6624,b6624⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part169
