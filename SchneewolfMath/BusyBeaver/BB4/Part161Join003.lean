import SchneewolfMath.BusyBeaver.BB4.Part161Join002
import SchneewolfMath.BusyBeaver.BB4.Part161Tree000
import SchneewolfMath.BusyBeaver.BB4.Part161Tree002
import SchneewolfMath.BusyBeaver.BB4.Part161Tree007
import SchneewolfMath.BusyBeaver.BB4.Part161Tree010
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part161
noncomputable def p0 : PartialMachine 4 := unpackPartial4 116883
noncomputable def d0 : SubtreeDB4 := (.node 117135 ⟨4,2,false,p1831,b1831⟩ (.node 117030 ⟨4,2,false,p740,b740⟩ (.node 116946 ⟨4,2,false,p2,b2⟩ (.node 116925 ⟨4,2,false,p1,b1⟩ .empty .empty) (.node 116967 ⟨4,3,false,p3,b3⟩ .empty .empty)) (.node 117072 ⟨4,3,false,p742,b742⟩ (.node 117051 ⟨4,2,false,p741,b741⟩ .empty .empty) .empty)) (.node 117240 ⟨4,2,false,p2618,b2618⟩ (.node 117177 ⟨4,3,false,p1833,b1833⟩ (.node 117156 ⟨4,2,false,p1832,b1832⟩ .empty .empty) .empty) (.node 117282 ⟨4,3,false,p2620,b2620⟩ (.node 117261 ⟨4,2,false,p2619,b2619⟩ .empty .empty) .empty)))
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part161
