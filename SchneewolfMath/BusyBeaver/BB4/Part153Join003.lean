import SchneewolfMath.BusyBeaver.BB4.Part153Join002
import SchneewolfMath.BusyBeaver.BB4.Part153Tree000
import SchneewolfMath.BusyBeaver.BB4.Part153Tree003
import SchneewolfMath.BusyBeaver.BB4.Part153Tree006
import SchneewolfMath.BusyBeaver.BB4.Part153Tree009
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part153
noncomputable def p0 : PartialMachine 4 := unpackPartial4 5688
noncomputable def d0 : SubtreeDB4 := (.node 116820 ⟨4,2,false,p1511,b1511⟩ (.node 70515 ⟨4,2,false,p772,b772⟩ (.node 33471 ⟨4,2,false,p2,b2⟩ (.node 24210 ⟨4,2,false,p1,b1⟩ .empty .empty) (.node 42732 ⟨4,3,false,p3,b3⟩ .empty .empty)) (.node 89037 ⟨4,3,false,p774,b774⟩ (.node 79776 ⟨4,2,false,p773,b773⟩ .empty .empty) .empty)) (.node 163125 ⟨4,2,false,p2490,b2490⟩ (.node 135342 ⟨4,3,false,p1513,b1513⟩ (.node 126081 ⟨4,2,false,p1512,b1512⟩ .empty .empty) .empty) (.node 181647 ⟨4,3,false,p2492,b2492⟩ (.node 172386 ⟨4,2,false,p2491,b2491⟩ .empty .empty) .empty)))
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part153
