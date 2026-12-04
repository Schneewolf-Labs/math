import SchneewolfMath.BusyBeaver.BB4.Part150Join002
import SchneewolfMath.BusyBeaver.BB4.Part150Tree000
import SchneewolfMath.BusyBeaver.BB4.Part150Tree003
import SchneewolfMath.BusyBeaver.BB4.Part150Tree008
import SchneewolfMath.BusyBeaver.BB4.Part150Tree013
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part150
noncomputable def p0 : PartialMachine 4 := unpackPartial4 5583
noncomputable def d0 : SubtreeDB4 := (.node 116715 ⟨4,2,false,p2263,b2263⟩ (.node 70410 ⟨4,2,false,p916,b916⟩ (.node 33366 ⟨4,2,false,p2,b2⟩ (.node 24105 ⟨4,2,false,p1,b1⟩ .empty .empty) (.node 42627 ⟨4,3,false,p3,b3⟩ .empty .empty)) (.node 88932 ⟨4,3,false,p918,b918⟩ (.node 79671 ⟨4,2,false,p917,b917⟩ .empty .empty) .empty)) (.node 163020 ⟨4,2,false,p3370,b3370⟩ (.node 135237 ⟨4,3,false,p2265,b2265⟩ (.node 125976 ⟨4,2,false,p2264,b2264⟩ .empty .empty) .empty) (.node 181542 ⟨4,3,false,p3372,b3372⟩ (.node 172281 ⟨4,2,false,p3371,b3371⟩ .empty .empty) .empty)))
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part150
