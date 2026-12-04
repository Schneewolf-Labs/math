import SchneewolfMath.BusyBeaver.BB4.Part068Join002
import SchneewolfMath.BusyBeaver.BB4.Part068Tree000
import SchneewolfMath.BusyBeaver.BB4.Part068Tree001
import SchneewolfMath.BusyBeaver.BB4.Part068Tree018
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part068
noncomputable def p0 : PartialMachine 4 := unpackPartial4 397349
noncomputable def d0 : SubtreeDB4 := (.node 397601 ⟨4,3,false,p841,b841⟩ (.node 397496 ⟨4,3,false,p501,b501⟩ (.node 397433 ⟨4,3,false,p3,b3⟩ (.node 397412 ⟨4,3,false,p2,b2⟩ (.node 397391 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 397454 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 397538 ⟨4,3,false,p503,b503⟩ (.node 397517 ⟨4,3,false,p502,b502⟩ .empty .empty) (.node 397559 ⟨4,4,false,p504,b504⟩ .empty .empty))) (.node 397706 ⟨4,3,false,p4605,b4605⟩ (.node 397643 ⟨4,3,false,p2299,b2299⟩ (.node 397622 ⟨4,3,false,p1434,b1434⟩ .empty .empty) (.node 397664 ⟨4,4,false,p3148,b3148⟩ .empty .empty)) (.node 397748 ⟨4,3,false,p4607,b4607⟩ (.node 397727 ⟨4,3,false,p4606,b4606⟩ .empty .empty) (.node 397769 ⟨4,4,false,p4608,b4608⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part068
