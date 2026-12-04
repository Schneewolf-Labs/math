import SchneewolfMath.BusyBeaver.BB4.Part042Join002
import SchneewolfMath.BusyBeaver.BB4.Part042Tree000
import SchneewolfMath.BusyBeaver.BB4.Part042Tree001
import SchneewolfMath.BusyBeaver.BB4.Part042Tree002
import SchneewolfMath.BusyBeaver.BB4.Part042Tree004
import SchneewolfMath.BusyBeaver.BB4.Part042Tree007
import SchneewolfMath.BusyBeaver.BB4.Part042Tree011
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part042
noncomputable def p0 : PartialMachine 4 := unpackPartial4 88649
noncomputable def d0 : SubtreeDB4 := (.node 2422421 ⟨4,3,false,p617,b617⟩ (.node 1450016 ⟨4,3,false,p293,b293⟩ (.node 866573 ⟨4,3,false,p3,b3⟩ (.node 672092 ⟨4,3,false,p2,b2⟩ (.node 477611 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 1061054 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 1838978 ⟨4,3,false,p295,b295⟩ (.node 1644497 ⟨4,3,false,p294,b294⟩ .empty .empty) (.node 2033459 ⟨4,4,false,p296,b296⟩ .empty .empty))) (.node 3394826 ⟨4,3,false,p1837,b1837⟩ (.node 2811383 ⟨4,3,false,p1035,b1035⟩ (.node 2616902 ⟨4,3,false,p618,b618⟩ .empty .empty) (.node 3005864 ⟨4,4,false,p1036,b1036⟩ .empty .empty)) (.node 3783788 ⟨4,3,false,p2879,b2879⟩ (.node 3589307 ⟨4,3,false,p1838,b1838⟩ .empty .empty) (.node 3978269 ⟨4,4,false,p2880,b2880⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part042
