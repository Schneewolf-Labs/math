import SchneewolfMath.BusyBeaver.BB4.Part078Join004
import SchneewolfMath.BusyBeaver.BB4.Part078Tree001
import SchneewolfMath.BusyBeaver.BB4.Part078Tree006
import SchneewolfMath.BusyBeaver.BB4.Part078Tree015
import SchneewolfMath.BusyBeaver.BB4.Part078Tree026
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part078
noncomputable def p0 : PartialMachine 4 := unpackPartial4 2731121
noncomputable def d0 : SubtreeDB4 := (.node 51740333 ⟨4,3,false,p2105,b2105⟩ (.node 31319828 ⟨4,3,false,p1029,b1029⟩ (.node 19067525 ⟨4,3,false,p403,b403⟩ (.node 14983424 ⟨4,3,false,p402,b402⟩ (.node 10899323 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 23151626 ⟨4,4,false,p404,b404⟩ .empty .empty)) (.node 39488030 ⟨4,3,false,p1687,b1687⟩ (.node 35403929 ⟨4,3,false,p1430,b1430⟩ .empty .empty) (.node 43572131 ⟨4,4,false,p1688,b1688⟩ .empty .empty))) (.node 72160838 ⟨4,3,false,p5309,b5309⟩ (.node 59908535 ⟨4,3,false,p3867,b3867⟩ (.node 55824434 ⟨4,3,false,p3162,b3162⟩ .empty .empty) (.node 63992636 ⟨4,4,false,p3868,b3868⟩ .empty .empty)) (.node 80329040 ⟨4,3,false,p6671,b6671⟩ (.node 76244939 ⟨4,3,false,p6030,b6030⟩ .empty .empty) (.node 84413141 ⟨4,4,false,p6672,b6672⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part078
