import SchneewolfMath.BusyBeaver.BB4.Part117Join005
import SchneewolfMath.BusyBeaver.BB4.Part117Tree006
import SchneewolfMath.BusyBeaver.BB4.Part117Tree012
import SchneewolfMath.BusyBeaver.BB4.Part117Tree030
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def p0 : PartialMachine 4 := unpackPartial4 49010994
noncomputable def d0 : SubtreeDB4 := (.node 49122126 ⟨4,3,false,p6073,b6073⟩ (.node 49075821 ⟨4,3,false,p3045,b3045⟩ (.node 49048038 ⟨4,3,false,p1539,b1539⟩ (.node 49038777 ⟨4,3,false,p1138,b1138⟩ (.node 49029516 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 49057299 ⟨4,4,false,p1540,b1540⟩ .empty .empty)) (.node 49094343 ⟨4,3,false,p4039,b4039⟩ (.node 49085082 ⟨4,3,false,p3046,b3046⟩ .empty .empty) (.node 49103604 ⟨4,4,false,p4840,b4840⟩ .empty .empty))) (.node 49168431 ⟨4,3,false,p9277,b9277⟩ (.node 49140648 ⟨4,3,false,p7595,b7595⟩ (.node 49131387 ⟨4,3,false,p7050,b7050⟩ .empty .empty) (.node 49149909 ⟨4,4,false,p7596,b7596⟩ .empty .empty)) (.node 49186953 ⟨4,3,false,p11135,b11135⟩ (.node 49177692 ⟨4,3,false,p10110,b10110⟩ .empty .empty) (.node 49196214 ⟨4,4,false,p12432,b12432⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part117
