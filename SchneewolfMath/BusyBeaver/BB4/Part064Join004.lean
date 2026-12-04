import SchneewolfMath.BusyBeaver.BB4.Part064Join003
import SchneewolfMath.BusyBeaver.BB4.Part064Tree002
import SchneewolfMath.BusyBeaver.BB4.Part064Tree004
import SchneewolfMath.BusyBeaver.BB4.Part064Tree013
import SchneewolfMath.BusyBeaver.BB4.Part064Tree017
import SchneewolfMath.BusyBeaver.BB4.Part064Tree020
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part064
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3701321
noncomputable def d0 : SubtreeDB4 := (.node 52710533 ⟨4,3,false,p1689,b1689⟩ (.node 32290028 ⟨4,3,false,p1173,b1173⟩ (.node 20037725 ⟨4,3,false,p707,b707⟩ (.node 15953624 ⟨4,3,false,p434,b434⟩ (.node 11869523 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 24121826 ⟨4,4,false,p708,b708⟩ .empty .empty)) (.node 40458230 ⟨4,3,false,p1175,b1175⟩ (.node 36374129 ⟨4,3,false,p1174,b1174⟩ .empty .empty) (.node 44542331 ⟨4,4,false,p1176,b1176⟩ .empty .empty))) (.node 73131038 ⟨4,3,false,p4461,b4461⟩ (.node 60878735 ⟨4,3,false,p3307,b3307⟩ (.node 56794634 ⟨4,3,false,p2682,b2682⟩ .empty .empty) (.node 64962836 ⟨4,4,false,p3308,b3308⟩ .empty .empty)) (.node 81299240 ⟨4,3,false,p5135,b5135⟩ (.node 77215139 ⟨4,3,false,p4462,b4462⟩ .empty .empty) (.node 85383341 ⟨4,4,false,p5136,b5136⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part064
