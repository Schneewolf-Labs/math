import SchneewolfMath.BusyBeaver.BB4.Part136Join003
import SchneewolfMath.BusyBeaver.BB4.Part136Tree000
import SchneewolfMath.BusyBeaver.BB4.Part136Tree005
import SchneewolfMath.BusyBeaver.BB4.Part136Tree012
import SchneewolfMath.BusyBeaver.BB4.Part136Tree021
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part136
noncomputable def p0 : PartialMachine 4 := unpackPartial4 2532240
noncomputable def d0 : SubtreeDB4 := (.node 51541452 ⟨4,3,false,p2025,b2025⟩ (.node 31120947 ⟨4,3,false,p1461,b1461⟩ (.node 18868644 ⟨4,3,false,p3,b3⟩ (.node 14784543 ⟨4,3,false,p2,b2⟩ (.node 10700442 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 22952745 ⟨4,4,false,p692,b692⟩ .empty .empty)) (.node 39289149 ⟨4,3,false,p1463,b1463⟩ (.node 35205048 ⟨4,3,false,p1462,b1462⟩ .empty .empty) (.node 43373250 ⟨4,4,false,p1464,b1464⟩ .empty .empty))) (.node 71961957 ⟨4,3,false,p5293,b5293⟩ (.node 59709654 ⟨4,3,false,p3051,b3051⟩ (.node 55625553 ⟨4,3,false,p3050,b3050⟩ .empty .empty) (.node 63793755 ⟨4,4,false,p3868,b3868⟩ .empty .empty)) (.node 80130159 ⟨4,3,false,p5295,b5295⟩ (.node 76046058 ⟨4,3,false,p5294,b5294⟩ .empty .empty) (.node 84214260 ⟨4,4,false,p6208,b6208⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part136
