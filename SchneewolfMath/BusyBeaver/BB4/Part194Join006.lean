import SchneewolfMath.BusyBeaver.BB4.Part194Join005
import SchneewolfMath.BusyBeaver.BB4.Part194Tree005
import SchneewolfMath.BusyBeaver.BB4.Part194Tree018
import SchneewolfMath.BusyBeaver.BB4.Part194Tree049
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def p0 : PartialMachine 4 := unpackPartial4 2536650
noncomputable def d0 : SubtreeDB4 := (.node 2647782 ⟨4,3,false,p6297,b6297⟩ (.node 2601477 ⟨4,3,false,p3797,b3797⟩ (.node 2573694 ⟨4,3,false,p1363,b1363⟩ (.node 2564433 ⟨4,3,false,p1362,b1362⟩ (.node 2555172 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 2582955 ⟨4,4,false,p2036,b2036⟩ .empty .empty)) (.node 2619999 ⟨4,3,false,p4663,b4663⟩ (.node 2610738 ⟨4,3,false,p4662,b4662⟩ .empty .empty) (.node 2629260 ⟨4,4,false,p5336,b5336⟩ .empty .empty))) (.node 2694087 ⟨4,3,false,p11565,b11565⟩ (.node 2666304 ⟨4,3,false,p8475,b8475⟩ (.node 2657043 ⟨4,3,false,p7514,b7514⟩ .empty .empty) (.node 2675565 ⟨4,4,false,p9500,b9500⟩ .empty .empty)) (.node 2712609 ⟨4,3,false,p12415,b12415⟩ (.node 2703348 ⟨4,3,false,p12414,b12414⟩ .empty .empty) (.node 2721870 ⟨4,4,false,p13088,b13088⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part194
