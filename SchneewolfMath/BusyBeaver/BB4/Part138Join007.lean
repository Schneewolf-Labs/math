import SchneewolfMath.BusyBeaver.BB4.Part138Join006
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def p0 : PartialMachine 4 := unpackPartial4 2921202
noncomputable def d0 : SubtreeDB4 := (.node 1032114654 ⟨4,4,false,p5929,b5929⟩ (.node 603284049 ⟨4,4,false,p3701,b3701⟩ (.node 345985686 ⟨4,4,false,p2227,b2227⟩ (.node 260219565 ⟨4,4,false,p1762,b1762⟩ (.node 174453444 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 431751807 ⟨4,4,false,p2868,b2868⟩ .empty .empty)) (.node 774816291 ⟨4,4,false,p5175,b5175⟩ (.node 689050170 ⟨4,4,false,p4422,b4422⟩ .empty .empty) (.node 860582412 ⟨4,4,false,p5640,b5640⟩ .empty .empty))) (.node 1460945259 ⟨4,4,false,p13677,b13677⟩ (.node 1203646896 ⟨4,4,false,p11019,b11019⟩ (.node 1117880775 ⟨4,4,false,p8778,b8778⟩ .empty .empty) (.node 1289413017 ⟨4,4,false,p12316,b12316⟩ .empty .empty)) (.node 1632477501 ⟨4,4,false,p16111,b16111⟩ (.node 1546711380 ⟨4,4,false,p14990,b14990⟩ .empty .empty) (.node 1718243622 ⟨4,4,false,p17360,b17360⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part138
