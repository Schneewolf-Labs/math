import SchneewolfMath.BusyBeaver.BB4.Part157Join003
import SchneewolfMath.BusyBeaver.BB4.Part157Tree000
import SchneewolfMath.BusyBeaver.BB4.Part157Tree003
import SchneewolfMath.BusyBeaver.BB4.Part157Tree009
import SchneewolfMath.BusyBeaver.BB4.Part157Tree017
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part157
noncomputable def p0 : PartialMachine 4 := unpackPartial4 42795
noncomputable def d0 : SubtreeDB4 := (.node 2376567 ⟨4,3,false,p1993,b1993⟩ (.node 1404162 ⟨4,3,false,p469,b469⟩ (.node 820719 ⟨4,3,false,p3,b3⟩ (.node 626238 ⟨4,3,false,p2,b2⟩ (.node 431757 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 1015200 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 1793124 ⟨4,3,false,p871,b871⟩ (.node 1598643 ⟨4,3,false,p870,b870⟩ .empty .empty) (.node 1987605 ⟨4,4,false,p1160,b1160⟩ .empty .empty))) (.node 3348972 ⟨4,3,false,p3341,b3341⟩ (.node 2765529 ⟨4,3,false,p2507,b2507⟩ (.node 2571048 ⟨4,3,false,p2506,b2506⟩ .empty .empty) (.node 2960010 ⟨4,4,false,p2508,b2508⟩ .empty .empty)) (.node 3737934 ⟨4,3,false,p4303,b4303⟩ (.node 3543453 ⟨4,3,false,p4302,b4302⟩ .empty .empty) (.node 3932415 ⟨4,4,false,p5104,b5104⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part157
