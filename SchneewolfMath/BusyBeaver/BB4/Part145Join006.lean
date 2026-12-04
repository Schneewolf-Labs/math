import SchneewolfMath.BusyBeaver.BB4.Part145Join005
import SchneewolfMath.BusyBeaver.BB4.Part145Tree000
import SchneewolfMath.BusyBeaver.BB4.Part145Tree004
import SchneewolfMath.BusyBeaver.BB4.Part145Tree036
import SchneewolfMath.BusyBeaver.BB4.Part145Tree048
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def p0 : PartialMachine 4 := unpackPartial4 5394
noncomputable def d0 : SubtreeDB4 := (.node 2339166 ⟨4,3,false,p6713,b6713⟩ (.node 1366761 ⟨4,3,false,p2261,b2261⟩ (.node 783318 ⟨4,3,false,p1011,b1011⟩ (.node 588837 ⟨4,3,false,p2,b2⟩ (.node 394356 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 977799 ⟨4,4,false,p1012,b1012⟩ .empty .empty)) (.node 1755723 ⟨4,3,false,p4343,b4343⟩ (.node 1561242 ⟨4,3,false,p3094,b3094⟩ .empty .empty) (.node 1950204 ⟨4,4,false,p5192,b5192⟩ .empty .empty))) (.node 3311571 ⟨4,3,false,p10653,b10653⟩ (.node 2728128 ⟨4,3,false,p9051,b9051⟩ (.node 2533647 ⟨4,3,false,p7850,b7850⟩ .empty .empty) (.node 2922609 ⟨4,4,false,p9052,b9052⟩ .empty .empty)) (.node 3700533 ⟨4,3,false,p12143,b12143⟩ (.node 3506052 ⟨4,3,false,p12142,b12142⟩ .empty .empty) (.node 3895014 ⟨4,4,false,p13328,b13328⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part145
