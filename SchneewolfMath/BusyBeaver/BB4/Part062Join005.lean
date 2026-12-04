import SchneewolfMath.BusyBeaver.BB4.Part062Join004
import SchneewolfMath.BusyBeaver.BB4.Part062Tree000
import SchneewolfMath.BusyBeaver.BB4.Part062Tree007
import SchneewolfMath.BusyBeaver.BB4.Part062Tree026
import SchneewolfMath.BusyBeaver.BB4.Part062Tree031
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3312359
noncomputable def d0 : SubtreeDB4 := (.node 3312611 ⟨4,3,false,p2809,b2809⟩ (.node 3312506 ⟨4,3,false,p1861,b1861⟩ (.node 3312443 ⟨4,3,false,p531,b531⟩ (.node 3312422 ⟨4,3,false,p2,b2⟩ (.node 3312401 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 3312464 ⟨4,4,false,p1124,b1124⟩ .empty .empty)) (.node 3312548 ⟨4,3,false,p1863,b1863⟩ (.node 3312527 ⟨4,3,false,p1862,b1862⟩ .empty .empty) (.node 3312569 ⟨4,4,false,p1864,b1864⟩ .empty .empty))) (.node 3312716 ⟨4,3,false,p6573,b6573⟩ (.node 3312653 ⟨4,3,false,p4427,b4427⟩ (.node 3312632 ⟨4,3,false,p3610,b3610⟩ .empty .empty) (.node 3312674 ⟨4,4,false,p5244,b5244⟩ .empty .empty)) (.node 3312758 ⟨4,3,false,p7919,b7919⟩ (.node 3312737 ⟨4,3,false,p6574,b6574⟩ .empty .empty) (.node 3312779 ⟨4,4,false,p7920,b7920⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part062
