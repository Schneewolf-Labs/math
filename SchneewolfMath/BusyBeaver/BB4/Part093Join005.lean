import SchneewolfMath.BusyBeaver.BB4.Part093Join004
import SchneewolfMath.BusyBeaver.BB4.Part093Tree000
import SchneewolfMath.BusyBeaver.BB4.Part093Tree003
import SchneewolfMath.BusyBeaver.BB4.Part093Tree016
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1194
noncomputable def d0 : SubtreeDB4 := (.node 2334966 ⟨4,3,false,p2921,b2921⟩ (.node 1362561 ⟨4,3,false,p981,b981⟩ (.node 779118 ⟨4,3,false,p3,b3⟩ (.node 584637 ⟨4,3,false,p2,b2⟩ (.node 390156 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 973599 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 1751523 ⟨4,3,false,p1575,b1575⟩ (.node 1557042 ⟨4,3,false,p982,b982⟩ .empty .empty) (.node 1946004 ⟨4,4,false,p2040,b2040⟩ .empty .empty))) (.node 3307371 ⟨4,3,false,p5293,b5293⟩ (.node 2723928 ⟨4,3,false,p4075,b4075⟩ (.node 2529447 ⟨4,3,false,p4074,b4074⟩ .empty .empty) (.node 2918409 ⟨4,4,false,p4076,b4076⟩ .empty .empty)) (.node 3696333 ⟨4,3,false,p7151,b7151⟩ (.node 3501852 ⟨4,3,false,p6094,b6094⟩ .empty .empty) (.node 3890814 ⟨4,4,false,p8048,b8048⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part093
