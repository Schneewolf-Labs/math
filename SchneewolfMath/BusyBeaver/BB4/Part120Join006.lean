import SchneewolfMath.BusyBeaver.BB4.Part120Join005
import SchneewolfMath.BusyBeaver.BB4.Part120Tree000
import SchneewolfMath.BusyBeaver.BB4.Part120Tree005
import SchneewolfMath.BusyBeaver.BB4.Part120Tree012
import SchneewolfMath.BusyBeaver.BB4.Part120Tree032
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def p0 : PartialMachine 4 := unpackPartial4 61263297
noncomputable def d0 : SubtreeDB4 := (.node 1090456749 ⟨4,4,false,p3961,b3961⟩ (.node 661626144 ⟨4,4,false,p1349,b1349⟩ (.node 404327781 ⟨4,4,false,p595,b595⟩ (.node 318561660 ⟨4,4,false,p2,b2⟩ (.node 232795539 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 490093902 ⟨4,4,false,p1348,b1348⟩ .empty .empty)) (.node 833158386 ⟨4,4,false,p3255,b3255⟩ (.node 747392265 ⟨4,4,false,p2230,b2230⟩ .empty .empty) (.node 918924507 ⟨4,4,false,p3256,b3256⟩ .empty .empty))) (.node 1519287354 ⟨4,4,false,p8253,b8253⟩ (.node 1261988991 ⟨4,4,false,p7019,b7019⟩ (.node 1176222870 ⟨4,4,false,p6090,b6090⟩ .empty .empty) (.node 1347755112 ⟨4,4,false,p8252,b8252⟩ .empty .empty)) (.node 1690819596 ⟨4,4,false,p11599,b11599⟩ (.node 1605053475 ⟨4,4,false,p10190,b10190⟩ .empty .empty) (.node 1776585717 ⟨4,4,false,p13136,b13136⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part120
