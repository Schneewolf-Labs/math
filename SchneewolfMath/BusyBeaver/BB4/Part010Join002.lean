import SchneewolfMath.BusyBeaver.BB4.Part010Join001
import SchneewolfMath.BusyBeaver.BB4.Part010Tree000
import SchneewolfMath.BusyBeaver.BB4.Part010Tree001
import SchneewolfMath.BusyBeaver.BB4.Part010Tree002
import SchneewolfMath.BusyBeaver.BB4.Part010Tree003
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part010
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1946582
noncomputable def d0 : SubtreeDB4 := (.node 1031140034 ⟨4,4,false,p9,b9⟩ (.node 602309429 ⟨4,4,false,p5,b5⟩ (.node 345011066 ⟨4,4,false,p3,b3⟩ (.node 259244945 ⟨4,4,false,p2,b2⟩ (.node 173478824 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 430777187 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 773841671 ⟨4,4,false,p7,b7⟩ (.node 688075550 ⟨4,4,false,p6,b6⟩ .empty .empty) (.node 859607792 ⟨4,4,false,p8,b8⟩ .empty .empty))) (.node 1459970639 ⟨4,4,false,p573,b573⟩ (.node 1202672276 ⟨4,4,false,p315,b315⟩ (.node 1116906155 ⟨4,4,false,p314,b314⟩ .empty .empty) (.node 1288438397 ⟨4,4,false,p572,b572⟩ .empty .empty)) (.node 1631502881 ⟨4,4,false,p943,b943⟩ (.node 1545736760 ⟨4,4,false,p574,b574⟩ .empty .empty) (.node 1717269002 ⟨4,4,false,p944,b944⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part010
