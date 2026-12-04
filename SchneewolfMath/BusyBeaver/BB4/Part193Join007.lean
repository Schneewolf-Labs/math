import SchneewolfMath.BusyBeaver.BB4.Part193Join006
import SchneewolfMath.BusyBeaver.BB4.Part193Tree000
import SchneewolfMath.BusyBeaver.BB4.Part193Tree022
import SchneewolfMath.BusyBeaver.BB4.Part193Tree064
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def p0 : PartialMachine 4 := unpackPartial4 2342169
noncomputable def d0 : SubtreeDB4 := (.node 2342421 ⟨4,3,false,p8633,b8633⟩ (.node 2342316 ⟨4,3,false,p5621,b5621⟩ (.node 2342253 ⟨4,3,false,p1155,b1155⟩ (.node 2342232 ⟨4,3,false,p2,b2⟩ (.node 2342211 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 2342274 ⟨4,4,false,p2820,b2820⟩ .empty .empty)) (.node 2342358 ⟨4,3,false,p6391,b6391⟩ (.node 2342337 ⟨4,3,false,p5622,b5622⟩ .empty .empty) (.node 2342379 ⟨4,4,false,p7464,b7464⟩ .empty .empty))) (.node 2342526 ⟨4,3,false,p16125,b16125⟩ (.node 2342463 ⟨4,3,false,p11499,b11499⟩ (.node 2342442 ⟨4,3,false,p9754,b9754⟩ .empty .empty) (.node 2342484 ⟨4,4,false,p13164,b13164⟩ .empty .empty)) (.node 2342568 ⟨4,3,false,p16911,b16911⟩ (.node 2342547 ⟨4,3,false,p16126,b16126⟩ .empty .empty) (.node 2342589 ⟨4,4,false,p17920,b17920⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part193
