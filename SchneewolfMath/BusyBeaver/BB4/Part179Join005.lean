import SchneewolfMath.BusyBeaver.BB4.Part179Join004
import SchneewolfMath.BusyBeaver.BB4.Part179Tree000
import SchneewolfMath.BusyBeaver.BB4.Part179Tree005
import SchneewolfMath.BusyBeaver.BB4.Part179Tree011
import SchneewolfMath.BusyBeaver.BB4.Part179Tree034
import SchneewolfMath.BusyBeaver.BB4.Part179Tree041
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part179
noncomputable def p0 : PartialMachine 4 := unpackPartial4 69435909
noncomputable def d0 : SubtreeDB4 := (.node 69436161 ⟨4,3,false,p6393,b6393⟩ (.node 69436056 ⟨4,3,false,p2901,b2901⟩ (.node 69435993 ⟨4,3,false,p1283,b1283⟩ (.node 69435972 ⟨4,3,false,p2,b2⟩ (.node 69435951 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 69436014 ⟨4,4,false,p1284,b1284⟩ .empty .empty)) (.node 69436098 ⟨4,3,false,p4359,b4359⟩ (.node 69436077 ⟨4,3,false,p2902,b2902⟩ .empty .empty) (.node 69436119 ⟨4,4,false,p5032,b5032⟩ .empty .empty))) (.node 69436266 ⟨4,3,false,p10493,b10493⟩ (.node 69436203 ⟨4,3,false,p8667,b8667⟩ (.node 69436182 ⟨4,3,false,p7322,b7322⟩ .empty .empty) (.node 69436224 ⟨4,4,false,p8668,b8668⟩ .empty .empty)) (.node 69436308 ⟨4,3,false,p10495,b10495⟩ (.node 69436287 ⟨4,3,false,p10494,b10494⟩ .empty .empty) (.node 69436329 ⟨4,4,false,p11248,b11248⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part179
