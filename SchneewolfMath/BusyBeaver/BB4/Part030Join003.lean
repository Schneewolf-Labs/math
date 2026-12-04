import SchneewolfMath.BusyBeaver.BB4.Part030Join002
import SchneewolfMath.BusyBeaver.BB4.Part030Tree000
import SchneewolfMath.BusyBeaver.BB4.Part030Tree003
import SchneewolfMath.BusyBeaver.BB4.Part030Tree006
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part030
noncomputable def p0 : PartialMachine 4 := unpackPartial4 2532230
noncomputable def d0 : SubtreeDB4 := (.node 51541442 ⟨4,3,false,p457,b457⟩ (.node 31120937 ⟨4,3,false,p197,b197⟩ (.node 18868634 ⟨4,3,false,p3,b3⟩ (.node 14784533 ⟨4,3,false,p2,b2⟩ (.node 10700432 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 22952735 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 39289139 ⟨4,3,false,p199,b199⟩ (.node 35205038 ⟨4,3,false,p198,b198⟩ .empty .empty) (.node 43373240 ⟨4,4,false,p200,b200⟩ .empty .empty))) (.node 71961947 ⟨4,3,false,p1565,b1565⟩ (.node 59709644 ⟨4,3,false,p859,b859⟩ (.node 55625543 ⟨4,3,false,p858,b858⟩ .empty .empty) (.node 63793745 ⟨4,4,false,p860,b860⟩ .empty .empty)) (.node 80130149 ⟨4,3,false,p1567,b1567⟩ (.node 76046048 ⟨4,3,false,p1566,b1566⟩ .empty .empty) (.node 84214250 ⟨4,4,false,p2256,b2256⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part030
