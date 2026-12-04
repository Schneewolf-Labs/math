import SchneewolfMath.BusyBeaver.BB4.Part079Join006
import SchneewolfMath.BusyBeaver.BB4.Part079Tree006
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def p0 : PartialMachine 4 := unpackPartial4 2925602
noncomputable def d0 : SubtreeDB4 := (.node 21615988094 ⟨4,4,false,p6889,b6889⟩ (.node 12610545389 ⟨4,4,false,p3877,b3877⟩ (.node 7207279766 ⟨4,4,false,p1587,b1587⟩ (.node 5406191225 ⟨4,4,false,p1586,b1586⟩ (.node 3605102684 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 9008368307 ⟨4,4,false,p2980,b2980⟩ .empty .empty)) (.node 16212722471 ⟨4,4,false,p5799,b5799⟩ (.node 14411633930 ⟨4,4,false,p4950,b4950⟩ .empty .empty) (.node 18013811012 ⟨4,4,false,p6648,b6648⟩ .empty .empty))) (.node 30621430799 ⟨4,4,false,p13533,b13533⟩ (.node 25218165176 ⟨4,4,false,p10619,b10619⟩ (.node 23417076635 ⟨4,4,false,p8698,b8698⟩ .empty .empty) (.node 27019253717 ⟨4,4,false,p12204,b12204⟩ .empty .empty)) (.node 34223607881 ⟨4,4,false,p15855,b15855⟩ (.node 32422519340 ⟨4,4,false,p14718,b14718⟩ .empty .empty) (.node 36024696422 ⟨4,4,false,p16848,b16848⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part079
