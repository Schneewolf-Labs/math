import SchneewolfMath.BusyBeaver.BB4.Part134Join002
import SchneewolfMath.BusyBeaver.BB4.Part134Tree000
import SchneewolfMath.BusyBeaver.BB4.Part134Tree016
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part134
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1948797
noncomputable def d0 : SubtreeDB4 := (.node 1031142249 ⟨4,4,false,p233,b233⟩ (.node 602311644 ⟨4,4,false,p229,b229⟩ (.node 345013281 ⟨4,4,false,p3,b3⟩ (.node 259247160 ⟨4,4,false,p2,b2⟩ (.node 173481039 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 430779402 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 773843886 ⟨4,4,false,p231,b231⟩ (.node 688077765 ⟨4,4,false,p230,b230⟩ .empty .empty) (.node 859610007 ⟨4,4,false,p232,b232⟩ .empty .empty))) (.node 1459972854 ⟨4,4,false,p4029,b4029⟩ (.node 1202674491 ⟨4,4,false,p2123,b2123⟩ (.node 1116908370 ⟨4,4,false,p1434,b1434⟩ .empty .empty) (.node 1288440612 ⟨4,4,false,p2652,b2652⟩ .empty .empty)) (.node 1631505096 ⟨4,4,false,p4031,b4031⟩ (.node 1545738975 ⟨4,4,false,p4030,b4030⟩ .empty .empty) (.node 1717271217 ⟨4,4,false,p4032,b4032⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part134
