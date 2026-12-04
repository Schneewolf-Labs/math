import SchneewolfMath.BusyBeaver.BB4.Part115Join002
import SchneewolfMath.BusyBeaver.BB4.Part115Tree000
import SchneewolfMath.BusyBeaver.BB4.Part115Tree004
import SchneewolfMath.BusyBeaver.BB4.Part115Tree007
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part115
noncomputable def p0 : PartialMachine 4 := unpackPartial4 36758691
noncomputable def d0 : SubtreeDB4 := (.node 39092463 ⟨4,3,false,p377,b377⟩ (.node 38120058 ⟨4,3,false,p229,b229⟩ (.node 37536615 ⟨4,3,false,p3,b3⟩ (.node 37342134 ⟨4,3,false,p2,b2⟩ (.node 37147653 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 37731096 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 38509020 ⟨4,3,false,p231,b231⟩ (.node 38314539 ⟨4,3,false,p230,b230⟩ .empty .empty) (.node 38703501 ⟨4,4,false,p232,b232⟩ .empty .empty))) (.node 40064868 ⟨4,3,false,p1869,b1869⟩ (.node 39481425 ⟨4,3,false,p1179,b1179⟩ (.node 39286944 ⟨4,3,false,p1178,b1178⟩ .empty .empty) (.node 39675906 ⟨4,4,false,p1180,b1180⟩ .empty .empty)) (.node 40453830 ⟨4,3,false,p1871,b1871⟩ (.node 40259349 ⟨4,3,false,p1870,b1870⟩ .empty .empty) (.node 40648311 ⟨4,4,false,p1872,b1872⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part115
