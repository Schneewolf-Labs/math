import SchneewolfMath.BusyBeaver.BB4.Part058Join004
import SchneewolfMath.BusyBeaver.BB4.Part058Tree000
import SchneewolfMath.BusyBeaver.BB4.Part058Tree004
import SchneewolfMath.BusyBeaver.BB4.Part058Tree011
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def p0 : PartialMachine 4 := unpackPartial4 2339954
noncomputable def d0 : SubtreeDB4 := (.node 2451086 ⟨4,3,false,p2873,b2873⟩ (.node 2404781 ⟨4,3,false,p645,b645⟩ (.node 2376998 ⟨4,3,false,p3,b3⟩ (.node 2367737 ⟨4,3,false,p2,b2⟩ (.node 2358476 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 2386259 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 2423303 ⟨4,3,false,p1191,b1191⟩ (.node 2414042 ⟨4,3,false,p1190,b1190⟩ .empty .empty) (.node 2432564 ⟨4,4,false,p1752,b1752⟩ .empty .empty))) (.node 2497391 ⟨4,3,false,p3821,b3821⟩ (.node 2469608 ⟨4,3,false,p2875,b2875⟩ (.node 2460347 ⟨4,3,false,p2874,b2874⟩ .empty .empty) (.node 2478869 ⟨4,4,false,p2876,b2876⟩ .empty .empty)) (.node 2515913 ⟨4,3,false,p6095,b6095⟩ (.node 2506652 ⟨4,3,false,p4974,b4974⟩ .empty .empty) (.node 2525174 ⟨4,4,false,p7584,b7584⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part058
