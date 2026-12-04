import SchneewolfMath.BusyBeaver.BB4.Part124Join004
import SchneewolfMath.BusyBeaver.BB4.Part124Tree004
import SchneewolfMath.BusyBeaver.BB4.Part124Tree007
import SchneewolfMath.BusyBeaver.BB4.Part124Tree011
import SchneewolfMath.BusyBeaver.BB4.Part124Tree033
import SchneewolfMath.BusyBeaver.BB4.Part124Tree036
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part124
noncomputable def p0 : PartialMachine 4 := unpackPartial4 81683802
noncomputable def d0 : SubtreeDB4 := (.node 1110877254 ⟨4,4,false,p2969,b2969⟩ (.node 682046649 ⟨4,4,false,p1877,b1877⟩ (.node 424748286 ⟨4,4,false,p1267,b1267⟩ (.node 338982165 ⟨4,4,false,p642,b642⟩ (.node 253216044 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 510514407 ⟨4,4,false,p1268,b1268⟩ .empty .empty)) (.node 853578891 ⟨4,4,false,p2679,b2679⟩ (.node 767812770 ⟨4,4,false,p1878,b1878⟩ .empty .empty) (.node 939345012 ⟨4,4,false,p2968,b2968⟩ .empty .empty))) (.node 1539707859 ⟨4,4,false,p8413,b8413⟩ (.node 1282409496 ⟨4,4,false,p6027,b6027⟩ (.node 1196643375 ⟨4,4,false,p4762,b4762⟩ .empty .empty) (.node 1368175617 ⟨4,4,false,p7340,b7340⟩ .empty .empty)) (.node 1711240101 ⟨4,4,false,p8415,b8415⟩ (.node 1625473980 ⟨4,4,false,p8414,b8414⟩ .empty .empty) (.node 1797006222 ⟨4,4,false,p9280,b9280⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part124
