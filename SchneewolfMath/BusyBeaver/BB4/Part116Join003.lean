import SchneewolfMath.BusyBeaver.BB4.Part116Join002
import SchneewolfMath.BusyBeaver.BB4.Part116Tree000
import SchneewolfMath.BusyBeaver.BB4.Part116Tree001
import SchneewolfMath.BusyBeaver.BB4.Part116Tree003
import SchneewolfMath.BusyBeaver.BB4.Part116Tree013
import SchneewolfMath.BusyBeaver.BB4.Part116Tree016
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part116
noncomputable def p0 : PartialMachine 4 := unpackPartial4 40842792
noncomputable def d0 : SubtreeDB4 := (.node 1070036244 ⟨4,4,false,p793,b793⟩ (.node 641205639 ⟨4,4,false,p421,b421⟩ (.node 383907276 ⟨4,4,false,p211,b211⟩ (.node 298141155 ⟨4,4,false,p2,b2⟩ (.node 212375034 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 469673397 ⟨4,4,false,p420,b420⟩ .empty .empty)) (.node 812737881 ⟨4,4,false,p647,b647⟩ (.node 726971760 ⟨4,4,false,p422,b422⟩ .empty .empty) (.node 898504002 ⟨4,4,false,p792,b792⟩ .empty .empty))) (.node 1498866849 ⟨4,4,false,p3533,b3533⟩ (.node 1241568486 ⟨4,4,false,p2843,b2843⟩ (.node 1155802365 ⟨4,4,false,p2042,b2042⟩ .empty .empty) (.node 1327334607 ⟨4,4,false,p3532,b3532⟩ .empty .empty)) (.node 1670399091 ⟨4,4,false,p3535,b3535⟩ (.node 1584632970 ⟨4,4,false,p3534,b3534⟩ .empty .empty) (.node 1756165212 ⟨4,4,false,p4064,b4064⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part116
