import SchneewolfMath.BusyBeaver.BB4.Part163Join004
import SchneewolfMath.BusyBeaver.BB4.Part163Tree000
import SchneewolfMath.BusyBeaver.BB4.Part163Tree007
import SchneewolfMath.BusyBeaver.BB4.Part163Tree018
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part163
noncomputable def p0 : PartialMachine 4 := unpackPartial4 135405
noncomputable def d0 : SubtreeDB4 := (.node 2469177 ⟨4,3,false,p4025,b4025⟩ (.node 1496772 ⟨4,3,false,p821,b821⟩ (.node 913329 ⟨4,3,false,p3,b3⟩ (.node 718848 ⟨4,3,false,p2,b2⟩ (.node 524367 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 1107810 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 1885734 ⟨4,3,false,p1879,b1879⟩ (.node 1691253 ⟨4,3,false,p1878,b1878⟩ .empty .empty) (.node 2080215 ⟨4,4,false,p2504,b2504⟩ .empty .empty))) (.node 3441582 ⟨4,3,false,p5885,b5885⟩ (.node 2858139 ⟨4,3,false,p4779,b4779⟩ (.node 2663658 ⟨4,3,false,p4778,b4778⟩ .empty .empty) (.node 3052620 ⟨4,4,false,p4780,b4780⟩ .empty .empty)) (.node 3830544 ⟨4,3,false,p8015,b8015⟩ (.node 3636063 ⟨4,3,false,p7326,b7326⟩ .empty .empty) (.node 4025025 ⟨4,4,false,p8912,b8912⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part163
