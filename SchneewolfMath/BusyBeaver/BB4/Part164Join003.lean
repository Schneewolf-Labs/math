import SchneewolfMath.BusyBeaver.BB4.Part164Join002
import SchneewolfMath.BusyBeaver.BB4.Part164Tree000
import SchneewolfMath.BusyBeaver.BB4.Part164Tree003
import SchneewolfMath.BusyBeaver.BB4.Part164Tree006
import SchneewolfMath.BusyBeaver.BB4.Part164Tree011
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part164
noncomputable def p0 : PartialMachine 4 := unpackPartial4 163188
noncomputable def d0 : SubtreeDB4 := (.node 163440 ⟨4,2,false,p1703,b1703⟩ (.node 163335 ⟨4,2,false,p820,b820⟩ (.node 163251 ⟨4,2,false,p2,b2⟩ (.node 163230 ⟨4,2,false,p1,b1⟩ .empty .empty) (.node 163272 ⟨4,3,false,p3,b3⟩ .empty .empty)) (.node 163377 ⟨4,3,false,p822,b822⟩ (.node 163356 ⟨4,2,false,p821,b821⟩ .empty .empty) .empty)) (.node 163545 ⟨4,2,false,p2810,b2810⟩ (.node 163482 ⟨4,3,false,p1705,b1705⟩ (.node 163461 ⟨4,2,false,p1704,b1704⟩ .empty .empty) .empty) (.node 163587 ⟨4,3,false,p2812,b2812⟩ (.node 163566 ⟨4,2,false,p2811,b2811⟩ .empty .empty) .empty)))
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part164
