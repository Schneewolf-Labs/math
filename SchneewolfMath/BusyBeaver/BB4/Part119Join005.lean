import SchneewolfMath.BusyBeaver.BB4.Part119Join004
import SchneewolfMath.BusyBeaver.BB4.Part119Tree000
import SchneewolfMath.BusyBeaver.BB4.Part119Tree007
import SchneewolfMath.BusyBeaver.BB4.Part119Tree015
import SchneewolfMath.BusyBeaver.BB4.Part119Tree027
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part119
noncomputable def p0 : PartialMachine 4 := unpackPartial4 57179196
noncomputable def d0 : SubtreeDB4 := (.node 59512968 ⟨4,3,false,p2841,b2841⟩ (.node 58540563 ⟨4,3,false,p821,b821⟩ (.node 57957120 ⟨4,3,false,p3,b3⟩ (.node 57762639 ⟨4,3,false,p2,b2⟩ (.node 57568158 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 58151601 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 58929525 ⟨4,3,false,p1927,b1927⟩ (.node 58735044 ⟨4,3,false,p1414,b1414⟩ .empty .empty) (.node 59124006 ⟨4,4,false,p1928,b1928⟩ .empty .empty))) (.node 60485373 ⟨4,3,false,p4973,b4973⟩ (.node 59901930 ⟨4,3,false,p3979,b3979⟩ (.node 59707449 ⟨4,3,false,p3978,b3978⟩ .empty .empty) (.node 60096411 ⟨4,4,false,p3980,b3980⟩ .empty .empty)) (.node 60874335 ⟨4,3,false,p6847,b6847⟩ (.node 60679854 ⟨4,3,false,p6078,b6078⟩ .empty .empty) (.node 61068816 ⟨4,4,false,p6848,b6848⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part119
