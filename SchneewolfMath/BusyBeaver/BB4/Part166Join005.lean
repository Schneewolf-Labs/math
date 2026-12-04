import SchneewolfMath.BusyBeaver.BB4.Part166Join004
import SchneewolfMath.BusyBeaver.BB4.Part166Tree012
import SchneewolfMath.BusyBeaver.BB4.Part166Tree025
import SchneewolfMath.BusyBeaver.BB4.Part166Tree034
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part166
noncomputable def p0 : PartialMachine 4 := unpackPartial4 181710
noncomputable def d0 : SubtreeDB4 := (.node 49190922 ⟨4,3,false,p5353,b5353⟩ (.node 28770417 ⟨4,3,false,p3061,b3061⟩ (.node 16518114 ⟨4,3,false,p1587,b1587⟩ (.node 12434013 ⟨4,3,false,p898,b898⟩ (.node 8349912 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 20602215 ⟨4,4,false,p1956,b1956⟩ .empty .empty)) (.node 36938619 ⟨4,3,false,p3671,b3671⟩ (.node 32854518 ⟨4,3,false,p3062,b3062⟩ .empty .empty) (.node 41022720 ⟨4,4,false,p4216,b4216⟩ .empty .empty))) (.node 69611427 ⟨4,3,false,p8589,b8589⟩ (.node 57359124 ⟨4,3,false,p6411,b6411⟩ (.node 53275023 ⟨4,3,false,p6410,b6410⟩ .empty .empty) (.node 61443225 ⟨4,4,false,p7132,b7132⟩ .empty .empty)) (.node 77779629 ⟨4,3,false,p8591,b8591⟩ (.node 73695528 ⟨4,3,false,p8590,b8590⟩ .empty .empty) (.node 81863730 ⟨4,4,false,p9216,b9216⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part166
