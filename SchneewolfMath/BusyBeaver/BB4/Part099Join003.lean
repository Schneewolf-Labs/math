import SchneewolfMath.BusyBeaver.BB4.Part099Join002
import SchneewolfMath.BusyBeaver.BB4.Part099Tree000
import SchneewolfMath.BusyBeaver.BB4.Part099Tree002
import SchneewolfMath.BusyBeaver.BB4.Part099Tree007
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part099
noncomputable def p0 : PartialMachine 4 := unpackPartial4 38385
noncomputable def d0 : SubtreeDB4 := (.node 2372157 ⟨4,3,false,p361,b361⟩ (.node 1399752 ⟨4,3,false,p181,b181⟩ (.node 816309 ⟨4,3,false,p3,b3⟩ (.node 621828 ⟨4,3,false,p2,b2⟩ (.node 427347 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 1010790 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 1788714 ⟨4,3,false,p183,b183⟩ (.node 1594233 ⟨4,3,false,p182,b182⟩ .empty .empty) (.node 1983195 ⟨4,4,false,p184,b184⟩ .empty .empty))) (.node 3344562 ⟨4,3,false,p1501,b1501⟩ (.node 2761119 ⟨4,3,false,p747,b747⟩ (.node 2566638 ⟨4,3,false,p746,b746⟩ .empty .empty) (.node 2955600 ⟨4,4,false,p748,b748⟩ .empty .empty)) (.node 3733524 ⟨4,3,false,p1903,b1903⟩ (.node 3539043 ⟨4,3,false,p1902,b1902⟩ .empty .empty) (.node 3928005 ⟨4,4,false,p1904,b1904⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part099
