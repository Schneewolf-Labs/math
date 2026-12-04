import SchneewolfMath.BusyBeaver.BB4.Part069Join002
import SchneewolfMath.BusyBeaver.BB4.Part069Tree000
import SchneewolfMath.BusyBeaver.BB4.Part069Tree001
import SchneewolfMath.BusyBeaver.BB4.Part069Tree003
import SchneewolfMath.BusyBeaver.BB4.Part069Tree007
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part069
noncomputable def p0 : PartialMachine 4 := unpackPartial4 591830
noncomputable def d0 : SubtreeDB4 := (.node 702962 ⟨4,3,false,p345,b345⟩ (.node 656657 ⟨4,3,false,p213,b213⟩ (.node 628874 ⟨4,3,false,p3,b3⟩ (.node 619613 ⟨4,3,false,p2,b2⟩ (.node 610352 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 638135 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 675179 ⟨4,3,false,p215,b215⟩ (.node 665918 ⟨4,3,false,p214,b214⟩ .empty .empty) (.node 684440 ⟨4,4,false,p216,b216⟩ .empty .empty))) (.node 749267 ⟨4,3,false,p2013,b2013⟩ (.node 721484 ⟨4,3,false,p987,b987⟩ (.node 712223 ⟨4,3,false,p346,b346⟩ .empty .empty) (.node 730745 ⟨4,4,false,p988,b988⟩ .empty .empty)) (.node 767789 ⟨4,3,false,p2015,b2015⟩ (.node 758528 ⟨4,3,false,p2014,b2014⟩ .empty .empty) (.node 777050 ⟨4,4,false,p2016,b2016⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part069
