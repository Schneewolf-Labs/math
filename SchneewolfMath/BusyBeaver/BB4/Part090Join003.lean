import SchneewolfMath.BusyBeaver.BB4.Part090Join002
import SchneewolfMath.BusyBeaver.BB4.Part090Tree000
import SchneewolfMath.BusyBeaver.BB4.Part090Tree001
import SchneewolfMath.BusyBeaver.BB4.Part090Tree005
import SchneewolfMath.BusyBeaver.BB4.Part090Tree007
import SchneewolfMath.BusyBeaver.BB4.Part090Tree008
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part090
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1089
noncomputable def d0 : SubtreeDB4 := (.node 2334861 ⟨4,3,false,p505,b505⟩ (.node 1362456 ⟨4,3,false,p261,b261⟩ (.node 779013 ⟨4,3,false,p3,b3⟩ (.node 584532 ⟨4,3,false,p2,b2⟩ (.node 390051 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 973494 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 1751418 ⟨4,3,false,p263,b263⟩ (.node 1556937 ⟨4,3,false,p262,b262⟩ .empty .empty) (.node 1945899 ⟨4,4,false,p264,b264⟩ .empty .empty))) (.node 3307266 ⟨4,3,false,p2029,b2029⟩ (.node 2723823 ⟨4,3,false,p1307,b1307⟩ (.node 2529342 ⟨4,3,false,p1306,b1306⟩ .empty .empty) (.node 2918304 ⟨4,4,false,p1308,b1308⟩ .empty .empty)) (.node 3696228 ⟨4,3,false,p2031,b2031⟩ (.node 3501747 ⟨4,3,false,p2030,b2030⟩ .empty .empty) (.node 3890709 ⟨4,4,false,p2032,b2032⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part090
