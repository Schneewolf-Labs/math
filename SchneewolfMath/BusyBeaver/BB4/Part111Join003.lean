import SchneewolfMath.BusyBeaver.BB4.Part111Join002
import SchneewolfMath.BusyBeaver.BB4.Part111Tree000
import SchneewolfMath.BusyBeaver.BB4.Part111Tree005
import SchneewolfMath.BusyBeaver.BB4.Part111Tree008
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part111
noncomputable def p0 : PartialMachine 4 := unpackPartial4 16338186
noncomputable def d0 : SubtreeDB4 := (.node 18671958 ⟨4,3,false,p361,b361⟩ (.node 17699553 ⟨4,3,false,p213,b213⟩ (.node 17116110 ⟨4,3,false,p3,b3⟩ (.node 16921629 ⟨4,3,false,p2,b2⟩ (.node 16727148 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 17310591 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 18088515 ⟨4,3,false,p215,b215⟩ (.node 17894034 ⟨4,3,false,p214,b214⟩ .empty .empty) (.node 18282996 ⟨4,4,false,p216,b216⟩ .empty .empty))) (.node 19644363 ⟨4,3,false,p2045,b2045⟩ (.node 19060920 ⟨4,3,false,p1275,b1275⟩ (.node 18866439 ⟨4,3,false,p1274,b1274⟩ .empty .empty) (.node 19255401 ⟨4,4,false,p1276,b1276⟩ .empty .empty)) (.node 20033325 ⟨4,3,false,p2047,b2047⟩ (.node 19838844 ⟨4,3,false,p2046,b2046⟩ .empty .empty) (.node 20227806 ⟨4,4,false,p2048,b2048⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part111
