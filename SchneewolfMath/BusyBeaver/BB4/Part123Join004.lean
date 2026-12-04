import SchneewolfMath.BusyBeaver.BB4.Part123Join003
import SchneewolfMath.BusyBeaver.BB4.Part123Tree003
import SchneewolfMath.BusyBeaver.BB4.Part123Tree005
import SchneewolfMath.BusyBeaver.BB4.Part123Tree015
import SchneewolfMath.BusyBeaver.BB4.Part123Tree021
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part123
noncomputable def p0 : PartialMachine 4 := unpackPartial4 77599701
noncomputable def d0 : SubtreeDB4 := (.node 79933473 ⟨4,3,false,p1897,b1897⟩ (.node 78961068 ⟨4,3,false,p1509,b1509⟩ (.node 78377625 ⟨4,3,false,p787,b787⟩ (.node 78183144 ⟨4,3,false,p402,b402⟩ (.node 77988663 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 78572106 ⟨4,4,false,p788,b788⟩ .empty .empty)) (.node 79350030 ⟨4,3,false,p1511,b1511⟩ (.node 79155549 ⟨4,3,false,p1510,b1510⟩ .empty .empty) (.node 79544511 ⟨4,4,false,p1512,b1512⟩ .empty .empty))) (.node 80905878 ⟨4,3,false,p5533,b5533⟩ (.node 80322435 ⟨4,3,false,p3931,b3931⟩ (.node 80127954 ⟨4,3,false,p3210,b3210⟩ .empty .empty) (.node 80516916 ⟨4,4,false,p3932,b3932⟩ .empty .empty)) (.node 81294840 ⟨4,3,false,p5535,b5535⟩ (.node 81100359 ⟨4,3,false,p5534,b5534⟩ .empty .empty) (.node 81489321 ⟨4,4,false,p5536,b5536⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part123
