import SchneewolfMath.BusyBeaver.BB4.Part057Tree020
import SchneewolfMath.BusyBeaver.BB4.Part057Tree021
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part057
noncomputable def p5166 : PartialMachine 4 := unpackPartial4 37567511990
noncomputable def d5166 : SubtreeDB4 := (.node 37616521202 ⟨2,4,false,p5271,b5271⟩ (.node 37596100697 ⟨2,4,false,p5235,b5235⟩ (.node 37583848394 ⟨2,4,false,p5201,b5201⟩ (.node 37579764293 ⟨2,4,false,p5184,b5184⟩ (.node 37575680192 ⟨2,4,false,p5167,b5167⟩ .empty .empty) .empty) (.node 37587932495 ⟨2,4,false,p5218,b5218⟩ .empty .empty)) (.node 37604268899 ⟨2,4,false,p5269,b5269⟩ (.node 37600184798 ⟨2,4,false,p5252,b5252⟩ .empty .empty) (.node 37608353000 ⟨2,4,false,p5270,b5270⟩ .empty .empty))) (.node 37636941707 ⟨2,4,false,p5307,b5307⟩ (.node 37624689404 ⟨2,4,false,p5305,b5305⟩ (.node 37620605303 ⟨2,4,false,p5288,b5288⟩ .empty .empty) (.node 37628773505 ⟨2,4,false,p5306,b5306⟩ .empty .empty)) (.node 37645109909 ⟨2,4,false,p5341,b5341⟩ (.node 37641025808 ⟨2,4,false,p5324,b5324⟩ .empty .empty) (.node 37649194010 ⟨2,4,false,p5342,b5342⟩ .empty .empty))))
theorem b5166 : SubtreeBound4 3 4 false p5166 :=
  checkPartition4_sound d5166 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part057
