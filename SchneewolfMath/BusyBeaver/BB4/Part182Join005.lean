import SchneewolfMath.BusyBeaver.BB4.Part182Tree062
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part182
noncomputable def p15551 : PartialMachine 4 := unpackPartial4 37733015331
noncomputable def d15551 : SubtreeDB4 := (.node 37735349103 ⟨2,4,false,p15608,b15608⟩ (.node 37734376698 ⟨2,4,false,p15588,b15588⟩ (.node 37733793255 ⟨2,4,false,p15586,b15586⟩ (.node 37733598774 ⟨2,4,false,p15569,b15569⟩ (.node 37733404293 ⟨2,4,false,p15552,b15552⟩ .empty .empty) .empty) (.node 37733987736 ⟨2,4,false,p15587,b15587⟩ .empty .empty)) (.node 37734765660 ⟨2,4,false,p15606,b15606⟩ (.node 37734571179 ⟨2,4,false,p15589,b15589⟩ .empty .empty) (.node 37734960141 ⟨2,4,false,p15607,b15607⟩ .empty .empty))) (.node 37736321508 ⟨2,4,false,p15644,b15644⟩ (.node 37735738065 ⟨2,4,false,p15642,b15642⟩ (.node 37735543584 ⟨2,4,false,p15625,b15625⟩ .empty .empty) (.node 37735932546 ⟨2,4,false,p15643,b15643⟩ .empty .empty)) (.node 37736710470 ⟨2,4,false,p15646,b15646⟩ (.node 37736515989 ⟨2,4,false,p15645,b15645⟩ .empty .empty) (.node 37736904951 ⟨2,4,false,p15647,b15647⟩ .empty .empty))))
theorem b15551 : SubtreeBound4 3 4 false p15551 :=
  checkPartition4_sound d15551 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part182
