import SchneewolfMath.BusyBeaver.BB4.Part175Join006
import SchneewolfMath.BusyBeaver.BB4.Part175Tree007
import SchneewolfMath.BusyBeaver.BB4.Part175Tree042
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def p0 : PartialMachine 4 := unpackPartial4 49015404
noncomputable def d0 : SubtreeDB4 := (.node 49126536 ⟨4,3,false,p8969,b8969⟩ (.node 49080231 ⟨4,3,false,p3717,b3717⟩ (.node 49052448 ⟨4,3,false,p1971,b1971⟩ (.node 49043187 ⟨4,3,false,p1218,b1218⟩ (.node 49033926 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 49061709 ⟨4,4,false,p1972,b1972⟩ .empty .empty)) (.node 49098753 ⟨4,3,false,p5799,b5799⟩ (.node 49089492 ⟨4,3,false,p4742,b4742⟩ .empty .empty) (.node 49108014 ⟨4,4,false,p6920,b6920⟩ .empty .empty))) (.node 49172841 ⟨4,3,false,p12381,b12381⟩ (.node 49145058 ⟨4,3,false,p10731,b10731⟩ (.node 49135797 ⟨4,3,false,p10010,b10010⟩ .empty .empty) (.node 49154319 ⟨4,4,false,p10732,b10732⟩ .empty .empty)) (.node 49191363 ⟨4,3,false,p14415,b14415⟩ (.node 49182102 ⟨4,3,false,p13614,b13614⟩ .empty .empty) (.node 49200624 ⟨4,4,false,p15744,b15744⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part175
