import SchneewolfMath.BusyBeaver.BB4.Part048Join004
import SchneewolfMath.BusyBeaver.BB4.Part048Tree002
import SchneewolfMath.BusyBeaver.BB4.Part048Tree007
import SchneewolfMath.BusyBeaver.BB4.Part048Tree029
import SchneewolfMath.BusyBeaver.BB4.Part048Tree034
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part048
noncomputable def p0 : PartialMachine 4 := unpackPartial4 181259
noncomputable def d0 : SubtreeDB4 := (.node 2515031 ⟨4,3,false,p2921,b2921⟩ (.node 1542626 ⟨4,3,false,p1941,b1941⟩ (.node 959183 ⟨4,3,false,p595,b595⟩ (.node 764702 ⟨4,3,false,p594,b594⟩ (.node 570221 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 1153664 ⟨4,4,false,p1060,b1060⟩ .empty .empty)) (.node 1931588 ⟨4,3,false,p1943,b1943⟩ (.node 1737107 ⟨4,3,false,p1942,b1942⟩ .empty .empty) (.node 2126069 ⟨4,4,false,p1944,b1944⟩ .empty .empty))) (.node 3487436 ⟨4,3,false,p7517,b7517⟩ (.node 2903993 ⟨4,3,false,p4779,b4779⟩ (.node 2709512 ⟨4,3,false,p3978,b3978⟩ .empty .empty) (.node 3098474 ⟨4,4,false,p5676,b5676⟩ .empty .empty)) (.node 3876398 ⟨4,3,false,p8671,b8671⟩ (.node 3681917 ⟨4,3,false,p7518,b7518⟩ .empty .empty) (.node 4070879 ⟨4,4,false,p8672,b8672⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part048
