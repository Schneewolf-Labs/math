import SchneewolfMath.BusyBeaver.BB4.Part173Join002
import SchneewolfMath.BusyBeaver.BB4.Part173Tree000
import SchneewolfMath.BusyBeaver.BB4.Part173Tree002
import SchneewolfMath.BusyBeaver.BB4.Part173Tree006
import SchneewolfMath.BusyBeaver.BB4.Part173Tree009
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part173
noncomputable def p0 : PartialMachine 4 := unpackPartial4 36763101
noncomputable def d0 : SubtreeDB4 := (.node 39096873 ⟨4,3,false,p969,b969⟩ (.node 38124468 ⟨4,3,false,p197,b197⟩ (.node 37541025 ⟨4,3,false,p3,b3⟩ (.node 37346544 ⟨4,3,false,p2,b2⟩ (.node 37152063 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 37735506 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 38513430 ⟨4,3,false,p567,b567⟩ (.node 38318949 ⟨4,3,false,p198,b198⟩ .empty .empty) (.node 38707911 ⟨4,4,false,p568,b568⟩ .empty .empty))) (.node 40069278 ⟨4,3,false,p2493,b2493⟩ (.node 39485835 ⟨4,3,false,p1771,b1771⟩ (.node 39291354 ⟨4,3,false,p1770,b1770⟩ .empty .empty) (.node 39680316 ⟨4,4,false,p1772,b1772⟩ .empty .empty)) (.node 40458240 ⟨4,3,false,p2495,b2495⟩ (.node 40263759 ⟨4,3,false,p2494,b2494⟩ .empty .empty) (.node 40652721 ⟨4,4,false,p2496,b2496⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part173
