import SchneewolfMath.BusyBeaver.BB4.Part177Join004
import SchneewolfMath.BusyBeaver.BB4.Part177Tree000
import SchneewolfMath.BusyBeaver.BB4.Part177Tree010
import SchneewolfMath.BusyBeaver.BB4.Part177Tree019
import SchneewolfMath.BusyBeaver.BB4.Part177Tree031
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part177
noncomputable def p0 : PartialMachine 4 := unpackPartial4 57183606
noncomputable def d0 : SubtreeDB4 := (.node 59517378 ⟨4,3,false,p3833,b3833⟩ (.node 58544973 ⟨4,3,false,p869,b869⟩ (.node 57961530 ⟨4,3,false,p3,b3⟩ (.node 57767049 ⟨4,3,false,p2,b2⟩ (.node 57572568 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 58156011 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 58933935 ⟨4,3,false,p2663,b2663⟩ (.node 58739454 ⟨4,3,false,p1766,b1766⟩ .empty .empty) (.node 59128416 ⟨4,4,false,p2664,b2664⟩ .empty .empty))) (.node 60489783 ⟨4,3,false,p5869,b5869⟩ (.node 59906340 ⟨4,3,false,p4907,b4907⟩ (.node 59711859 ⟨4,3,false,p4906,b4906⟩ .empty .empty) (.node 60100821 ⟨4,4,false,p4908,b4908⟩ .empty .empty)) (.node 60878745 ⟨4,3,false,p7791,b7791⟩ (.node 60684264 ⟨4,3,false,p6942,b6942⟩ .empty .empty) (.node 61073226 ⟨4,4,false,p7792,b7792⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part177
