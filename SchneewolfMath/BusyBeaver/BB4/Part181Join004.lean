import SchneewolfMath.BusyBeaver.BB4.Part181Join003
import SchneewolfMath.BusyBeaver.BB4.Part181Tree005
import SchneewolfMath.BusyBeaver.BB4.Part181Tree010
import SchneewolfMath.BusyBeaver.BB4.Part181Tree012
import SchneewolfMath.BusyBeaver.BB4.Part181Tree023
import SchneewolfMath.BusyBeaver.BB4.Part181Tree030
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part181
noncomputable def p0 : PartialMachine 4 := unpackPartial4 77604111
noncomputable def d0 : SubtreeDB4 := (.node 79937883 ⟨4,3,false,p3721,b3721⟩ (.node 78965478 ⟨4,3,false,p2693,b2693⟩ (.node 78382035 ⟨4,3,false,p1379,b1379⟩ (.node 78187554 ⟨4,3,false,p802,b802⟩ (.node 77993073 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 78576516 ⟨4,4,false,p1380,b1380⟩ .empty .empty)) (.node 79354440 ⟨4,3,false,p3255,b3255⟩ (.node 79159959 ⟨4,3,false,p2694,b2694⟩ .empty .empty) (.node 79548921 ⟨4,4,false,p3256,b3256⟩ .empty .empty))) (.node 80910288 ⟨4,3,false,p7613,b7613⟩ (.node 80326845 ⟨4,3,false,p5819,b5819⟩ (.node 80132364 ⟨4,3,false,p5002,b5002⟩ .empty .empty) (.node 80521326 ⟨4,4,false,p5820,b5820⟩ .empty .empty)) (.node 81299250 ⟨4,3,false,p7615,b7615⟩ (.node 81104769 ⟨4,3,false,p7614,b7614⟩ .empty .empty) (.node 81493731 ⟨4,4,false,p7616,b7616⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part181
