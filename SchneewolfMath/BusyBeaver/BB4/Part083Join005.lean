import SchneewolfMath.BusyBeaver.BB4.Part083Join004
import SchneewolfMath.BusyBeaver.BB4.Part083Tree013
import SchneewolfMath.BusyBeaver.BB4.Part083Tree040
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part083
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3898007
noncomputable def d0 : SubtreeDB4 := (.node 1033091459 ⟨4,4,false,p3273,b3273⟩ (.node 604260854 ⟨4,4,false,p3269,b3269⟩ (.node 346962491 ⟨4,4,false,p1955,b1955⟩ (.node 261196370 ⟨4,4,false,p1074,b1074⟩ (.node 175430249 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 432728612 ⟨4,4,false,p2660,b2660⟩ .empty .empty)) (.node 775793096 ⟨4,4,false,p3271,b3271⟩ (.node 690026975 ⟨4,4,false,p3270,b3270⟩ .empty .empty) (.node 861559217 ⟨4,4,false,p3272,b3272⟩ .empty .empty))) (.node 1461922064 ⟨4,4,false,p10205,b10205⟩ (.node 1204623701 ⟨4,4,false,p7435,b7435⟩ (.node 1118857580 ⟨4,4,false,p5434,b5434⟩ .empty .empty) (.node 1290389822 ⟨4,4,false,p8972,b8972⟩ .empty .empty)) (.node 1633454306 ⟨4,4,false,p10207,b10207⟩ (.node 1547688185 ⟨4,4,false,p10206,b10206⟩ .empty .empty) (.node 1719220427 ⟨4,4,false,p10208,b10208⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part083
