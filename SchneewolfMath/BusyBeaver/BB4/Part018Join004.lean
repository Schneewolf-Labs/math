import SchneewolfMath.BusyBeaver.BB4.Part018Join003
import SchneewolfMath.BusyBeaver.BB4.Part018Tree003
import SchneewolfMath.BusyBeaver.BB4.Part018Tree018
import SchneewolfMath.BusyBeaver.BB4.Part018Tree022
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part018
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3891392
noncomputable def d0 : SubtreeDB4 := (.node 1033084844 ⟨4,4,false,p985,b985⟩ (.node 604254239 ⟨4,4,false,p981,b981⟩ (.node 346955876 ⟨4,4,false,p531,b531⟩ (.node 261189755 ⟨4,4,false,p306,b306⟩ (.node 175423634 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 432721997 ⟨4,4,false,p740,b740⟩ .empty .empty)) (.node 775786481 ⟨4,4,false,p983,b983⟩ (.node 690020360 ⟨4,4,false,p982,b982⟩ .empty .empty) (.node 861552602 ⟨4,4,false,p984,b984⟩ .empty .empty))) (.node 1461915449 ⟨4,4,false,p4765,b4765⟩ (.node 1204617086 ⟨4,4,false,p3019,b3019⟩ (.node 1118850965 ⟨4,4,false,p2202,b2202⟩ .empty .empty) (.node 1290383207 ⟨4,4,false,p4092,b4092⟩ .empty .empty)) (.node 1633447691 ⟨4,4,false,p5711,b5711⟩ (.node 1547681570 ⟨4,4,false,p4766,b4766⟩ .empty .empty) (.node 1719213812 ⟨4,4,false,p5712,b5712⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part018
