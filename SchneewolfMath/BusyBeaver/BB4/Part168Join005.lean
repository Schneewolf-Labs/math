import SchneewolfMath.BusyBeaver.BB4.Part168Join004
import SchneewolfMath.BusyBeaver.BB4.Part168Tree000
import SchneewolfMath.BusyBeaver.BB4.Part168Tree009
import SchneewolfMath.BusyBeaver.BB4.Part168Tree019
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def p0 : PartialMachine 4 := unpackPartial4 12258495
noncomputable def d0 : SubtreeDB4 := (.node 14592267 ⟨4,3,false,p3673,b3673⟩ (.node 13619862 ⟨4,3,false,p837,b837⟩ (.node 13036419 ⟨4,3,false,p3,b3⟩ (.node 12841938 ⟨4,3,false,p2,b2⟩ (.node 12647457 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 13230900 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 14008824 ⟨4,3,false,p2375,b2375⟩ (.node 13814343 ⟨4,3,false,p1798,b1798⟩ .empty .empty) (.node 14203305 ⟨4,4,false,p2376,b2376⟩ .empty .empty))) (.node 15564672 ⟨4,3,false,p6013,b6013⟩ (.node 14981229 ⟨4,3,false,p4827,b4827⟩ (.node 14786748 ⟨4,3,false,p4826,b4826⟩ .empty .empty) (.node 15175710 ⟨4,4,false,p4828,b4828⟩ .empty .empty)) (.node 15953634 ⟨4,3,false,p8303,b8303⟩ (.node 15759153 ⟨4,3,false,p7566,b7566⟩ .empty .empty) (.node 16148115 ⟨4,4,false,p8976,b8976⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part168
