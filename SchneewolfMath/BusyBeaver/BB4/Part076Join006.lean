import SchneewolfMath.BusyBeaver.BB4.Part076Join005
import SchneewolfMath.BusyBeaver.BB4.Part076Tree003
import SchneewolfMath.BusyBeaver.BB4.Part076Tree013
import SchneewolfMath.BusyBeaver.BB4.Part076Tree046
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def p0 : PartialMachine 4 := unpackPartial4 2342159
noncomputable def d0 : SubtreeDB4 := (.node 2342411 ⟨4,3,false,p5897,b5897⟩ (.node 2342306 ⟨4,3,false,p3509,b3509⟩ (.node 2342243 ⟨4,3,false,p995,b995⟩ (.node 2342222 ⟨4,3,false,p994,b994⟩ (.node 2342201 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 2342264 ⟨4,4,false,p1956,b1956⟩ .empty .empty)) (.node 2342348 ⟨4,3,false,p3911,b3911⟩ (.node 2342327 ⟨4,3,false,p3510,b3510⟩ .empty .empty) (.node 2342369 ⟨4,4,false,p4840,b4840⟩ .empty .empty))) (.node 2342516 ⟨4,3,false,p11629,b11629⟩ (.node 2342453 ⟨4,3,false,p8283,b8283⟩ (.node 2342432 ⟨4,3,false,p6794,b6794⟩ .empty .empty) (.node 2342474 ⟨4,4,false,p9468,b9468⟩ .empty .empty)) (.node 2342558 ⟨4,3,false,p12431,b12431⟩ (.node 2342537 ⟨4,3,false,p11630,b11630⟩ .empty .empty) (.node 2342579 ⟨4,4,false,p13376,b13376⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part076
