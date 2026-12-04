import SchneewolfMath.BusyBeaver.BB4.Part200Join004
import SchneewolfMath.BusyBeaver.BB4.Part200Tree016
import SchneewolfMath.BusyBeaver.BB4.Part200Tree045
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3898017
noncomputable def d0 : SubtreeDB4 := (.node 1033091469 ⟨4,4,false,p4073,b4073⟩ (.node 604260864 ⟨4,4,false,p4069,b4069⟩ (.node 346962501 ⟨4,4,false,p2227,b2227⟩ (.node 261196380 ⟨4,4,false,p1154,b1154⟩ (.node 175430259 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 432728622 ⟨4,4,false,p3204,b3204⟩ .empty .empty)) (.node 775793106 ⟨4,4,false,p4071,b4071⟩ (.node 690026985 ⟨4,4,false,p4070,b4070⟩ .empty .empty) (.node 861559227 ⟨4,4,false,p4072,b4072⟩ .empty .empty))) (.node 1461922074 ⟨4,4,false,p11405,b11405⟩ (.node 1204623711 ⟨4,4,false,p8251,b8251⟩ (.node 1118857590 ⟨4,4,false,p6250,b6250⟩ .empty .empty) (.node 1290389832 ⟨4,4,false,p9948,b9948⟩ .empty .empty)) (.node 1633454316 ⟨4,4,false,p11407,b11407⟩ (.node 1547688195 ⟨4,4,false,p11406,b11406⟩ .empty .empty) (.node 1719220437 ⟨4,4,false,p11408,b11408⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part200
