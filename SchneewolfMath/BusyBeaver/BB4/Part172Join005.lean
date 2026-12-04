import SchneewolfMath.BusyBeaver.BB4.Part172Join004
import SchneewolfMath.BusyBeaver.BB4.Part172Tree000
import SchneewolfMath.BusyBeaver.BB4.Part172Tree006
import SchneewolfMath.BusyBeaver.BB4.Part172Tree029
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part172
noncomputable def p0 : PartialMachine 4 := unpackPartial4 32679000
noncomputable def d0 : SubtreeDB4 := (.node 32790132 ⟨4,3,false,p3465,b3465⟩ (.node 32743827 ⟨4,3,false,p1765,b1765⟩ (.node 32716044 ⟨4,3,false,p595,b595⟩ (.node 32706783 ⟨4,3,false,p2,b2⟩ (.node 32697522 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 32725305 ⟨4,4,false,p964,b964⟩ .empty .empty)) (.node 32762349 ⟨4,3,false,p2407,b2407⟩ (.node 32753088 ⟨4,3,false,p1766,b1766⟩ .empty .empty) (.node 32771610 ⟨4,4,false,p2792,b2792⟩ .empty .empty))) (.node 32836437 ⟨4,3,false,p7453,b7453⟩ (.node 32808654 ⟨4,3,false,p5291,b5291⟩ (.node 32799393 ⟨4,3,false,p4634,b4634⟩ .empty .empty) (.node 32817915 ⟨4,4,false,p5916,b5916⟩ .empty .empty)) (.node 32854959 ⟨4,3,false,p7455,b7455⟩ (.node 32845698 ⟨4,3,false,p7454,b7454⟩ .empty .empty) (.node 32864220 ⟨4,4,false,p8256,b8256⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part172
