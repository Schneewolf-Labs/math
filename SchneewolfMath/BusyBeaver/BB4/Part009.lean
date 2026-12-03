import SchneewolfMath.BusyBeaver.BB4Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part009
noncomputable def db : CertificateDB4 := .empty
noncomputable def seed : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 2)) else (if b then none else none)
theorem bound : SubtreeBound4 5 3 false seed :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part009
