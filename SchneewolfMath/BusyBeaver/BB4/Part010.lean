import SchneewolfMath.BusyBeaver.BB4Check

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part010
noncomputable def c0M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, some 1) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .L, some 2) else (false, .L, some 2)) else if q.val = 2 then (if b then (false, .L, none) else (false, .R, some 3)) else (if b then (true, .R, some 3) else (true, .L, some 0))
noncomputable def c0t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,0],[3,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,3,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨0,3,[0,0],[3,3],0⟩ .empty .empty)) (.node ⟨1,3,[0,0],[0,3],3⟩ (.node ⟨1,3,[0,0],[0,0],3⟩ (.node ⟨1,0,[0,0],[0,3],0⟩ .empty .empty) .empty) (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty))) (.node ⟨3,0,[3,0],[3,0],3⟩ (.node ⟨3,0,[3,0],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,3],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨3,0,[3,0],[0,3],3⟩ .empty .empty)) (.node ⟨3,3,[0,0],[0,0],3⟩ (.node ⟨3,0,[3,0],[3,3],3⟩ .empty .empty) (.node ⟨3,3,[0,0],[0,3],3⟩ .empty .empty))))
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨[[0,0]],[[0,0],[0,3],[3,0],[3,3]],c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 1) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 2) else (false, .R, some 3)) else (if b then (true, .L, some 3) else (true, .L, some 0))
noncomputable def c1t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,0],[3,0],0⟩ (.node ⟨1,3,[0,0],[3,3],3⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[3,3],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty)) (.node ⟨1,3,[0,0],[0,0],3⟩ (.node ⟨1,0,[3,3],[0,0],0⟩ .empty .empty) (.node ⟨1,3,[0,0],[3,0],3⟩ .empty .empty))) (.node ⟨1,3,[3,3],[0,0],3⟩ (.node ⟨1,3,[3,0],[3,0],3⟩ (.node ⟨1,3,[3,0],[0,0],3⟩ .empty .empty) (.node ⟨1,3,[3,0],[3,3],3⟩ .empty .empty)) (.node ⟨1,3,[3,3],[3,3],3⟩ (.node ⟨1,3,[3,3],[3,0],3⟩ .empty .empty) (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty)))) (.node ⟨2,3,[3,3],[3,0],3⟩ (.node ⟨2,3,[3,0],[0,0],3⟩ (.node ⟨2,3,[0,0],[3,0],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[3,3],0⟩ .empty .empty) .empty) (.node ⟨2,3,[0,0],[3,3],3⟩ .empty .empty)) (.node ⟨2,3,[3,0],[3,3],3⟩ (.node ⟨2,3,[3,0],[3,0],3⟩ .empty .empty) (.node ⟨2,3,[3,3],[0,0],3⟩ .empty .empty))) (.node ⟨3,0,[0,0],[3,3],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[3,3],[3,3],3⟩ .empty .empty) (.node ⟨3,0,[0,0],[3,0],3⟩ .empty .empty)) (.node ⟨3,3,[0,0],[3,0],3⟩ (.node ⟨3,3,[0,0],[0,0],3⟩ .empty .empty) (.node ⟨3,3,[0,0],[3,3],3⟩ .empty .empty)))))
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨[[0,0],[3,0],[3,3]],[[0,0],[3,0],[3,3]],c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 1) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 2) else (false, .R, some 3)) else (if b then (true, .R, some 0) else (true, .L, some 0))
noncomputable def c2t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,0],[3,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,3],[3,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨0,0,[3,0],[3,0],0⟩ (.node ⟨0,0,[3,0],[0,0],0⟩ .empty .empty) .empty)) (.node ⟨1,3,[0,0],[0,0],3⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,3],[0,0],0⟩ .empty .empty) .empty) (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[0,3],[0,0],3⟩ .empty .empty) .empty))) (.node ⟨2,3,[0,3],[0,0],3⟩ (.node ⟨2,0,[3,0],[0,0],0⟩ (.node ⟨2,0,[0,3],[3,0],0⟩ (.node ⟨2,0,[0,3],[0,0],0⟩ .empty .empty) .empty) (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[3,0],[3,0],0⟩ .empty .empty) .empty)) (.node ⟨3,3,[0,0],[0,0],3⟩ (.node ⟨3,0,[0,3],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨3,3,[0,3],[0,0],3⟩ .empty .empty))))
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0]],[[0,0]],c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 1) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (false, .L, some 0) else (true, .L, some 0))
noncomputable def c3t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[0,0],[3,0],3⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,3],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨0,0,[0,0],[3,3],0⟩ .empty .empty)) (.node ⟨1,0,[3,3],[0,0],0⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,0],[3,0],0⟩ .empty .empty) .empty) (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty))) (.node ⟨2,3,[3,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[0,3],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[3,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨2,3,[0,0],[0,0],3⟩ .empty .empty)) (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) (.node ⟨3,3,[0,0],[3,0],0⟩ .empty .empty))))
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨[[0,0],[3,0]],[[0,0],[3,0]],c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 1) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (false, .L, some 1) else (true, .L, some 0))
noncomputable def c4t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[0,0],[0,3],3⟩ (.node ⟨1,0,[3,0],[0,3],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,0,[0,0],[3,3],0⟩ .empty .empty)) (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,3],0⟩ .empty .empty) .empty)) (.node ⟨1,0,[3,3],[0,3],0⟩ (.node ⟨1,0,[3,3],[0,0],0⟩ (.node ⟨1,0,[3,0],[3,0],0⟩ .empty .empty) .empty) (.node ⟨1,3,[0,0],[0,0],3⟩ (.node ⟨1,0,[3,3],[3,0],0⟩ .empty .empty) .empty))) (.node ⟨2,3,[3,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[3,0],[0,0],3⟩ (.node ⟨1,3,[0,0],[3,0],3⟩ .empty .empty) (.node ⟨1,3,[3,0],[0,3],3⟩ .empty .empty)) (.node ⟨2,3,[0,0],[0,3],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ .empty .empty) .empty)) (.node ⟨3,0,[0,0],[0,3],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[3,0],[0,3],3⟩ .empty .empty) .empty) (.node ⟨3,3,[0,0],[3,0],0⟩ (.node ⟨3,0,[0,0],[3,0],3⟩ .empty .empty) .empty))))
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨[[0,0],[3,0]],[[0,0],[0,3],[3,0]],c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 1) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (false, .L, some 2) else (true, .L, some 0))
noncomputable def c5t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[3,0],[0,0],3⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[3,3],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty)) (.node ⟨1,3,[0,0],[0,0],3⟩ (.node ⟨1,0,[3,3],[0,0],0⟩ .empty .empty) (.node ⟨1,3,[0,0],[3,0],3⟩ .empty .empty))) (.node ⟨2,3,[3,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[0,3],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨2,3,[0,0],[0,0],3⟩ .empty .empty)) (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) (.node ⟨3,3,[0,0],[3,0],0⟩ .empty .empty))))
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨[[0,0],[3,0]],[[0,0],[3,0]],c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 1) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (false, .L, some 3) else (true, .L, some 0))
noncomputable def c6t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[0,0],[0,3],3⟩ (.node ⟨1,0,[3,0],[0,3],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,0,[0,0],[3,3],0⟩ .empty .empty)) (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,3],0⟩ .empty .empty) .empty)) (.node ⟨1,0,[3,3],[0,3],0⟩ (.node ⟨1,0,[3,3],[0,0],0⟩ (.node ⟨1,0,[3,0],[3,0],0⟩ .empty .empty) .empty) (.node ⟨1,3,[0,0],[0,0],3⟩ (.node ⟨1,0,[3,3],[3,0],0⟩ .empty .empty) .empty))) (.node ⟨2,3,[3,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[3,0],[0,0],3⟩ (.node ⟨1,3,[0,0],[3,0],3⟩ .empty .empty) (.node ⟨1,3,[3,0],[0,3],3⟩ .empty .empty)) (.node ⟨2,3,[0,0],[0,3],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ .empty .empty) .empty)) (.node ⟨3,0,[0,0],[0,3],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[3,0],[0,3],3⟩ .empty .empty) .empty) (.node ⟨3,3,[0,0],[3,0],0⟩ (.node ⟨3,0,[0,0],[3,0],3⟩ .empty .empty) .empty))))
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨[[0,0],[3,0]],[[0,0],[0,3],[3,0]],c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 1) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (false, .R, some 1) else (true, .L, some 0))
noncomputable def c7t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[0,0],[3,0],3⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,0,[0,0],[3,3],0⟩ .empty .empty)) (.node ⟨1,0,[3,3],[0,0],0⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty) (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty))) (.node ⟨2,3,[3,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[3,0],[0,0],3⟩ .empty .empty) (.node ⟨2,3,[0,0],[0,0],3⟩ .empty .empty)) (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) (.node ⟨3,3,[0,0],[3,0],0⟩ .empty .empty))))
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨[[0,0],[3,0]],[[0,0],[3,0]],c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 1) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (false, .R, some 2) else (true, .L, some 0))
noncomputable def c8t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[0,0],[3,0],3⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,0,[0,0],[3,3],0⟩ .empty .empty)) (.node ⟨1,0,[3,3],[0,0],0⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty) (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty))) (.node ⟨2,3,[3,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[3,0],[0,0],3⟩ .empty .empty) (.node ⟨2,3,[0,0],[0,0],3⟩ .empty .empty)) (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) (.node ⟨3,3,[0,0],[3,0],0⟩ .empty .empty))))
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨[[0,0],[3,0]],[[0,0],[3,0]],c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 1) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (false, .R, some 3) else (true, .L, some 0))
noncomputable def c9t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[3,0],[0,0],3⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[3,3],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty)) (.node ⟨1,3,[0,0],[0,0],3⟩ (.node ⟨1,0,[3,3],[0,0],0⟩ .empty .empty) (.node ⟨1,3,[0,0],[3,0],3⟩ .empty .empty))) (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨2,3,[3,0],[0,0],3⟩ .empty .empty)) (.node ⟨3,3,[0,0],[0,0],0⟩ (.node ⟨3,0,[0,0],[3,0],3⟩ .empty .empty) (.node ⟨3,3,[0,0],[3,0],0⟩ .empty .empty))))
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨[[0,0],[3,0]],[[0,0],[3,0]],c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 1) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (true, .L, some 0) else (true, .L, some 0))
noncomputable def c10t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[0,0],[3,0],3⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,0,[0,0],[3,3],0⟩ .empty .empty)) (.node ⟨1,0,[3,3],[0,0],0⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty) (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty))) (.node ⟨2,3,[3,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[3,0],[0,0],3⟩ .empty .empty) (.node ⟨2,3,[0,0],[0,0],3⟩ .empty .empty)) (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) (.node ⟨3,3,[0,0],[3,0],3⟩ .empty .empty))))
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨[[0,0],[3,0]],[[0,0],[3,0]],c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 1) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (true, .L, some 1) else (true, .L, some 0))
noncomputable def c11t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[3,3],[0,0],3⟩ (.node ⟨1,0,[3,3],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,0,[0,0],[3,3],0⟩ .empty .empty)) (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,0],[3,3],0⟩ .empty .empty) .empty)) (.node ⟨1,3,[3,0],[0,0],3⟩ (.node ⟨1,3,[0,0],[3,0],3⟩ (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty) (.node ⟨1,3,[0,0],[3,3],3⟩ .empty .empty)) (.node ⟨1,3,[3,0],[3,3],3⟩ (.node ⟨1,3,[3,0],[3,0],3⟩ .empty .empty) .empty))) (.node ⟨2,3,[3,3],[0,0],3⟩ (.node ⟨2,0,[0,0],[0,3],0⟩ (.node ⟨1,3,[3,3],[3,3],3⟩ (.node ⟨1,3,[3,3],[3,0],3⟩ .empty .empty) (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty)) (.node ⟨2,3,[3,0],[0,0],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ .empty .empty) .empty)) (.node ⟨3,3,[0,0],[3,0],3⟩ (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) (.node ⟨3,0,[0,0],[3,3],3⟩ .empty .empty)) (.node ⟨3,3,[3,3],[3,0],3⟩ (.node ⟨3,3,[3,0],[3,0],3⟩ .empty .empty) .empty))))
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨[[0,0],[3,0],[3,3]],[[0,0],[3,0],[3,3]],c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 1) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (true, .L, some 2) else (true, .L, some 0))
noncomputable def c12t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[3,0],[0,0],3⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[3,3],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty)) (.node ⟨1,3,[0,0],[0,0],3⟩ (.node ⟨1,0,[3,3],[0,0],0⟩ .empty .empty) (.node ⟨1,3,[0,0],[3,0],3⟩ .empty .empty))) (.node ⟨2,3,[3,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[3,3],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨2,3,[0,0],[0,0],3⟩ .empty .empty)) (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) (.node ⟨3,3,[0,0],[3,0],3⟩ .empty .empty))))
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨[[0,0],[3,0]],[[0,0],[3,0]],c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 1) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (true, .L, some 3) else (true, .L, some 0))
noncomputable def c13t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[3,3],[3,3],3⟩ (.node ⟨1,3,[0,0],[3,0],3⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,0,[0,0],[3,3],0⟩ .empty .empty)) (.node ⟨1,0,[3,3],[0,0],0⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty) (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty))) (.node ⟨1,3,[3,0],[3,3],3⟩ (.node ⟨1,3,[3,0],[0,0],3⟩ (.node ⟨1,3,[0,0],[3,3],3⟩ .empty .empty) (.node ⟨1,3,[3,0],[3,0],3⟩ .empty .empty)) (.node ⟨1,3,[3,3],[3,0],3⟩ (.node ⟨1,3,[3,3],[0,0],3⟩ .empty .empty) .empty))) (.node ⟨3,0,[0,0],[3,3],3⟩ (.node ⟨2,3,[3,3],[0,0],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨2,3,[3,0],[0,0],3⟩ .empty .empty)) (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) .empty)) (.node ⟨3,3,[3,0],[3,3],3⟩ (.node ⟨3,3,[0,0],[3,3],3⟩ (.node ⟨3,3,[0,0],[3,0],3⟩ .empty .empty) (.node ⟨3,3,[3,0],[3,0],3⟩ .empty .empty)) (.node ⟨3,3,[3,3],[3,3],3⟩ (.node ⟨3,3,[3,3],[3,0],3⟩ .empty .empty) .empty))))
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨[[0,0],[3,0],[3,3]],[[0,0],[3,0],[3,3]],c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 1) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (true, .R, some 1) else (true, .L, some 0))
noncomputable def c14t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[0,0],[3,0],3⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,0,[0,0],[3,3],0⟩ .empty .empty)) (.node ⟨1,0,[3,3],[0,0],0⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty) (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty))) (.node ⟨2,3,[3,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[3,0],[0,0],3⟩ .empty .empty) (.node ⟨2,3,[0,0],[0,0],3⟩ .empty .empty)) (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) (.node ⟨3,3,[0,0],[3,0],3⟩ .empty .empty))))
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨[[0,0],[3,0]],[[0,0],[3,0]],c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 1) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (true, .R, some 2) else (true, .L, some 0))
noncomputable def c15t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[0,0],[3,0],3⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,0,[0,0],[3,3],0⟩ .empty .empty)) (.node ⟨1,0,[3,3],[0,0],0⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty) (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty))) (.node ⟨2,3,[3,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[3,0],[0,0],3⟩ .empty .empty) (.node ⟨2,3,[0,0],[0,0],3⟩ .empty .empty)) (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) (.node ⟨3,3,[0,0],[3,0],3⟩ .empty .empty))))
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨[[0,0],[3,0]],[[0,0],[3,0]],c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, some 3) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 1) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .R, some 3) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .L, some 0))
noncomputable def c16t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[0,0],[0,0],3⟩ (.node ⟨1,0,[0,0],[0,3],0⟩ (.node ⟨0,3,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,3,[0,0],[3,3],0⟩ .empty .empty) .empty)) (.node ⟨1,0,[3,0],[3,0],0⟩ (.node ⟨1,0,[3,0],[0,3],0⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[3,0],[3,3],0⟩ .empty .empty))) (.node ⟨3,0,[0,0],[0,3],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[0,0],[0,3],3⟩ .empty .empty) .empty) (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[0,0],[0,3],3⟩ .empty .empty) .empty)) (.node ⟨3,0,[3,0],[3,0],3⟩ (.node ⟨3,0,[3,0],[0,3],3⟩ (.node ⟨3,0,[3,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨3,0,[3,0],[3,3],3⟩ .empty .empty))))
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨[[0,0]],[[0,0],[0,3],[3,0],[3,3]],c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, some 0) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (false, .L, none) else (false, .R, some 3)) else (if b then (false, .R, some 2) else (true, .L, some 0))
noncomputable def c17t : GhostNGram.LocalTree 4 := (.node ⟨1,0,[0,3],[3,0],0⟩ (.node ⟨0,0,[0,3],[3,3],0⟩ (.node ⟨0,0,[0,0],[3,3],0⟩ (.node ⟨0,0,[0,0],[0,3],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,0,[0,0],[3,0],0⟩ .empty .empty)) (.node ⟨0,0,[0,3],[3,0],0⟩ (.node ⟨0,0,[0,3],[0,3],0⟩ .empty .empty) .empty)) (.node ⟨0,3,[0,3],[3,0],0⟩ (.node ⟨0,0,[3,0],[3,3],0⟩ (.node ⟨0,0,[3,0],[0,3],0⟩ .empty .empty) (.node ⟨0,3,[0,0],[3,0],0⟩ .empty .empty)) (.node ⟨1,0,[0,0],[3,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty) .empty))) (.node ⟨2,0,[0,3],[0,3],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[0,0],[3,0],3⟩ (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty) (.node ⟨1,3,[0,3],[3,0],3⟩ .empty .empty)) (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨2,0,[0,0],[0,3],0⟩ .empty .empty) .empty)) (.node ⟨3,0,[0,3],[3,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,0,[3,0],[0,3],0⟩ .empty .empty) (.node ⟨3,0,[0,0],[3,0],3⟩ .empty .empty)) (.node ⟨3,3,[3,0],[0,0],0⟩ (.node ⟨3,0,[3,0],[0,0],3⟩ .empty .empty) .empty))))
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0]],[[0,0],[3,0]],c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, some 0) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (false, .L, none) else (false, .R, some 3)) else (if b then (true, .R, some 2) else (true, .L, some 0))
noncomputable def c18t : GhostNGram.LocalTree 4 := (.node ⟨1,0,[0,3],[3,0],0⟩ (.node ⟨0,0,[3,0],[3,0],0⟩ (.node ⟨0,0,[0,3],[0,3],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,3],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨0,0,[0,0],[3,3],0⟩ .empty .empty)) (.node ⟨0,0,[0,3],[3,3],0⟩ (.node ⟨0,0,[0,3],[3,0],0⟩ .empty .empty) (.node ⟨0,0,[3,0],[0,3],0⟩ .empty .empty))) (.node ⟨0,3,[0,0],[3,0],0⟩ (.node ⟨0,0,[3,3],[3,0],0⟩ (.node ⟨0,0,[3,3],[0,3],0⟩ (.node ⟨0,0,[3,0],[3,3],0⟩ .empty .empty) .empty) (.node ⟨0,0,[3,3],[3,3],0⟩ .empty .empty)) (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,3,[0,3],[3,0],0⟩ .empty .empty) (.node ⟨1,0,[0,0],[3,0],0⟩ .empty .empty)))) (.node ⟨2,0,[3,0],[0,3],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[0,3],[0,0],3⟩ (.node ⟨1,3,[0,0],[3,0],3⟩ (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨1,3,[0,3],[3,0],3⟩ .empty .empty)) (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨2,0,[0,0],[0,3],0⟩ .empty .empty) (.node ⟨2,0,[0,3],[0,3],0⟩ .empty .empty))) (.node ⟨3,0,[0,3],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,0,[3,3],[0,3],0⟩ (.node ⟨2,0,[3,3],[0,0],0⟩ .empty .empty) .empty) (.node ⟨3,0,[0,0],[3,0],3⟩ .empty .empty)) (.node ⟨3,0,[3,0],[0,0],3⟩ (.node ⟨3,0,[0,3],[3,0],3⟩ .empty .empty) (.node ⟨3,3,[3,0],[0,0],3⟩ .empty .empty)))))
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0],[3,3]],[[0,0],[3,0]],c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, some 1) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (false, .L, none) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .L, some 0))
noncomputable def c19t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[0,0],[0,3],3⟩ (.node ⟨0,3,[0,0],[3,3],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,3,[0,0],[3,0],0⟩ .empty .empty)) (.node ⟨1,0,[0,0],[0,3],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty))) (.node ⟨3,0,[3,0],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨3,0,[0,0],[0,3],3⟩ .empty .empty)) (.node ⟨3,0,[3,0],[3,0],3⟩ (.node ⟨3,0,[3,0],[0,3],3⟩ .empty .empty) (.node ⟨3,0,[3,0],[3,3],3⟩ .empty .empty))))
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨[[0,0]],[[0,0],[0,3],[3,0],[3,3]],c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, some 2) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (false, .L, none) else (false, .R, some 3)) else (if b then (false, .R, some 0) else (true, .L, some 0))
noncomputable def c20t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[0,0],[3,0],3⟩ (.node ⟨0,0,[0,3],[3,3],0⟩ (.node ⟨0,0,[0,0],[3,3],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨0,0,[0,3],[3,0],0⟩ (.node ⟨0,0,[0,3],[0,0],0⟩ .empty .empty) .empty)) (.node ⟨0,3,[0,3],[3,0],0⟩ (.node ⟨0,3,[0,0],[3,0],0⟩ (.node ⟨0,0,[3,0],[3,3],0⟩ .empty .empty) .empty) (.node ⟨1,3,[0,0],[0,0],3⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty) .empty))) (.node ⟨2,0,[3,0],[0,3],0⟩ (.node ⟨2,0,[0,0],[0,3],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[0,3],[3,0],3⟩ .empty .empty) .empty) (.node ⟨2,0,[0,3],[0,3],0⟩ (.node ⟨2,0,[0,3],[0,0],0⟩ .empty .empty) .empty)) (.node ⟨3,0,[0,3],[3,0],3⟩ (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨3,3,[3,0],[0,0],0⟩ (.node ⟨3,0,[3,0],[0,0],3⟩ .empty .empty) .empty))))
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0]],[[0,0],[3,0]],c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, some 2) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (false, .L, none) else (false, .R, some 3)) else (if b then (false, .R, some 1) else (true, .L, some 0))
noncomputable def c21t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[0,3],[0,0],3⟩ (.node ⟨0,0,[3,0],[3,3],0⟩ (.node ⟨0,0,[0,3],[3,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,0,[0,0],[3,3],0⟩ .empty .empty)) (.node ⟨0,0,[3,0],[3,0],0⟩ (.node ⟨0,0,[0,3],[3,3],0⟩ .empty .empty) .empty)) (.node ⟨1,0,[0,3],[0,0],0⟩ (.node ⟨0,3,[0,3],[3,0],0⟩ (.node ⟨0,3,[0,0],[3,0],0⟩ .empty .empty) (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty)) (.node ⟨1,3,[0,0],[3,0],3⟩ (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty) .empty))) (.node ⟨2,0,[3,0],[0,3],0⟩ (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[0,3],[3,0],3⟩ .empty .empty) (.node ⟨2,0,[0,0],[0,3],0⟩ .empty .empty)) (.node ⟨2,0,[3,0],[0,0],0⟩ (.node ⟨2,0,[0,3],[0,3],0⟩ .empty .empty) .empty)) (.node ⟨3,0,[0,3],[3,0],3⟩ (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) (.node ⟨3,0,[0,3],[0,0],3⟩ .empty .empty)) (.node ⟨3,3,[3,0],[0,0],0⟩ (.node ⟨3,0,[3,0],[0,0],3⟩ .empty .empty) .empty))))
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0]],[[0,0],[3,0]],c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, some 2) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (false, .L, none) else (false, .R, some 3)) else (if b then (false, .R, some 2) else (true, .L, some 0))
noncomputable def c22t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[0,3],[3,0],3⟩ (.node ⟨0,0,[3,0],[3,3],0⟩ (.node ⟨0,0,[0,0],[3,3],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨0,0,[0,3],[3,3],0⟩ (.node ⟨0,0,[0,3],[3,0],0⟩ .empty .empty) .empty)) (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,3,[0,3],[3,0],0⟩ (.node ⟨0,3,[0,0],[3,0],0⟩ .empty .empty) .empty) (.node ⟨1,3,[0,0],[3,0],3⟩ (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty) .empty))) (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨2,0,[0,0],[0,3],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨2,0,[3,0],[0,3],0⟩ (.node ⟨2,0,[0,3],[0,3],0⟩ .empty .empty) .empty)) (.node ⟨3,0,[3,0],[0,0],3⟩ (.node ⟨3,0,[0,3],[3,0],3⟩ (.node ⟨3,0,[0,0],[3,0],3⟩ .empty .empty) .empty) (.node ⟨3,3,[3,0],[0,0],0⟩ .empty .empty))))
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0]],[[0,0],[3,0]],c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, some 2) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (false, .L, none) else (false, .R, some 3)) else (if b then (false, .R, some 3) else (true, .L, some 0))
noncomputable def c23t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[0,3],[0,0],3⟩ (.node ⟨0,0,[3,0],[3,3],0⟩ (.node ⟨0,0,[0,3],[3,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,0,[0,0],[3,3],0⟩ .empty .empty)) (.node ⟨0,0,[3,0],[3,0],0⟩ (.node ⟨0,0,[0,3],[3,3],0⟩ .empty .empty) .empty)) (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,3,[0,3],[3,0],0⟩ (.node ⟨0,3,[0,0],[3,0],0⟩ .empty .empty) .empty) (.node ⟨1,3,[0,0],[3,0],3⟩ (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty) .empty))) (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[0,3],[3,0],3⟩ .empty .empty) (.node ⟨2,0,[0,0],[0,3],0⟩ .empty .empty)) (.node ⟨2,0,[3,0],[0,3],0⟩ (.node ⟨2,0,[0,3],[0,3],0⟩ .empty .empty) .empty)) (.node ⟨3,0,[0,3],[3,0],3⟩ (.node ⟨3,0,[0,3],[0,0],3⟩ (.node ⟨3,0,[0,0],[3,0],3⟩ .empty .empty) .empty) (.node ⟨3,3,[3,0],[0,0],0⟩ (.node ⟨3,0,[3,0],[0,0],3⟩ .empty .empty) .empty))))
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0]],[[0,0],[3,0]],c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, some 2) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (false, .L, none) else (false, .R, some 3)) else (if b then (true, .R, some 0) else (true, .L, some 0))
noncomputable def c24t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[0,3],[0,0],3⟩ (.node ⟨0,0,[3,3],[3,0],0⟩ (.node ⟨0,0,[0,3],[3,3],0⟩ (.node ⟨0,0,[0,0],[3,3],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨0,0,[0,3],[3,0],0⟩ .empty .empty)) (.node ⟨0,0,[3,0],[3,3],0⟩ (.node ⟨0,0,[3,0],[3,0],0⟩ .empty .empty) (.node ⟨0,0,[3,3],[0,0],0⟩ .empty .empty))) (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,3,[0,0],[3,0],0⟩ (.node ⟨0,0,[3,3],[3,3],0⟩ .empty .empty) (.node ⟨0,3,[0,3],[3,0],0⟩ .empty .empty)) (.node ⟨1,3,[0,0],[0,0],3⟩ (.node ⟨1,0,[0,3],[0,0],0⟩ .empty .empty) (.node ⟨1,3,[0,0],[3,0],3⟩ .empty .empty)))) (.node ⟨2,0,[3,3],[0,0],0⟩ (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[0,3],[3,0],3⟩ .empty .empty) (.node ⟨2,0,[0,0],[0,3],0⟩ .empty .empty)) (.node ⟨2,0,[3,0],[0,0],0⟩ (.node ⟨2,0,[0,3],[0,3],0⟩ .empty .empty) (.node ⟨2,0,[3,0],[0,3],0⟩ .empty .empty))) (.node ⟨3,0,[0,3],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,0,[3,3],[0,3],0⟩ .empty .empty) (.node ⟨3,0,[0,0],[3,0],3⟩ .empty .empty)) (.node ⟨3,0,[3,0],[0,0],3⟩ (.node ⟨3,0,[0,3],[3,0],3⟩ .empty .empty) (.node ⟨3,3,[3,0],[0,0],3⟩ .empty .empty)))))
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0],[3,3]],[[0,0],[3,0]],c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, some 2) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (false, .L, none) else (false, .R, some 3)) else (if b then (true, .R, some 2) else (true, .L, some 0))
noncomputable def c25t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[0,3],[0,0],3⟩ (.node ⟨0,0,[3,3],[3,0],0⟩ (.node ⟨0,0,[0,3],[3,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,0,[0,0],[3,3],0⟩ .empty .empty)) (.node ⟨0,0,[3,0],[3,0],0⟩ (.node ⟨0,0,[0,3],[3,3],0⟩ .empty .empty) (.node ⟨0,0,[3,0],[3,3],0⟩ .empty .empty))) (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,3,[0,0],[3,0],0⟩ (.node ⟨0,0,[3,3],[3,3],0⟩ .empty .empty) (.node ⟨0,3,[0,3],[3,0],0⟩ .empty .empty)) (.node ⟨1,3,[0,0],[3,0],3⟩ (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty) .empty))) (.node ⟨2,0,[3,3],[0,3],0⟩ (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[0,3],[3,0],3⟩ .empty .empty) (.node ⟨2,0,[0,0],[0,3],0⟩ .empty .empty)) (.node ⟨2,0,[3,0],[0,3],0⟩ (.node ⟨2,0,[0,3],[0,3],0⟩ .empty .empty) (.node ⟨2,0,[3,3],[0,0],0⟩ .empty .empty))) (.node ⟨3,0,[0,3],[3,0],3⟩ (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) (.node ⟨3,0,[0,3],[0,0],3⟩ .empty .empty)) (.node ⟨3,3,[3,0],[0,0],3⟩ (.node ⟨3,0,[3,0],[0,0],3⟩ .empty .empty) .empty))))
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0],[3,3]],[[0,0],[3,0]],c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, some 3) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (false, .L, none) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .L, some 0))
noncomputable def c26t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[0,0],[0,3],3⟩ (.node ⟨0,3,[0,0],[3,3],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,3,[0,0],[3,0],0⟩ .empty .empty)) (.node ⟨1,0,[0,0],[0,3],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty))) (.node ⟨3,0,[3,0],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨3,0,[0,0],[0,3],3⟩ .empty .empty)) (.node ⟨3,0,[3,0],[3,0],3⟩ (.node ⟨3,0,[3,0],[0,3],3⟩ .empty .empty) (.node ⟨3,0,[3,0],[3,3],3⟩ .empty .empty))))
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨[[0,0]],[[0,0],[0,3],[3,0],[3,3]],c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := fun q b => if q.val = 0 then (if b then (true, .L, some 0) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (false, .L, none) else (false, .R, some 3)) else (if b then (false, .R, some 2) else (true, .L, some 0))
noncomputable def c27t : GhostNGram.LocalTree 4 := (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,3],[3,3],0⟩ (.node ⟨0,0,[0,0],[3,3],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨0,0,[0,3],[3,0],0⟩ .empty .empty)) (.node ⟨0,3,[0,0],[3,0],3⟩ (.node ⟨0,0,[3,0],[3,3],0⟩ .empty .empty) (.node ⟨0,3,[0,3],[3,0],3⟩ .empty .empty))) (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨1,3,[0,3],[3,0],3⟩ (.node ⟨1,3,[0,0],[3,0],3⟩ (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty)) (.node ⟨3,0,[3,0],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) (.node ⟨3,3,[3,0],[0,0],0⟩ .empty .empty))))
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0]],[[0,0],[3,0]],c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := fun q b => if q.val = 0 then (if b then (true, .L, some 0) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (false, .L, none) else (false, .R, some 3)) else (if b then (true, .R, some 2) else (true, .L, some 0))
noncomputable def c28t : GhostNGram.LocalTree 4 := (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[3,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[3,3],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨0,0,[0,3],[3,3],0⟩ (.node ⟨0,0,[0,3],[3,0],0⟩ .empty .empty) .empty)) (.node ⟨0,0,[3,3],[3,3],0⟩ (.node ⟨0,0,[3,3],[3,0],0⟩ (.node ⟨0,0,[3,0],[3,3],0⟩ .empty .empty) .empty) (.node ⟨0,3,[0,3],[3,0],3⟩ (.node ⟨0,3,[0,0],[3,0],3⟩ .empty .empty) .empty))) (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨1,3,[0,3],[0,0],3⟩ (.node ⟨1,3,[0,0],[3,0],3⟩ (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[0,3],[3,0],3⟩ .empty .empty) .empty)) (.node ⟨3,0,[0,3],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,0,[3,3],[0,0],0⟩ .empty .empty) .empty) (.node ⟨3,3,[3,0],[0,0],3⟩ (.node ⟨3,0,[3,0],[0,0],3⟩ .empty .empty) .empty))))
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0],[3,3]],[[0,0],[3,0]],c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := fun q b => if q.val = 0 then (if b then (true, .L, some 1) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (false, .L, none) else (false, .R, some 3)) else (if b then (false, .R, some 3) else (true, .L, some 0))
noncomputable def c29t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[0,0,3],[3,3,0],3⟩ (.node ⟨0,3,[0,0,0],[3,0,0],3⟩ (.node ⟨0,0,[0,0,3],[3,3,3],0⟩ (.node ⟨0,0,[0,0,0],[3,3,3],0⟩ (.node ⟨0,0,[0,0,0],[3,0,0],0⟩ (.node ⟨0,0,[0,0,0],[0,0,0],0⟩ .empty .empty) .empty) (.node ⟨0,0,[0,0,3],[3,0,0],0⟩ .empty .empty)) (.node ⟨0,0,[3,0,0],[3,3,3],0⟩ (.node ⟨0,0,[0,3,0],[3,3,3],0⟩ (.node ⟨0,0,[0,3,0],[3,0,0],0⟩ .empty .empty) .empty) (.node ⟨0,0,[3,0,3],[3,3,3],0⟩ .empty .empty))) (.node ⟨1,0,[0,3,0],[3,3,0],0⟩ (.node ⟨1,0,[0,0,0],[3,3,0],0⟩ (.node ⟨1,0,[0,0,0],[0,0,0],0⟩ (.node ⟨0,3,[0,0,3],[3,0,0],3⟩ .empty .empty) .empty) (.node ⟨1,0,[0,0,3],[3,3,0],0⟩ .empty .empty)) (.node ⟨1,3,[0,0,0],[3,3,0],3⟩ (.node ⟨1,3,[0,0,0],[0,0,0],3⟩ .empty .empty) (.node ⟨1,3,[0,0,3],[0,0,0],3⟩ .empty .empty)))) (.node ⟨3,0,[0,0,0],[0,0,0],3⟩ (.node ⟨2,0,[0,0,3],[0,3,3],0⟩ (.node ⟨2,0,[0,0,0],[0,3,3],0⟩ (.node ⟨2,0,[0,0,0],[0,0,0],0⟩ (.node ⟨1,3,[0,3,0],[3,3,0],3⟩ .empty .empty) .empty) (.node ⟨2,0,[0,0,3],[0,0,0],0⟩ .empty .empty)) (.node ⟨2,0,[3,0,0],[0,3,3],0⟩ (.node ⟨2,0,[0,3,0],[0,3,3],0⟩ .empty .empty) (.node ⟨2,0,[3,0,3],[0,3,3],0⟩ .empty .empty))) (.node ⟨3,0,[3,0,0],[0,0,0],3⟩ (.node ⟨3,0,[0,0,3],[3,3,0],3⟩ (.node ⟨3,0,[0,0,3],[0,0,0],3⟩ (.node ⟨3,0,[0,0,0],[3,3,0],3⟩ .empty .empty) .empty) (.node ⟨3,0,[0,3,0],[3,3,0],3⟩ .empty .empty)) (.node ⟨3,3,[3,0,0],[3,0,0],0⟩ (.node ⟨3,3,[0,3,0],[0,0,0],0⟩ .empty .empty) (.node ⟨3,3,[3,0,3],[3,0,0],0⟩ .empty .empty)))))
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨[[0,0,0],[0,0,3],[0,3,0],[3,0,0],[3,0,3]],[[0,0,0],[3,0,0],[3,3,0]],c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 2) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := fun q b => if q.val = 0 then (if b then (true, .L, some 1) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (false, .L, none) else (false, .R, some 3)) else (if b then (true, .R, some 1) else (true, .L, some 0))
noncomputable def c30t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[3,3,0],[3,3,0],3⟩ (.node ⟨1,0,[0,0,0],[0,0,0],0⟩ (.node ⟨0,3,[0,0,0],[3,0,0],3⟩ (.node ⟨0,0,[0,0,0],[3,0,0],0⟩ (.node ⟨0,0,[0,0,0],[0,0,0],0⟩ .empty .empty) (.node ⟨0,0,[0,0,0],[3,3,3],0⟩ .empty .empty)) (.node ⟨0,3,[3,3,3],[3,0,0],3⟩ (.node ⟨0,3,[3,3,0],[3,0,0],3⟩ .empty .empty) .empty)) (.node ⟨1,3,[0,0,0],[3,3,0],3⟩ (.node ⟨1,3,[0,0,0],[0,0,0],3⟩ (.node ⟨1,0,[0,0,0],[3,3,0],0⟩ .empty .empty) .empty) (.node ⟨1,3,[3,3,0],[0,0,0],3⟩ (.node ⟨1,3,[3,0,0],[3,3,0],3⟩ .empty .empty) .empty))) (.node ⟨3,0,[0,0,0],[3,3,0],3⟩ (.node ⟨2,0,[0,0,0],[0,0,0],0⟩ (.node ⟨1,3,[3,3,3],[3,3,0],3⟩ (.node ⟨1,3,[3,3,3],[0,0,0],3⟩ .empty .empty) .empty) (.node ⟨3,0,[0,0,0],[0,0,0],3⟩ (.node ⟨2,0,[0,0,0],[0,3,3],0⟩ .empty .empty) .empty)) (.node ⟨3,3,[3,0,0],[3,0,0],3⟩ (.node ⟨3,0,[3,3,3],[0,0,0],3⟩ (.node ⟨3,0,[3,0,0],[0,0,0],3⟩ .empty .empty) .empty) (.node ⟨3,3,[3,3,3],[3,0,0],3⟩ (.node ⟨3,3,[3,3,0],[3,0,0],3⟩ .empty .empty) .empty))))
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨[[0,0,0],[3,0,0],[3,3,0],[3,3,3]],[[0,0,0],[3,0,0],[3,3,0]],c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 2) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := fun q b => if q.val = 0 then (if b then (true, .L, some 1) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (false, .L, none) else (false, .R, some 3)) else (if b then (true, .R, some 3) else (true, .L, some 0))
noncomputable def c31t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,3,[0,0],[3,0],3⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,0,[0,0],[3,3],0⟩ .empty .empty)) (.node ⟨0,3,[3,3],[3,0],3⟩ (.node ⟨0,3,[3,0],[3,0],3⟩ .empty .empty) .empty)) (.node ⟨1,3,[0,0],[3,3],3⟩ (.node ⟨1,3,[0,0],[0,0],3⟩ (.node ⟨1,0,[0,0],[3,3],0⟩ .empty .empty) (.node ⟨1,3,[0,0],[3,0],3⟩ .empty .empty)) (.node ⟨1,3,[3,3],[3,3],3⟩ (.node ⟨1,3,[3,0],[3,3],3⟩ .empty .empty) .empty))) (.node ⟨3,3,[3,0],[0,0],3⟩ (.node ⟨3,0,[0,0],[3,3],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[0,3],0⟩ .empty .empty) (.node ⟨3,0,[0,0],[3,0],3⟩ .empty .empty)) (.node ⟨3,0,[3,3],[0,0],3⟩ (.node ⟨3,0,[3,0],[0,0],3⟩ .empty .empty) .empty)) (.node ⟨3,3,[3,3],[0,0],3⟩ (.node ⟨3,3,[3,0],[3,3],3⟩ (.node ⟨3,3,[3,0],[3,0],3⟩ .empty .empty) .empty) (.node ⟨3,3,[3,3],[3,3],3⟩ (.node ⟨3,3,[3,3],[3,0],3⟩ .empty .empty) .empty))))
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨[[0,0],[3,0],[3,3]],[[0,0],[3,0],[3,3]],c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := fun q b => if q.val = 0 then (if b then (true, .L, some 2) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (false, .L, none) else (false, .R, some 3)) else (if b then (false, .R, some 0) else (true, .L, some 0))
noncomputable def c32t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨0,3,[0,0],[3,0],3⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,3,[0,0],[0,0],3⟩ .empty .empty)) (.node ⟨1,3,[0,0],[0,0],3⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty) .empty)) (.node ⟨3,0,[3,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[3,3],0⟩ (.node ⟨2,0,[0,0],[3,0],0⟩ .empty .empty) (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty)) (.node ⟨3,3,[0,0],[3,0],0⟩ (.node ⟨3,3,[0,0],[0,0],0⟩ .empty .empty) .empty)))
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨[[0,0]],[[0,0],[3,0]],c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := fun q b => if q.val = 0 then (if b then (true, .L, some 2) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (false, .L, none) else (false, .R, some 3)) else (if b then (false, .R, some 1) else (true, .L, some 0))
noncomputable def c33t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨0,3,[0,0],[3,0],3⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,3,[0,0],[0,0],3⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty) .empty)) (.node ⟨3,0,[3,0],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[3,3],0⟩ .empty .empty) .empty) (.node ⟨3,3,[0,0],[3,0],0⟩ .empty .empty)))
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨[[0,0]],[[0,0],[3,0]],c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := fun q b => if q.val = 0 then (if b then (true, .L, some 2) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (false, .L, none) else (false, .R, some 3)) else (if b then (false, .R, some 3) else (true, .L, some 0))
noncomputable def c34t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨0,3,[0,0],[3,0],3⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,3,[0,0],[0,0],3⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty) .empty)) (.node ⟨3,0,[3,0],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[3,3],0⟩ .empty .empty) .empty) (.node ⟨3,3,[0,0],[3,0],0⟩ (.node ⟨3,3,[0,0],[0,0],0⟩ .empty .empty) .empty)))
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨[[0,0]],[[0,0],[3,0]],c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 1) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (true, .L, some 0) else (true, .L, some 2))
noncomputable def c35t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[3,3],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty)) (.node ⟨1,3,[0,0],[3,0],3⟩ (.node ⟨1,3,[0,0],[0,0],3⟩ (.node ⟨1,0,[3,3],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,3,[3,0],[0,0],3⟩ .empty .empty))) (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[3,3],0⟩ (.node ⟨2,0,[0,0],[3,0],0⟩ .empty .empty) .empty) (.node ⟨2,3,[3,0],[0,0],3⟩ .empty .empty)) (.node ⟨3,3,[0,0],[0,0],3⟩ (.node ⟨3,0,[0,0],[3,0],3⟩ .empty .empty) (.node ⟨3,3,[0,0],[3,0],3⟩ .empty .empty))))
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨[[0,0],[3,0]],[[0,0],[3,0]],c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (false, .L, some 1) else (false, .R, some 3)) else (if b then (true, .L, some 0) else (true, .L, some 2))
noncomputable def c36t : GhostNGram.LocalTree 4 := (.node ⟨2,3,[0,0],[3,3],0⟩ (.node ⟨1,3,[0,0],[0,0],3⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[0,0],[0,3],0⟩ .empty .empty)) (.node ⟨2,0,[0,0],[3,0],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[0,0],[0,3],3⟩ .empty .empty) .empty) (.node ⟨2,3,[0,0],[3,0],0⟩ .empty .empty))) (.node ⟨3,0,[3,0],[3,0],3⟩ (.node ⟨3,0,[3,0],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,3],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨3,0,[3,0],[0,3],3⟩ .empty .empty)) (.node ⟨3,3,[0,0],[0,0],3⟩ (.node ⟨3,0,[3,0],[3,3],3⟩ .empty .empty) (.node ⟨3,3,[0,0],[0,3],3⟩ .empty .empty))))
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨[[0,0]],[[0,0],[0,3],[3,0],[3,3]],c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (false, .L, some 3) else (false, .R, some 3)) else (if b then (true, .L, some 0) else (true, .L, some 2))
noncomputable def c37t : GhostNGram.LocalTree 4 := (.node ⟨2,3,[0,0],[3,3],0⟩ (.node ⟨1,3,[0,0],[0,0],3⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[0,0],[0,3],0⟩ .empty .empty)) (.node ⟨2,0,[0,0],[3,0],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[0,0],[0,3],3⟩ .empty .empty) .empty) (.node ⟨2,3,[0,0],[3,0],0⟩ .empty .empty))) (.node ⟨3,0,[3,0],[3,0],3⟩ (.node ⟨3,0,[3,0],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,3],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨3,0,[3,0],[0,3],3⟩ .empty .empty)) (.node ⟨3,3,[0,0],[0,0],3⟩ (.node ⟨3,0,[3,0],[3,3],3⟩ .empty .empty) (.node ⟨3,3,[0,0],[0,3],3⟩ .empty .empty))))
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨[[0,0]],[[0,0],[0,3],[3,0],[3,3]],c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 0) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 0) else (false, .R, some 3)) else (if b then (true, .R, some 1) else (true, .L, some 2))
noncomputable def c38t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,0],[3,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,3],[3,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨0,0,[3,0],[3,0],0⟩ (.node ⟨0,0,[3,0],[0,0],0⟩ .empty .empty) .empty)) (.node ⟨1,3,[0,0],[0,0],3⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,3],[0,0],0⟩ .empty .empty) .empty) (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[0,3],[0,0],3⟩ .empty .empty) .empty))) (.node ⟨2,3,[0,3],[0,0],3⟩ (.node ⟨2,0,[3,0],[0,0],0⟩ (.node ⟨2,0,[0,3],[3,0],0⟩ (.node ⟨2,0,[0,3],[0,0],0⟩ .empty .empty) .empty) (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[3,0],[3,0],0⟩ .empty .empty) .empty)) (.node ⟨3,3,[0,0],[0,0],3⟩ (.node ⟨3,0,[0,3],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨3,3,[0,3],[0,0],3⟩ .empty .empty))))
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0]],[[0,0]],c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 2) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 0) else (false, .R, some 3)) else (if b then (true, .R, some 1) else (true, .L, some 2))
noncomputable def c39t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨0,0,[0,3],[3,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[3,0],[3,0],0⟩ .empty .empty) .empty)) (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[0,3],[0,0],3⟩ (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨2,0,[0,0],[3,0],0⟩ .empty .empty))) (.node ⟨2,3,[0,3],[0,0],3⟩ (.node ⟨2,0,[3,0],[3,0],0⟩ (.node ⟨2,0,[3,0],[0,0],0⟩ (.node ⟨2,0,[0,3],[3,0],0⟩ .empty .empty) .empty) (.node ⟨2,3,[0,0],[0,0],3⟩ .empty .empty)) (.node ⟨3,3,[0,0],[0,0],3⟩ (.node ⟨3,0,[0,3],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨3,3,[0,3],[0,0],3⟩ .empty .empty))))
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0]],[[0,0]],c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .R, some 0) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 1) else (false, .R, some 3)) else (if b then (true, .R, some 1) else (true, .L, some 2))
noncomputable def c40t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,0],[3,0],0⟩ (.node ⟨1,0,[0,3],[3,0],0⟩ (.node ⟨0,0,[0,3],[0,3],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,3],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨0,0,[0,3],[0,0],0⟩ .empty .empty)) (.node ⟨1,0,[0,0],[0,3],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,3],[3,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[0,0],[3,0],0⟩ .empty .empty))) (.node ⟨1,3,[0,0],[0,3],0⟩ (.node ⟨1,0,[3,0],[3,0],0⟩ (.node ⟨1,0,[3,0],[0,3],0⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,3,[0,0],[0,0],0⟩ .empty .empty)) (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[3,0],[0,3],0⟩ (.node ⟨1,3,[3,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨2,0,[0,0],[0,3],0⟩ .empty .empty)))) (.node ⟨2,3,[0,3],[0,0],3⟩ (.node ⟨2,0,[0,3],[3,3],0⟩ (.node ⟨2,0,[0,3],[0,3],0⟩ (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨2,0,[0,0],[3,3],0⟩ .empty .empty) .empty) (.node ⟨2,0,[0,3],[3,0],0⟩ .empty .empty)) (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[3,0],[3,3],0⟩ (.node ⟨2,0,[3,0],[0,3],0⟩ .empty .empty) .empty) (.node ⟨2,3,[0,0],[0,3],3⟩ .empty .empty))) (.node ⟨3,0,[0,3],[3,0],3⟩ (.node ⟨3,0,[0,0],[0,3],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[0,3],[0,3],3⟩ .empty .empty) .empty) (.node ⟨3,0,[0,0],[3,0],3⟩ .empty .empty)) (.node ⟨3,3,[0,0],[3,0],3⟩ (.node ⟨3,3,[0,0],[0,3],3⟩ (.node ⟨3,3,[0,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨3,3,[0,3],[3,0],3⟩ .empty .empty)))))
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0]],[[0,0],[0,3],[3,0]],c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .R, some 0) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (true, .R, some 1) else (true, .L, some 2))
noncomputable def c41t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,3,0],[3,3,0],0⟩ (.node ⟨2,0,[0,0,0],[0,0,0],0⟩ (.node ⟨1,0,[0,0,3],[0,0,0],0⟩ (.node ⟨0,0,[0,3,0],[0,0,0],0⟩ (.node ⟨0,0,[0,0,0],[0,0,0],0⟩ .empty .empty) (.node ⟨1,0,[0,0,0],[0,0,0],0⟩ .empty .empty)) (.node ⟨1,3,[3,0,0],[0,0,0],0⟩ (.node ⟨1,0,[3,0,0],[0,0,0],0⟩ .empty .empty) (.node ⟨1,3,[3,0,3],[0,0,0],0⟩ .empty .empty))) (.node ⟨2,0,[0,0,3],[3,0,0],0⟩ (.node ⟨2,0,[0,0,0],[3,3,0],0⟩ (.node ⟨2,0,[0,0,0],[3,0,0],0⟩ .empty .empty) (.node ⟨2,0,[0,0,3],[0,0,0],0⟩ .empty .empty)) (.node ⟨2,0,[0,3,0],[0,0,0],0⟩ (.node ⟨2,0,[0,0,3],[3,3,0],0⟩ .empty .empty) (.node ⟨2,0,[0,3,0],[3,0,0],0⟩ .empty .empty)))) (.node ⟨3,0,[0,0,3],[3,0,0],3⟩ (.node ⟨2,3,[0,0,3],[0,0,0],3⟩ (.node ⟨2,0,[3,0,3],[3,3,0],0⟩ (.node ⟨2,0,[3,0,0],[3,3,0],0⟩ .empty .empty) (.node ⟨2,3,[0,0,0],[0,0,0],3⟩ .empty .empty)) (.node ⟨3,0,[0,0,0],[3,0,0],3⟩ (.node ⟨3,0,[0,0,0],[0,0,0],3⟩ .empty .empty) (.node ⟨3,0,[0,0,3],[0,0,0],3⟩ .empty .empty))) (.node ⟨3,3,[0,0,3],[0,0,0],3⟩ (.node ⟨3,3,[0,0,0],[0,0,0],3⟩ (.node ⟨3,0,[0,3,0],[3,0,0],3⟩ .empty .empty) (.node ⟨3,3,[0,0,0],[3,0,0],3⟩ .empty .empty)) (.node ⟨3,3,[0,3,0],[3,0,0],3⟩ (.node ⟨3,3,[0,0,3],[3,0,0],3⟩ .empty .empty) .empty))))
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨[[0,0,0],[0,0,3],[0,3,0],[3,0,0],[3,0,3]],[[0,0,0],[3,0,0]],c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 2) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, some 1) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .L, none) else (false, .L, some 2)) else if q.val = 2 then (if b then (false, .L, some 0) else (false, .R, some 3)) else (if b then (true, .R, some 3) else (true, .L, some 2))
noncomputable def c42t : GhostNGram.LocalTree 4 := (.node ⟨3,0,[0,0,0],[3,0,3],3⟩ (.node ⟨2,0,[0,0,0],[3,0,0],0⟩ (.node ⟨1,0,[0,0,0],[0,0,3],0⟩ (.node ⟨0,3,[0,0,0],[0,3,0],0⟩ (.node ⟨0,0,[0,0,0],[0,3,0],0⟩ (.node ⟨0,0,[0,0,0],[0,0,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[0,0,0],[0,0,0],0⟩ (.node ⟨0,3,[0,0,0],[0,3,3],0⟩ .empty .empty) .empty)) (.node ⟨2,0,[0,0,0],[0,0,0],0⟩ (.node ⟨1,0,[0,0,0],[3,0,3],0⟩ (.node ⟨1,0,[0,0,0],[3,0,0],0⟩ .empty .empty) .empty) (.node ⟨2,0,[0,0,0],[0,3,0],0⟩ .empty .empty))) (.node ⟨2,3,[3,0,0],[3,3,0],0⟩ (.node ⟨2,3,[0,0,0],[3,0,3],0⟩ (.node ⟨2,3,[0,0,0],[3,0,0],0⟩ (.node ⟨2,0,[0,0,0],[3,3,0],0⟩ .empty .empty) .empty) (.node ⟨2,3,[3,0,0],[3,0,3],0⟩ (.node ⟨2,3,[3,0,0],[3,0,0],0⟩ .empty .empty) .empty)) (.node ⟨3,0,[0,0,0],[0,0,3],3⟩ (.node ⟨3,0,[0,0,0],[0,0,0],3⟩ (.node ⟨2,3,[3,0,0],[3,3,3],0⟩ .empty .empty) .empty) (.node ⟨3,0,[0,0,0],[3,0,0],3⟩ .empty .empty)))) (.node ⟨3,0,[3,3,0],[3,3,0],3⟩ (.node ⟨3,0,[3,3,0],[0,0,3],3⟩ (.node ⟨3,0,[3,0,0],[0,3,0],3⟩ (.node ⟨3,0,[3,0,0],[0,0,3],3⟩ (.node ⟨3,0,[3,0,0],[0,0,0],3⟩ .empty .empty) .empty) (.node ⟨3,0,[3,3,0],[0,0,0],3⟩ (.node ⟨3,0,[3,0,0],[0,3,3],3⟩ .empty .empty) .empty)) (.node ⟨3,0,[3,3,0],[3,0,0],3⟩ (.node ⟨3,0,[3,3,0],[0,3,3],3⟩ (.node ⟨3,0,[3,3,0],[0,3,0],3⟩ .empty .empty) .empty) (.node ⟨3,0,[3,3,0],[3,0,3],3⟩ .empty .empty))) (.node ⟨3,3,[0,0,0],[3,0,3],3⟩ (.node ⟨3,3,[0,0,0],[0,0,3],3⟩ (.node ⟨3,3,[0,0,0],[0,0,0],3⟩ (.node ⟨3,0,[3,3,0],[3,3,3],3⟩ .empty .empty) .empty) (.node ⟨3,3,[0,0,0],[3,0,0],3⟩ .empty .empty)) (.node ⟨3,3,[3,0,0],[0,3,0],3⟩ (.node ⟨3,3,[3,0,0],[0,0,3],3⟩ (.node ⟨3,3,[3,0,0],[0,0,0],3⟩ .empty .empty) .empty) (.node ⟨3,3,[3,0,0],[0,3,3],3⟩ .empty .empty)))))
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨[[0,0,0],[3,0,0]],[[0,0,0],[0,0,3],[0,3,0],[0,3,3],[3,0,0],[3,0,3],[3,3,0],[3,3,3]],c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 2) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := fun q b => if q.val = 0 then (if b then (true, .L, some 1) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .L, none) else (false, .L, some 2)) else if q.val = 2 then (if b then (false, .L, some 0) else (false, .R, some 3)) else (if b then (true, .R, some 3) else (true, .L, some 2))
noncomputable def c43t : GhostNGram.LocalTree 4 := (.node ⟨3,0,[0,0,0],[0,0,0],3⟩ (.node ⟨2,0,[0,0,0],[0,0,0],0⟩ (.node ⟨0,3,[0,0,0],[0,3,3],3⟩ (.node ⟨0,0,[0,0,0],[0,3,0],0⟩ (.node ⟨0,0,[0,0,0],[0,0,0],0⟩ .empty .empty) (.node ⟨0,3,[0,0,0],[0,3,0],3⟩ .empty .empty)) (.node ⟨1,0,[0,0,0],[3,0,0],0⟩ (.node ⟨1,0,[0,0,0],[0,0,0],0⟩ .empty .empty) (.node ⟨1,0,[0,0,0],[3,0,3],0⟩ .empty .empty))) (.node ⟨2,3,[0,0,0],[3,0,0],0⟩ (.node ⟨2,0,[0,0,0],[3,0,0],0⟩ (.node ⟨2,0,[0,0,0],[0,3,0],0⟩ .empty .empty) (.node ⟨2,0,[0,0,0],[3,3,0],0⟩ .empty .empty)) (.node ⟨2,3,[3,0,0],[3,3,0],0⟩ (.node ⟨2,3,[3,0,0],[3,0,0],0⟩ .empty .empty) (.node ⟨2,3,[3,0,0],[3,3,3],0⟩ .empty .empty)))) (.node ⟨3,0,[3,3,0],[3,3,3],3⟩ (.node ⟨3,0,[3,3,0],[0,0,0],3⟩ (.node ⟨3,0,[0,0,0],[3,0,3],3⟩ (.node ⟨3,0,[0,0,0],[3,0,0],3⟩ .empty .empty) (.node ⟨3,0,[3,0,0],[0,0,0],3⟩ .empty .empty)) (.node ⟨3,0,[3,3,0],[3,0,3],3⟩ (.node ⟨3,0,[3,3,0],[3,0,0],3⟩ .empty .empty) (.node ⟨3,0,[3,3,0],[3,3,0],3⟩ .empty .empty))) (.node ⟨3,3,[3,0,0],[0,0,0],3⟩ (.node ⟨3,3,[0,0,0],[3,0,0],3⟩ (.node ⟨3,3,[0,0,0],[0,0,0],3⟩ .empty .empty) (.node ⟨3,3,[0,0,0],[3,0,3],3⟩ .empty .empty)) (.node ⟨3,3,[3,0,0],[0,3,3],3⟩ (.node ⟨3,3,[3,0,0],[0,3,0],3⟩ .empty .empty) .empty))))
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨[[0,0,0],[3,0,0]],[[0,0,0],[0,3,0],[0,3,3],[3,0,0],[3,0,3],[3,3,0],[3,3,3]],c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 2) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .L, none) else (false, .L, some 2)) else if q.val = 2 then (if b then (false, .L, some 1) else (false, .R, some 3)) else (if b then (true, .R, some 3) else (true, .L, some 2))
noncomputable def c44t : GhostNGram.LocalTree 4 := (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨1,0,[0,0],[0,3],0⟩ .empty .empty)) (.node ⟨2,3,[0,0],[3,0],0⟩ (.node ⟨2,0,[0,0],[3,0],0⟩ .empty .empty) (.node ⟨2,3,[0,0],[3,3],0⟩ .empty .empty))) (.node ⟨3,0,[3,0],[3,0],3⟩ (.node ⟨3,0,[3,0],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,3],3⟩ .empty .empty) (.node ⟨3,0,[3,0],[0,3],3⟩ .empty .empty)) (.node ⟨3,3,[0,0],[0,0],3⟩ (.node ⟨3,0,[3,0],[3,3],3⟩ .empty .empty) (.node ⟨3,3,[0,0],[0,3],3⟩ .empty .empty))))
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨[[0,0]],[[0,0],[0,3],[3,0],[3,3]],c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .L, some 1) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 0) else (false, .R, some 3)) else (if b then (true, .R, some 3) else (true, .L, some 2))
noncomputable def c45t : GhostNGram.LocalTree 4 := (.node ⟨2,3,[0,0],[3,3],3⟩ (.node ⟨1,3,[0,0],[3,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[3,3],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[0,0],[0,3],0⟩ .empty .empty)) (.node ⟨2,0,[0,0],[3,0],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[0,0],[3,3],0⟩ .empty .empty) .empty) (.node ⟨2,3,[0,0],[3,0],3⟩ .empty .empty))) (.node ⟨3,0,[3,0],[3,0],3⟩ (.node ⟨3,0,[3,0],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,3],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨3,0,[3,0],[0,3],3⟩ .empty .empty)) (.node ⟨3,3,[0,0],[0,0],3⟩ (.node ⟨3,0,[3,0],[3,3],3⟩ .empty .empty) (.node ⟨3,3,[0,0],[0,3],3⟩ .empty .empty))))
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨[[0,0]],[[0,0],[0,3],[3,0],[3,3]],c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .L, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 0) else (false, .R, some 3)) else (if b then (true, .R, some 3) else (true, .L, some 2))
noncomputable def c46t : GhostNGram.LocalTree 4 := (.node ⟨2,3,[0,0],[3,3],3⟩ (.node ⟨1,3,[0,0],[3,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[3,3],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[0,0],[0,3],0⟩ .empty .empty)) (.node ⟨2,0,[0,0],[3,0],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[0,0],[3,3],0⟩ .empty .empty) .empty) (.node ⟨2,3,[0,0],[3,0],3⟩ .empty .empty))) (.node ⟨3,0,[3,0],[3,0],3⟩ (.node ⟨3,0,[3,0],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,3],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨3,0,[3,0],[0,3],3⟩ .empty .empty)) (.node ⟨3,3,[0,0],[0,0],3⟩ (.node ⟨3,0,[3,0],[3,3],3⟩ .empty .empty) (.node ⟨3,3,[0,0],[0,3],3⟩ .empty .empty))))
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨[[0,0]],[[0,0],[0,3],[3,0],[3,3]],c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .R, some 1) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 0) else (false, .R, some 3)) else (if b then (true, .R, some 3) else (true, .L, some 2))
noncomputable def c47t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[3,3],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,3,[0,0],[3,0],0⟩ (.node ⟨1,3,[0,0],[0,0],0⟩ .empty .empty) .empty)) (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[0,0],[3,0],3⟩ (.node ⟨2,0,[0,0],[3,0],0⟩ .empty .empty) .empty) (.node ⟨3,3,[0,0],[0,0],3⟩ (.node ⟨3,0,[3,0],[0,0],3⟩ .empty .empty) .empty)))
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨[[0,0]],[[0,0],[3,0]],c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .R, some 2) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 0) else (false, .R, some 3)) else (if b then (true, .R, some 3) else (true, .L, some 2))
noncomputable def c48t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,0,[0,0],[3,3],0⟩ .empty .empty)) (.node ⟨1,3,[0,0],[3,0],0⟩ (.node ⟨1,3,[0,0],[0,0],0⟩ .empty .empty) .empty)) (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[3,0],0⟩ .empty .empty) (.node ⟨2,3,[0,0],[3,0],3⟩ .empty .empty)) (.node ⟨3,3,[0,0],[0,0],3⟩ (.node ⟨3,0,[3,0],[0,0],3⟩ .empty .empty) .empty)))
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨[[0,0]],[[0,0],[3,0]],c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 0) else (false, .R, some 3)) else (if b then (true, .R, some 3) else (true, .L, some 2))
noncomputable def c49t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,0],[3,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[3,3],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[0,0],[3,0],0⟩ .empty .empty) .empty)) (.node ⟨3,0,[3,0],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[0,0],[3,0],3⟩ .empty .empty) .empty) (.node ⟨3,3,[0,0],[0,0],3⟩ .empty .empty)))
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨[[0,0]],[[0,0],[3,0]],c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .L, some 2) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 0) else (false, .R, some 3)) else (if b then (true, .R, some 0) else (true, .R, some 1))
noncomputable def c50t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,0],[3,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,3],[3,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨0,0,[3,0],[3,0],0⟩ (.node ⟨0,0,[3,0],[0,0],0⟩ .empty .empty) .empty)) (.node ⟨1,3,[0,0],[0,0],3⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,3],[0,0],0⟩ .empty .empty) .empty) (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[0,3],[0,0],3⟩ .empty .empty) .empty))) (.node ⟨2,3,[0,3],[0,0],3⟩ (.node ⟨2,0,[3,0],[0,0],0⟩ (.node ⟨2,0,[0,3],[3,0],0⟩ (.node ⟨2,0,[0,3],[0,0],0⟩ .empty .empty) .empty) (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[3,0],[3,0],0⟩ .empty .empty) .empty)) (.node ⟨3,3,[0,0],[0,0],3⟩ (.node ⟨3,0,[0,3],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨3,3,[0,3],[0,0],3⟩ .empty .empty))))
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0]],[[0,0]],c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .L, some 2) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 0) else (false, .R, some 3)) else (if b then (true, .R, some 2) else (true, .R, some 1))
noncomputable def c51t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨0,0,[0,3],[3,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[3,0],[3,0],0⟩ .empty .empty) .empty)) (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[0,3],[0,0],3⟩ (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨2,0,[0,0],[3,0],0⟩ .empty .empty))) (.node ⟨2,3,[0,3],[0,0],3⟩ (.node ⟨2,0,[3,0],[3,0],0⟩ (.node ⟨2,0,[3,0],[0,0],0⟩ (.node ⟨2,0,[0,3],[3,0],0⟩ .empty .empty) .empty) (.node ⟨2,3,[0,0],[0,0],3⟩ .empty .empty)) (.node ⟨3,3,[0,0],[0,0],3⟩ (.node ⟨3,0,[0,3],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨3,3,[0,3],[0,0],3⟩ .empty .empty))))
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0]],[[0,0]],c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 0) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 0) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .R, some 1))
noncomputable def c52t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[0,0],[0,0],3⟩ (.node ⟨0,0,[3,0],[3,0],0⟩ (.node ⟨0,0,[0,3],[3,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨0,0,[3,0],[0,0],0⟩ .empty .empty)) (.node ⟨1,0,[0,3],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty))) (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[0,3],[0,0],3⟩ .empty .empty) .empty) (.node ⟨2,0,[3,0],[0,0],0⟩ .empty .empty)) (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[0,3],[0,0],3⟩ .empty .empty) (.node ⟨3,0,[0,3],[0,0],3⟩ .empty .empty))))
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0]],[[0,0]],c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 2) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 0) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .R, some 1))
noncomputable def c53t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[0,3],[0,0],3⟩ (.node ⟨0,0,[3,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,0,[0,3],[3,0],0⟩ .empty .empty)) (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty))) (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨2,0,[3,0],[0,0],0⟩ .empty .empty)) (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[0,3],[0,0],3⟩ .empty .empty) (.node ⟨3,0,[0,3],[0,0],3⟩ .empty .empty))))
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0]],[[0,0]],c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, some 0) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 0) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .R, some 1))
noncomputable def c54t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[0,0],[0,3],3⟩ (.node ⟨0,3,[3,3],[3,0],0⟩ (.node ⟨0,3,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,3],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨0,3,[0,0],[0,3],0⟩ (.node ⟨0,3,[0,0],[0,0],0⟩ .empty .empty) .empty)) (.node ⟨0,3,[3,0],[3,0],0⟩ (.node ⟨0,3,[3,0],[0,3],0⟩ (.node ⟨0,3,[3,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨0,3,[3,3],[0,3],0⟩ (.node ⟨0,3,[3,3],[0,0],0⟩ .empty .empty) .empty))) (.node ⟨1,0,[3,0],[3,0],0⟩ (.node ⟨1,0,[0,0],[3,0],0⟩ (.node ⟨1,0,[0,0],[0,3],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[3,0],[0,3],0⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty) .empty)) (.node ⟨1,0,[3,3],[3,0],0⟩ (.node ⟨1,0,[3,3],[0,3],0⟩ (.node ⟨1,0,[3,3],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty)))) (.node ⟨2,3,[3,3],[0,0],3⟩ (.node ⟨2,0,[0,0],[0,3],0⟩ (.node ⟨1,3,[3,3],[0,0],3⟩ (.node ⟨1,3,[3,0],[0,3],3⟩ (.node ⟨1,3,[3,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[3,3],[0,3],3⟩ .empty .empty) .empty)) (.node ⟨2,3,[3,0],[0,0],3⟩ (.node ⟨2,3,[0,0],[0,3],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨2,3,[3,0],[0,3],3⟩ .empty .empty))) (.node ⟨3,0,[3,0],[0,3],3⟩ (.node ⟨3,0,[0,0],[0,3],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[3,3],[0,3],3⟩ .empty .empty) .empty) (.node ⟨3,0,[3,0],[0,0],3⟩ (.node ⟨3,0,[0,0],[3,0],3⟩ .empty .empty) .empty)) (.node ⟨3,0,[3,3],[0,3],3⟩ (.node ⟨3,0,[3,3],[0,0],3⟩ (.node ⟨3,0,[3,0],[3,0],3⟩ .empty .empty) .empty) (.node ⟨3,0,[3,3],[3,0],3⟩ .empty .empty)))))
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨[[0,0],[3,0],[3,3]],[[0,0],[0,3],[3,0]],c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, some 1) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 0) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .R, some 1))
noncomputable def c55t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[3,3],[0,0],3⟩ (.node ⟨1,0,[3,0],[0,3],0⟩ (.node ⟨0,3,[3,3],[3,0],0⟩ (.node ⟨0,3,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨0,3,[3,0],[3,0],0⟩ .empty .empty)) (.node ⟨1,0,[0,0],[0,3],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty))) (.node ⟨1,0,[3,3],[3,0],0⟩ (.node ⟨1,0,[3,3],[0,0],0⟩ (.node ⟨1,0,[3,0],[3,0],0⟩ .empty .empty) (.node ⟨1,0,[3,3],[0,3],0⟩ .empty .empty)) (.node ⟨1,3,[0,0],[0,3],3⟩ (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty) (.node ⟨1,3,[3,0],[0,3],3⟩ .empty .empty)))) (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[3,0],[0,0],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[3,3],[0,3],3⟩ .empty .empty) .empty) (.node ⟨2,3,[0,0],[0,3],3⟩ .empty .empty)) (.node ⟨2,3,[3,3],[0,0],3⟩ (.node ⟨2,3,[3,0],[0,3],3⟩ .empty .empty) (.node ⟨2,3,[3,3],[0,3],3⟩ .empty .empty))) (.node ⟨3,0,[3,0],[3,0],3⟩ (.node ⟨3,0,[3,0],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,3],3⟩ .empty .empty) (.node ⟨3,0,[3,0],[0,3],3⟩ .empty .empty)) (.node ⟨3,0,[3,3],[0,3],3⟩ (.node ⟨3,0,[3,3],[0,0],3⟩ .empty .empty) (.node ⟨3,0,[3,3],[3,0],3⟩ .empty .empty)))))
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨[[0,0],[3,0],[3,3]],[[0,0],[0,3],[3,0]],c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, some 2) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 0) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .R, some 1))
noncomputable def c56t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[3,3],[0,3],3⟩ (.node ⟨1,0,[3,0],[3,0],0⟩ (.node ⟨0,3,[3,3],[3,0],0⟩ (.node ⟨0,3,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨0,3,[3,0],[3,0],0⟩ .empty .empty)) (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,3],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[3,0],[0,3],0⟩ .empty .empty))) (.node ⟨1,3,[0,0],[0,3],3⟩ (.node ⟨1,0,[3,3],[3,0],0⟩ (.node ⟨1,0,[3,3],[0,3],0⟩ (.node ⟨1,0,[3,3],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty)) (.node ⟨1,3,[3,0],[0,3],3⟩ (.node ⟨1,3,[3,0],[0,0],3⟩ .empty .empty) (.node ⟨1,3,[3,3],[0,0],3⟩ .empty .empty)))) (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[3,0],[0,0],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[0,3],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨2,3,[0,0],[0,3],3⟩ .empty .empty)) (.node ⟨2,3,[3,3],[0,0],3⟩ (.node ⟨2,3,[3,0],[0,3],3⟩ .empty .empty) (.node ⟨2,3,[3,3],[0,3],3⟩ .empty .empty))) (.node ⟨3,0,[3,0],[3,0],3⟩ (.node ⟨3,0,[3,0],[0,0],3⟩ (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨3,0,[0,0],[0,3],3⟩ .empty .empty) .empty) (.node ⟨3,0,[3,0],[0,3],3⟩ .empty .empty)) (.node ⟨3,0,[3,3],[0,3],3⟩ (.node ⟨3,0,[3,3],[0,0],3⟩ .empty .empty) (.node ⟨3,0,[3,3],[3,0],3⟩ .empty .empty)))))
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨[[0,0],[3,0],[3,3]],[[0,0],[0,3],[3,0]],c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .R, some 2) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .L, some 0) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 1) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .R, some 1))
noncomputable def c57t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,3,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,0],[3,0],0⟩ .empty .empty) .empty)) (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[0,3],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) .empty)))
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨[[0,0]],[[0,0],[3,0]],c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := fun q b => if q.val = 0 then (if b then (true, .R, some 2) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .L, some 0) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 1) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .R, some 1))
noncomputable def c58t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,3,[0,0],[0,0],3⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,3,[0,3],[0,0],3⟩ .empty .empty)) (.node ⟨1,0,[0,0],[3,0],0⟩ (.node ⟨1,0,[0,0],[0,3],0⟩ .empty .empty) (.node ⟨1,0,[0,3],[3,0],0⟩ .empty .empty))) (.node ⟨1,3,[3,0],[0,3],0⟩ (.node ⟨1,0,[3,0],[3,0],0⟩ (.node ⟨1,0,[3,0],[0,3],0⟩ .empty .empty) (.node ⟨1,3,[3,0],[0,0],0⟩ .empty .empty)) (.node ⟨2,0,[0,0],[0,3],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty) .empty))) (.node ⟨2,3,[0,3],[0,3],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[3,0],[0,0],0⟩ (.node ⟨2,0,[0,3],[0,3],0⟩ .empty .empty) (.node ⟨2,0,[3,0],[0,3],0⟩ .empty .empty)) (.node ⟨2,3,[0,3],[0,0],3⟩ (.node ⟨2,3,[0,0],[0,3],3⟩ .empty .empty) .empty)) (.node ⟨3,0,[0,3],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,3],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) (.node ⟨3,0,[0,0],[3,0],3⟩ .empty .empty)) (.node ⟨3,0,[0,3],[3,0],3⟩ (.node ⟨3,0,[0,3],[0,3],3⟩ .empty .empty) .empty))))
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0]],[[0,0],[0,3],[3,0]],c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .R, some 0) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 1) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .R, some 1))
noncomputable def c59t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,3],0⟩ (.node ⟨0,0,[0,3],[0,0],0⟩ (.node ⟨0,0,[0,0],[0,3],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,0,[0,0],[3,0],0⟩ .empty .empty)) (.node ⟨0,0,[0,3],[3,0],0⟩ (.node ⟨0,0,[0,3],[0,3],0⟩ .empty .empty) (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty))) (.node ⟨1,0,[3,0],[0,3],0⟩ (.node ⟨1,0,[0,3],[3,0],0⟩ (.node ⟨1,0,[0,0],[3,0],0⟩ .empty .empty) (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty)) (.node ⟨1,3,[0,0],[0,0],0⟩ (.node ⟨1,0,[3,0],[3,0],0⟩ .empty .empty) (.node ⟨1,3,[0,0],[0,3],0⟩ .empty .empty)))) (.node ⟨2,3,[0,0],[0,3],3⟩ (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[3,0],[0,3],0⟩ .empty .empty) (.node ⟨2,0,[0,0],[0,3],0⟩ .empty .empty)) (.node ⟨2,0,[3,0],[0,3],0⟩ (.node ⟨2,0,[0,3],[0,3],0⟩ .empty .empty) (.node ⟨2,3,[0,0],[0,0],3⟩ .empty .empty))) (.node ⟨3,0,[0,0],[0,3],3⟩ (.node ⟨2,3,[0,3],[0,3],3⟩ (.node ⟨2,3,[0,3],[0,0],3⟩ .empty .empty) (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty)) (.node ⟨3,0,[0,3],[3,0],3⟩ (.node ⟨3,0,[0,0],[3,0],3⟩ .empty .empty) .empty))))
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0]],[[0,0],[0,3],[3,0]],c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .R, some 2) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 1) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .R, some 1))
noncomputable def c60t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,0,3],[0,3,0],0⟩ (.node ⟨1,0,[3,0,0],[0,0,0],0⟩ (.node ⟨1,0,[0,0,0],[3,0,0],0⟩ (.node ⟨1,0,[0,0,0],[0,0,0],0⟩ (.node ⟨0,0,[0,0,0],[0,0,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[0,3,0],[3,0,0],0⟩ (.node ⟨1,0,[0,0,3],[3,0,0],0⟩ .empty .empty) .empty)) (.node ⟨2,0,[0,0,0],[0,0,0],0⟩ (.node ⟨1,3,[3,0,3],[0,0,0],0⟩ (.node ⟨1,3,[3,0,0],[0,0,0],0⟩ .empty .empty) .empty) (.node ⟨2,0,[0,0,3],[0,0,0],0⟩ (.node ⟨2,0,[0,0,0],[0,3,0],0⟩ .empty .empty) .empty))) (.node ⟨2,3,[0,0,3],[0,0,0],3⟩ (.node ⟨2,0,[3,0,0],[0,3,0],0⟩ (.node ⟨2,0,[0,3,0],[0,3,0],0⟩ (.node ⟨2,0,[0,3,0],[0,0,0],0⟩ .empty .empty) .empty) (.node ⟨2,3,[0,0,0],[0,0,0],3⟩ (.node ⟨2,0,[3,0,3],[0,3,0],0⟩ .empty .empty) .empty)) (.node ⟨3,0,[0,0,3],[0,0,0],3⟩ (.node ⟨3,0,[0,0,0],[3,0,0],3⟩ (.node ⟨3,0,[0,0,0],[0,0,0],3⟩ .empty .empty) .empty) (.node ⟨3,0,[0,3,0],[3,0,0],3⟩ (.node ⟨3,0,[0,0,3],[3,0,0],3⟩ .empty .empty) .empty))))
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨[[0,0,0],[0,0,3],[0,3,0],[3,0,0],[3,0,3]],[[0,0,0],[3,0,0]],c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 2) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 1) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .R, some 1))
noncomputable def c61t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨1,0,[3,0],[0,3],0⟩ (.node ⟨1,0,[0,0],[3,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨1,0,[0,0],[0,3],0⟩ .empty .empty)) (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,3],[3,0],0⟩ .empty .empty) .empty)) (.node ⟨1,3,[3,0],[0,3],0⟩ (.node ⟨1,3,[3,0],[0,0],0⟩ (.node ⟨1,0,[3,0],[3,0],0⟩ .empty .empty) .empty) (.node ⟨2,0,[0,0],[0,3],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty) .empty))) (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[0,0],[0,3],3⟩ (.node ⟨2,0,[3,0],[0,3],0⟩ (.node ⟨2,0,[0,3],[0,3],0⟩ .empty .empty) (.node ⟨2,3,[0,0],[0,0],3⟩ .empty .empty)) (.node ⟨2,3,[0,3],[0,3],3⟩ (.node ⟨2,3,[0,3],[0,0],3⟩ .empty .empty) .empty)) (.node ⟨3,0,[0,3],[0,0],3⟩ (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨3,0,[0,0],[0,3],3⟩ .empty .empty) .empty) (.node ⟨3,0,[0,3],[3,0],3⟩ (.node ⟨3,0,[0,3],[0,3],3⟩ .empty .empty) .empty))))
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0]],[[0,0],[0,3],[3,0]],c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .R, some 3) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 0) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 1) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .R, some 1))
noncomputable def c62t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[0,3],[3,0],3⟩ (.node ⟨1,0,[0,0],[0,3],0⟩ (.node ⟨0,0,[3,3],[3,0],0⟩ (.node ⟨0,0,[3,0],[3,0],0⟩ (.node ⟨0,0,[3,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,0,[3,0],[0,3],0⟩ .empty .empty)) (.node ⟨0,0,[3,3],[0,3],0⟩ (.node ⟨0,0,[3,3],[0,0],0⟩ .empty .empty) .empty)) (.node ⟨0,3,[3,3],[0,0],0⟩ (.node ⟨0,3,[3,0],[0,3],0⟩ (.node ⟨0,3,[3,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,3,[3,3],[0,3],0⟩ .empty .empty) .empty))) (.node ⟨1,0,[3,0],[0,3],0⟩ (.node ⟨1,0,[0,3],[0,3],0⟩ (.node ⟨1,0,[0,3],[0,0],0⟩ (.node ⟨1,0,[0,0],[3,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,3],[3,0],0⟩ .empty .empty) .empty)) (.node ⟨1,3,[0,0],[3,0],3⟩ (.node ⟨1,0,[3,3],[3,0],0⟩ (.node ⟨1,0,[3,0],[3,0],0⟩ .empty .empty) .empty) (.node ⟨1,3,[0,3],[0,3],3⟩ (.node ⟨1,3,[0,3],[0,0],3⟩ .empty .empty) .empty)))) (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨1,3,[3,3],[3,0],3⟩ (.node ⟨1,3,[3,0],[0,3],3⟩ (.node ⟨1,3,[3,0],[0,0],3⟩ .empty .empty) (.node ⟨1,3,[3,0],[3,0],3⟩ .empty .empty)) (.node ⟨2,0,[0,0],[0,3],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty) .empty)) (.node ⟨2,0,[3,0],[0,3],0⟩ (.node ⟨2,0,[3,0],[0,0],0⟩ (.node ⟨2,0,[0,3],[0,3],0⟩ .empty .empty) .empty) (.node ⟨2,0,[3,3],[0,3],0⟩ (.node ⟨2,0,[3,3],[0,0],0⟩ .empty .empty) .empty))) (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[0,3],[0,3],3⟩ (.node ⟨2,3,[0,3],[0,0],3⟩ (.node ⟨2,3,[0,0],[0,3],3⟩ .empty .empty) .empty) (.node ⟨2,3,[3,3],[0,3],3⟩ (.node ⟨2,3,[3,0],[0,3],3⟩ .empty .empty) .empty)) (.node ⟨3,0,[0,3],[0,0],3⟩ (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨3,0,[0,0],[0,3],3⟩ .empty .empty) .empty) (.node ⟨3,0,[0,3],[3,0],3⟩ (.node ⟨3,0,[0,3],[0,3],3⟩ .empty .empty) .empty)))))
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0],[3,3]],[[0,0],[0,3],[3,0]],c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := fun q b => if q.val = 0 then (if b then (true, .R, some 3) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 0) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 1) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .R, some 1))
noncomputable def c63t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[3,0],[3,0],3⟩ (.node ⟨1,0,[0,3],[0,0],0⟩ (.node ⟨0,3,[3,0],[0,0],3⟩ (.node ⟨0,0,[3,0],[3,0],0⟩ (.node ⟨0,0,[3,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,0,[3,0],[0,3],0⟩ .empty .empty)) (.node ⟨0,0,[3,3],[0,3],0⟩ (.node ⟨0,0,[3,3],[0,0],0⟩ .empty .empty) (.node ⟨0,0,[3,3],[3,0],0⟩ .empty .empty))) (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,3,[3,3],[0,0],3⟩ (.node ⟨0,3,[3,0],[0,3],3⟩ .empty .empty) (.node ⟨0,3,[3,3],[0,3],3⟩ .empty .empty)) (.node ⟨1,0,[0,0],[3,0],0⟩ (.node ⟨1,0,[0,0],[0,3],0⟩ .empty .empty) .empty))) (.node ⟨1,0,[3,3],[3,0],0⟩ (.node ⟨1,0,[3,0],[0,3],0⟩ (.node ⟨1,0,[0,3],[3,0],0⟩ (.node ⟨1,0,[0,3],[0,3],0⟩ .empty .empty) (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty)) (.node ⟨1,0,[3,3],[0,0],0⟩ (.node ⟨1,0,[3,0],[3,0],0⟩ .empty .empty) (.node ⟨1,0,[3,3],[0,3],0⟩ .empty .empty))) (.node ⟨1,3,[0,3],[3,0],3⟩ (.node ⟨1,3,[0,3],[0,0],3⟩ (.node ⟨1,3,[0,0],[3,0],3⟩ .empty .empty) (.node ⟨1,3,[0,3],[0,3],3⟩ .empty .empty)) (.node ⟨1,3,[3,0],[0,3],3⟩ (.node ⟨1,3,[3,0],[0,0],3⟩ .empty .empty) .empty)))) (.node ⟨2,3,[0,3],[0,3],3⟩ (.node ⟨2,0,[3,0],[0,0],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[3,3],[0,3],3⟩ (.node ⟨1,3,[3,3],[0,0],3⟩ .empty .empty) (.node ⟨1,3,[3,3],[3,0],3⟩ .empty .empty)) (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨2,0,[0,0],[0,3],0⟩ .empty .empty) (.node ⟨2,0,[0,3],[0,3],0⟩ .empty .empty))) (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[3,3],[0,0],0⟩ (.node ⟨2,0,[3,0],[0,3],0⟩ .empty .empty) (.node ⟨2,0,[3,3],[0,3],0⟩ .empty .empty)) (.node ⟨2,3,[0,3],[0,0],3⟩ (.node ⟨2,3,[0,0],[0,3],3⟩ .empty .empty) .empty))) (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨2,3,[3,3],[0,3],3⟩ (.node ⟨2,3,[3,0],[0,3],3⟩ (.node ⟨2,3,[3,0],[0,0],3⟩ .empty .empty) (.node ⟨2,3,[3,3],[0,0],3⟩ .empty .empty)) (.node ⟨3,0,[0,0],[0,3],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) .empty)) (.node ⟨3,0,[3,3],[0,0],3⟩ (.node ⟨3,0,[0,3],[0,3],3⟩ (.node ⟨3,0,[0,3],[0,0],3⟩ .empty .empty) (.node ⟨3,0,[0,3],[3,0],3⟩ .empty .empty)) (.node ⟨3,0,[3,3],[3,0],3⟩ (.node ⟨3,0,[3,3],[0,3],3⟩ .empty .empty) .empty)))))
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0],[3,3]],[[0,0],[0,3],[3,0]],c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 2) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 1) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .R, some 1))
noncomputable def c64t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,0,0],[0,0,0],0⟩ (.node ⟨1,0,[3,0,3],[0,0,0],0⟩ (.node ⟨1,0,[0,0,0],[3,0,0],0⟩ (.node ⟨1,0,[0,0,0],[0,0,0],0⟩ (.node ⟨0,0,[0,0,0],[0,0,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[3,0,0],[0,0,0],0⟩ .empty .empty)) (.node ⟨1,3,[0,0,0],[3,0,3],3⟩ (.node ⟨1,0,[3,3,0],[3,0,0],0⟩ .empty .empty) (.node ⟨1,3,[3,0,0],[0,0,0],3⟩ .empty .empty))) (.node ⟨2,3,[3,0,0],[0,3,0],3⟩ (.node ⟨2,3,[0,0,0],[0,0,0],3⟩ (.node ⟨2,0,[3,3,0],[0,0,0],0⟩ (.node ⟨2,0,[0,0,0],[0,3,0],0⟩ .empty .empty) .empty) (.node ⟨2,3,[0,3,3],[0,0,0],3⟩ .empty .empty)) (.node ⟨3,0,[0,0,0],[3,0,0],3⟩ (.node ⟨3,0,[0,0,0],[0,0,0],3⟩ .empty .empty) (.node ⟨3,0,[0,3,3],[0,0,0],3⟩ .empty .empty))))
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨[[0,0,0],[0,3,3],[3,0,0],[3,3,0]],[[0,0,0],[0,3,0],[3,0,0]],c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 2) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 1) else (false, .R, some 3)) else (if b then (false, .R, some 0) else (true, .R, some 1))
noncomputable def c65t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨1,0,[3,3],[3,0],0⟩ (.node ⟨1,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,3],[3,0],0⟩ (.node ⟨0,0,[0,3],[0,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,0,[0,3],[0,3],0⟩ .empty .empty)) (.node ⟨1,0,[0,0],[0,3],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty) .empty)) (.node ⟨1,0,[3,0],[3,0],0⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,3],[3,0],0⟩ .empty .empty) (.node ⟨1,0,[3,0],[0,3],0⟩ .empty .empty)) (.node ⟨1,0,[3,3],[0,3],0⟩ (.node ⟨1,0,[3,3],[0,0],0⟩ .empty .empty) .empty))) (.node ⟨1,3,[3,0],[3,0],3⟩ (.node ⟨1,3,[0,3],[3,0],3⟩ (.node ⟨1,3,[0,0],[0,3],3⟩ (.node ⟨1,3,[0,0],[0,0],3⟩ .empty .empty) (.node ⟨1,3,[0,0],[3,0],3⟩ .empty .empty)) (.node ⟨1,3,[3,0],[0,3],3⟩ (.node ⟨1,3,[3,0],[0,0],3⟩ .empty .empty) .empty)) (.node ⟨1,3,[3,3],[3,0],3⟩ (.node ⟨1,3,[3,3],[0,3],3⟩ (.node ⟨1,3,[3,3],[0,0],3⟩ .empty .empty) .empty) (.node ⟨2,0,[0,0],[0,3],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty) .empty)))) (.node ⟨3,0,[0,0],[0,3],3⟩ (.node ⟨2,3,[0,3],[0,3],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[3,0],[0,3],0⟩ (.node ⟨2,0,[0,3],[0,3],0⟩ .empty .empty) (.node ⟨2,0,[3,3],[0,3],0⟩ .empty .empty)) (.node ⟨2,3,[0,3],[0,0],3⟩ (.node ⟨2,3,[0,0],[0,3],3⟩ .empty .empty) .empty)) (.node ⟨2,3,[3,3],[0,0],3⟩ (.node ⟨2,3,[3,0],[0,3],3⟩ (.node ⟨2,3,[3,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[3,3],[0,3],3⟩ .empty .empty) .empty))) (.node ⟨3,0,[3,3],[0,3],3⟩ (.node ⟨3,0,[3,0],[0,3],3⟩ (.node ⟨3,0,[0,3],[3,0],3⟩ (.node ⟨3,0,[0,0],[3,0],3⟩ .empty .empty) (.node ⟨3,0,[3,0],[0,0],3⟩ .empty .empty)) (.node ⟨3,0,[3,3],[0,0],3⟩ (.node ⟨3,0,[3,0],[3,0],3⟩ .empty .empty) .empty)) (.node ⟨3,3,[3,0],[0,3],0⟩ (.node ⟨3,3,[3,0],[0,0],0⟩ (.node ⟨3,0,[3,3],[3,0],3⟩ .empty .empty) .empty) (.node ⟨3,3,[3,3],[0,3],0⟩ (.node ⟨3,3,[3,3],[0,0],0⟩ .empty .empty) .empty)))))
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0],[3,3]],[[0,0],[0,3],[3,0]],c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 1) else (false, .R, some 3)) else (if b then (true, .R, some 0) else (true, .R, some 1))
noncomputable def c66t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,3],[0,3],0⟩ (.node ⟨1,0,[3,3],[0,3],0⟩ (.node ⟨1,0,[0,3],[0,0],0⟩ (.node ⟨0,0,[3,3],[3,0],0⟩ (.node ⟨0,0,[3,3],[0,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,0,[3,3],[0,3],0⟩ .empty .empty)) (.node ⟨1,0,[0,0],[0,3],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨1,0,[0,0],[3,0],0⟩ .empty .empty))) (.node ⟨1,0,[3,0],[0,3],0⟩ (.node ⟨1,0,[0,3],[3,0],0⟩ (.node ⟨1,0,[0,3],[0,3],0⟩ .empty .empty) (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty)) (.node ⟨1,0,[3,3],[0,0],0⟩ (.node ⟨1,0,[3,0],[3,0],0⟩ .empty .empty) .empty))) (.node ⟨1,3,[3,0],[3,0],3⟩ (.node ⟨1,3,[0,3],[0,3],3⟩ (.node ⟨1,3,[0,0],[3,0],3⟩ (.node ⟨1,0,[3,3],[3,0],0⟩ .empty .empty) (.node ⟨1,3,[0,3],[0,0],3⟩ .empty .empty)) (.node ⟨1,3,[3,0],[0,0],3⟩ (.node ⟨1,3,[0,3],[3,0],3⟩ .empty .empty) (.node ⟨1,3,[3,0],[0,3],3⟩ .empty .empty))) (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[3,3],[0,3],3⟩ (.node ⟨1,3,[3,3],[0,0],3⟩ .empty .empty) (.node ⟨1,3,[3,3],[3,0],3⟩ .empty .empty)) (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨2,0,[0,0],[0,3],0⟩ .empty .empty) .empty)))) (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨2,3,[0,3],[0,3],3⟩ (.node ⟨2,0,[3,3],[0,3],0⟩ (.node ⟨2,0,[3,0],[0,3],0⟩ (.node ⟨2,0,[3,0],[0,0],0⟩ .empty .empty) (.node ⟨2,0,[3,3],[0,0],0⟩ .empty .empty)) (.node ⟨2,3,[0,0],[0,3],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ .empty .empty) (.node ⟨2,3,[0,3],[0,0],3⟩ .empty .empty))) (.node ⟨2,3,[3,3],[0,3],3⟩ (.node ⟨2,3,[3,0],[0,3],3⟩ (.node ⟨2,3,[3,0],[0,0],3⟩ .empty .empty) (.node ⟨2,3,[3,3],[0,0],3⟩ .empty .empty)) (.node ⟨3,0,[0,0],[0,3],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) .empty))) (.node ⟨3,0,[3,3],[0,0],3⟩ (.node ⟨3,0,[3,0],[0,0],3⟩ (.node ⟨3,0,[0,3],[0,3],3⟩ (.node ⟨3,0,[0,3],[0,0],3⟩ .empty .empty) (.node ⟨3,0,[0,3],[3,0],3⟩ .empty .empty)) (.node ⟨3,0,[3,0],[3,0],3⟩ (.node ⟨3,0,[3,0],[0,3],3⟩ .empty .empty) .empty)) (.node ⟨3,3,[3,0],[0,3],3⟩ (.node ⟨3,0,[3,3],[3,0],3⟩ (.node ⟨3,0,[3,3],[0,3],3⟩ .empty .empty) (.node ⟨3,3,[3,0],[0,0],3⟩ .empty .empty)) (.node ⟨3,3,[3,3],[0,3],3⟩ (.node ⟨3,3,[3,3],[0,0],3⟩ .empty .empty) .empty)))))
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0],[3,3]],[[0,0],[0,3],[3,0]],c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 0) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 2) else (false, .R, some 3)) else (if b then (true, .L, some 0) else (true, .R, some 1))
noncomputable def c67t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,0],[3,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,3],[3,0],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨0,0,[3,0],[3,0],0⟩ (.node ⟨0,0,[3,0],[0,0],0⟩ .empty .empty) .empty)) (.node ⟨1,3,[0,0],[0,0],3⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,3],[0,0],0⟩ .empty .empty) .empty) (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[0,3],[0,0],3⟩ .empty .empty) .empty))) (.node ⟨2,3,[0,3],[0,0],3⟩ (.node ⟨2,0,[3,0],[0,0],0⟩ (.node ⟨2,0,[0,3],[3,0],0⟩ (.node ⟨2,0,[0,3],[0,0],0⟩ .empty .empty) .empty) (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[3,0],[3,0],0⟩ .empty .empty) .empty)) (.node ⟨3,3,[0,0],[0,0],3⟩ (.node ⟨3,0,[0,3],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨3,3,[0,3],[0,0],3⟩ .empty .empty))))
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0]],[[0,0]],c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .R, some 0) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 2) else (false, .R, some 3)) else (if b then (true, .L, some 1) else (true, .R, some 1))
noncomputable def c68t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,0],[0,3],0⟩ (.node ⟨1,0,[0,3],[3,0],0⟩ (.node ⟨0,0,[0,3],[0,3],0⟩ (.node ⟨0,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,3],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨0,0,[0,3],[0,0],0⟩ .empty .empty)) (.node ⟨1,0,[0,0],[0,3],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,3],[3,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[0,0],[3,0],0⟩ .empty .empty))) (.node ⟨1,3,[0,0],[0,3],0⟩ (.node ⟨1,0,[3,0],[3,0],0⟩ (.node ⟨1,0,[3,0],[0,3],0⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,3,[0,0],[0,0],0⟩ .empty .empty)) (.node ⟨1,3,[3,0],[0,3],0⟩ (.node ⟨1,3,[3,0],[0,0],0⟩ .empty .empty) (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty)))) (.node ⟨2,3,[0,3],[0,3],3⟩ (.node ⟨2,0,[3,0],[0,3],0⟩ (.node ⟨2,0,[0,3],[0,3],0⟩ (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨2,0,[0,0],[3,0],0⟩ .empty .empty) .empty) (.node ⟨2,0,[0,3],[3,0],0⟩ .empty .empty)) (.node ⟨2,3,[0,0],[0,3],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[3,0],[3,0],0⟩ .empty .empty) .empty) (.node ⟨2,3,[0,3],[0,0],3⟩ .empty .empty))) (.node ⟨3,3,[0,0],[0,0],3⟩ (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨3,0,[0,0],[0,3],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨3,0,[0,3],[3,0],3⟩ .empty .empty)) (.node ⟨3,3,[0,3],[0,0],3⟩ (.node ⟨3,3,[0,0],[0,3],3⟩ .empty .empty) (.node ⟨3,3,[0,3],[0,3],3⟩ .empty .empty)))))
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0]],[[0,0],[0,3],[3,0]],c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .R, some 0) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 2) else (false, .R, some 3)) else (if b then (true, .L, some 3) else (true, .R, some 1))
noncomputable def c69t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[3,0],[3,0],0⟩ (.node ⟨1,3,[3,3],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,3],[0,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,3,[3,0],[0,0],0⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty) .empty)) (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨2,0,[0,0],[3,0],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨2,0,[0,3],[3,0],0⟩ .empty .empty))) (.node ⟨3,0,[0,3],[3,0],3⟩ (.node ⟨2,3,[0,3],[0,0],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[3,3],[3,0],0⟩ .empty .empty) .empty) (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) .empty)) (.node ⟨3,3,[0,0],[0,0],3⟩ (.node ⟨3,0,[3,3],[3,0],3⟩ (.node ⟨3,0,[3,0],[3,0],3⟩ .empty .empty) .empty) (.node ⟨3,3,[0,3],[0,0],3⟩ .empty .empty))))
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0],[3,3]],[[0,0]],c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 0) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 2) else (false, .R, some 3)) else (if b then (true, .L, some 3) else (true, .R, some 1))
noncomputable def c70t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[3,0],[3,0],0⟩ (.node ⟨1,3,[3,3],[0,0],3⟩ (.node ⟨1,0,[0,3],[0,0],0⟩ (.node ⟨0,0,[3,3],[0,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty)) (.node ⟨1,3,[3,0],[0,0],3⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty) .empty)) (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨2,0,[0,0],[3,0],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨2,0,[3,0],[0,0],0⟩ (.node ⟨2,0,[0,3],[3,0],0⟩ .empty .empty) .empty))) (.node ⟨3,0,[0,3],[0,0],3⟩ (.node ⟨2,3,[0,3],[0,0],3⟩ (.node ⟨2,0,[3,3],[3,0],0⟩ (.node ⟨2,0,[3,3],[0,0],0⟩ .empty .empty) (.node ⟨2,3,[0,0],[0,0],3⟩ .empty .empty)) (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty) .empty)) (.node ⟨3,0,[3,3],[3,0],3⟩ (.node ⟨3,0,[3,0],[3,0],3⟩ (.node ⟨3,0,[0,3],[3,0],3⟩ .empty .empty) .empty) (.node ⟨3,3,[0,3],[0,0],3⟩ (.node ⟨3,3,[0,0],[0,0],3⟩ .empty .empty) .empty))))
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0],[3,3]],[[0,0]],c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .L, none) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 2) else (false, .R, some 3)) else (if b then (true, .R, some 0) else (true, .R, some 1))
noncomputable def c71t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,3],[3,0],0⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[3,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[0,3],[0,0],0⟩ .empty .empty)) (.node ⟨2,0,[0,0],[3,0],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨2,0,[0,3],[0,0],0⟩ .empty .empty))) (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[3,0],[3,0],0⟩ (.node ⟨2,0,[3,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨2,3,[0,3],[0,0],3⟩ .empty .empty)) (.node ⟨3,3,[0,0],[0,0],3⟩ (.node ⟨3,0,[0,3],[0,0],3⟩ .empty .empty) (.node ⟨3,3,[0,3],[0,0],3⟩ .empty .empty))))
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0]],[[0,0]],c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .L, none) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 2) else (false, .R, some 3)) else (if b then (true, .R, some 2) else (true, .R, some 1))
noncomputable def c72t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[3,0],[0,0],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty)) (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨2,0,[0,0],[3,0],0⟩ .empty .empty) (.node ⟨2,0,[0,3],[3,0],0⟩ .empty .empty))) (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[3,0],[3,0],0⟩ .empty .empty) (.node ⟨2,3,[0,3],[0,0],3⟩ .empty .empty)) (.node ⟨3,3,[0,0],[0,0],3⟩ (.node ⟨3,0,[0,3],[0,0],3⟩ .empty .empty) (.node ⟨3,3,[0,3],[0,0],3⟩ .empty .empty))))
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0]],[[0,0]],c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .L, none) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 2) else (false, .R, some 3)) else (if b then (true, .R, some 3) else (true, .R, some 1))
noncomputable def c73t : GhostNGram.LocalTree 4 := (.node ⟨2,3,[3,3],[3,0],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨1,0,[3,3],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty)) (.node ⟨2,0,[0,0],[3,0],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨2,0,[0,0],[3,3],0⟩ .empty .empty))) (.node ⟨2,3,[3,0],[3,0],3⟩ (.node ⟨2,3,[0,0],[3,3],3⟩ (.node ⟨2,3,[0,0],[3,0],3⟩ .empty .empty) (.node ⟨2,3,[3,0],[0,0],3⟩ .empty .empty)) (.node ⟨2,3,[3,3],[0,0],3⟩ (.node ⟨2,3,[3,0],[3,3],3⟩ .empty .empty) .empty))) (.node ⟨3,3,[0,0],[3,3],3⟩ (.node ⟨3,0,[3,3],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[3,3],[3,3],3⟩ .empty .empty) (.node ⟨3,0,[3,0],[0,0],3⟩ .empty .empty)) (.node ⟨3,3,[0,0],[3,0],3⟩ (.node ⟨3,3,[0,0],[0,0],3⟩ .empty .empty) .empty)) (.node ⟨3,3,[3,3],[0,0],3⟩ (.node ⟨3,3,[3,0],[3,0],3⟩ (.node ⟨3,3,[3,0],[0,0],3⟩ .empty .empty) (.node ⟨3,3,[3,0],[3,3],3⟩ .empty .empty)) (.node ⟨3,3,[3,3],[3,3],3⟩ (.node ⟨3,3,[3,3],[3,0],3⟩ .empty .empty) .empty))))
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨[[0,0],[3,0],[3,3]],[[0,0],[3,0],[3,3]],c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := fun q b => if q.val = 0 then (if b then (true, .R, some 0) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .L, some 0) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .R, some 1))
noncomputable def c74t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨0,3,[3,3],[0,0],3⟩ (.node ⟨0,3,[0,0],[0,0],3⟩ (.node ⟨0,0,[3,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,0,[3,3],[0,0],0⟩ .empty .empty)) (.node ⟨0,3,[3,0],[0,0],3⟩ (.node ⟨0,3,[0,3],[0,0],3⟩ .empty .empty) .empty)) (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,3],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,3,[3,3],[0,0],0⟩ (.node ⟨1,3,[3,0],[0,0],0⟩ .empty .empty) .empty))) (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,0,[3,3],[0,0],0⟩ (.node ⟨2,0,[3,0],[0,0],0⟩ (.node ⟨2,0,[0,3],[0,0],0⟩ .empty .empty) .empty) (.node ⟨2,3,[0,3],[0,0],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ .empty .empty) .empty)) (.node ⟨3,0,[0,3],[3,0],3⟩ (.node ⟨3,0,[0,3],[0,0],3⟩ (.node ⟨3,0,[0,0],[3,0],3⟩ .empty .empty) .empty) (.node ⟨3,0,[3,3],[3,0],3⟩ (.node ⟨3,0,[3,0],[3,0],3⟩ .empty .empty) .empty))))
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0],[3,3]],[[0,0]],c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := fun q b => if q.val = 0 then (if b then (true, .R, some 2) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .L, some 0) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .R, some 1))
noncomputable def c75t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,3,[0,3],[0,0],3⟩ (.node ⟨0,3,[0,0],[0,0],3⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨0,3,[3,3],[0,0],3⟩ (.node ⟨0,3,[3,0],[0,0],3⟩ .empty .empty) .empty)) (.node ⟨1,3,[3,3],[0,0],0⟩ (.node ⟨1,3,[3,0],[0,0],0⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty))) (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[3,3],[0,0],0⟩ (.node ⟨2,0,[3,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[0,3],[0,0],3⟩ .empty .empty) .empty)) (.node ⟨3,0,[3,0],[3,0],3⟩ (.node ⟨3,0,[0,3],[3,0],3⟩ (.node ⟨3,0,[0,3],[0,0],3⟩ .empty .empty) .empty) (.node ⟨3,0,[3,3],[3,0],3⟩ .empty .empty))))
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0],[3,3]],[[0,0]],c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .L, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (true, .R, some 0) else (true, .R, some 1))
noncomputable def c76t : GhostNGram.LocalTree 4 := (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨1,3,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[3,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,0,[3,3],[0,0],0⟩ .empty .empty)) (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,3],[0,0],0⟩ .empty .empty) .empty)) (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[3,3],[0,0],0⟩ .empty .empty) .empty) (.node ⟨2,0,[3,3],[0,0],0⟩ (.node ⟨2,0,[3,0],[0,0],0⟩ .empty .empty) .empty))) (.node ⟨3,0,[3,0],[3,0],3⟩ (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[0,3],[0,0],3⟩ .empty .empty) .empty) (.node ⟨3,0,[0,3],[3,0],3⟩ (.node ⟨3,0,[0,3],[0,0],3⟩ .empty .empty) .empty)) (.node ⟨3,3,[0,3],[0,0],3⟩ (.node ⟨3,3,[0,0],[0,0],3⟩ (.node ⟨3,0,[3,3],[3,0],3⟩ .empty .empty) .empty) (.node ⟨3,3,[3,3],[0,0],3⟩ (.node ⟨3,3,[3,0],[0,0],3⟩ .empty .empty) .empty))))
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0],[3,3]],[[0,0]],c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .R, some 0) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .R, some 1))
noncomputable def c77t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨0,0,[0,3],[0,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty)) (.node ⟨1,3,[3,3],[0,0],0⟩ (.node ⟨1,3,[3,0],[0,0],0⟩ .empty .empty) (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty))) (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨2,3,[0,3],[0,0],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ .empty .empty) (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty)) (.node ⟨3,0,[3,0],[3,0],3⟩ (.node ⟨3,0,[0,3],[3,0],3⟩ .empty .empty) (.node ⟨3,0,[3,3],[3,0],3⟩ .empty .empty))))
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0],[3,3]],[[0,0]],c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .R, some 1) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .R, some 1))
noncomputable def c78t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[3,3],[0,0],0⟩ (.node ⟨1,3,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,3],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty)) (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[3,3],[0,0],0⟩ .empty .empty) .empty) (.node ⟨2,0,[3,0],[0,0],0⟩ .empty .empty))) (.node ⟨3,0,[0,3],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[0,3],[0,0],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨3,0,[0,0],[3,0],3⟩ .empty .empty)) (.node ⟨3,0,[3,0],[3,0],3⟩ (.node ⟨3,0,[0,3],[3,0],3⟩ .empty .empty) (.node ⟨3,0,[3,3],[3,0],3⟩ .empty .empty))))
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0],[3,3]],[[0,0]],c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .R, some 2) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .R, some 1))
noncomputable def c79t : GhostNGram.LocalTree 4 := (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨1,3,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty)) (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[3,3],[0,0],0⟩ .empty .empty) (.node ⟨2,0,[0,3],[0,0],0⟩ .empty .empty))) (.node ⟨3,0,[0,3],[3,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[0,3],[0,0],3⟩ .empty .empty) (.node ⟨3,0,[0,0],[3,0],3⟩ .empty .empty)) (.node ⟨3,0,[3,3],[3,0],3⟩ (.node ⟨3,0,[3,0],[3,0],3⟩ .empty .empty) .empty)))
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0],[3,3]],[[0,0]],c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (false, .R, some 3) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .R, some 1))
noncomputable def c80t : GhostNGram.LocalTree 4 := (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨1,3,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty)) (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[3,3],[0,0],0⟩ .empty .empty) (.node ⟨2,0,[0,3],[0,0],0⟩ .empty .empty))) (.node ⟨3,0,[0,3],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[0,3],[0,0],3⟩ .empty .empty) (.node ⟨3,0,[0,0],[3,0],3⟩ .empty .empty)) (.node ⟨3,0,[3,0],[3,0],3⟩ (.node ⟨3,0,[0,3],[3,0],3⟩ .empty .empty) (.node ⟨3,0,[3,3],[3,0],3⟩ .empty .empty))))
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0],[3,3]],[[0,0]],c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := fun q b => if q.val = 0 then (if b then (true, .R, some 0) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .L, some 0) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .R, some 1))
noncomputable def c81t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[3,3],[0,0],3⟩ (.node ⟨0,3,[3,3],[0,0],3⟩ (.node ⟨0,3,[0,3],[3,0],3⟩ (.node ⟨0,0,[3,3],[0,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨0,3,[0,0],[3,0],3⟩ .empty .empty)) (.node ⟨0,3,[3,0],[3,0],3⟩ (.node ⟨0,3,[3,0],[0,0],3⟩ .empty .empty) .empty)) (.node ⟨1,0,[0,3],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,3,[3,3],[3,0],3⟩ .empty .empty) .empty) (.node ⟨1,3,[3,0],[0,0],3⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty) .empty))) (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,0,[3,3],[0,0],0⟩ (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨2,0,[3,0],[0,0],0⟩ .empty .empty)) (.node ⟨2,3,[0,3],[0,0],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ .empty .empty) .empty)) (.node ⟨3,0,[0,3],[3,0],3⟩ (.node ⟨3,0,[0,3],[0,0],3⟩ (.node ⟨3,0,[0,0],[3,0],3⟩ .empty .empty) .empty) (.node ⟨3,0,[3,3],[3,0],3⟩ (.node ⟨3,0,[3,0],[3,0],3⟩ .empty .empty) .empty))))
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0],[3,3]],[[0,0]],c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 0) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .R, some 1))
noncomputable def c82t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[3,0],[0,0],0⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[3,3],[0,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,0,[0,3],[0,0],0⟩ .empty .empty)) (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,3,[3,3],[0,0],3⟩ (.node ⟨1,3,[3,0],[0,0],3⟩ .empty .empty) .empty) (.node ⟨2,0,[0,3],[0,0],0⟩ .empty .empty))) (.node ⟨3,0,[0,0],[3,0],3⟩ (.node ⟨2,3,[0,3],[0,0],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[3,3],[0,0],0⟩ .empty .empty) .empty) (.node ⟨3,0,[0,0],[0,0],3⟩ .empty .empty)) (.node ⟨3,0,[3,0],[3,0],3⟩ (.node ⟨3,0,[0,3],[3,0],3⟩ (.node ⟨3,0,[0,3],[0,0],3⟩ .empty .empty) .empty) (.node ⟨3,0,[3,3],[3,0],3⟩ .empty .empty))))
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0],[3,3]],[[0,0]],c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 1) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (false, .L, some 0) else (true, .R, some 1))
noncomputable def c83t : GhostNGram.LocalTree 4 := (.node ⟨2,0,[0,0],[0,0],0⟩ (.node ⟨1,0,[0,0],[3,0],0⟩ (.node ⟨0,0,[0,0],[0,3],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty)) (.node ⟨1,0,[3,3],[0,0],0⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ .empty .empty) (.node ⟨1,3,[3,0],[0,0],3⟩ .empty .empty))) (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[0,3],0⟩ .empty .empty) (.node ⟨2,3,[3,0],[0,0],3⟩ .empty .empty)) (.node ⟨3,3,[0,0],[3,0],0⟩ (.node ⟨3,0,[0,0],[3,0],3⟩ .empty .empty) .empty)))
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨[[0,0],[3,0]],[[0,0],[3,0]],c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 1) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (true, .L, some 0) else (true, .R, some 1))
noncomputable def c84t : GhostNGram.LocalTree 4 := (.node ⟨1,3,[3,0],[0,0],3⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[3,3],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨1,0,[0,0],[0,0],0⟩ .empty .empty)) (.node ⟨1,3,[0,0],[3,0],3⟩ (.node ⟨1,0,[3,3],[0,0],0⟩ .empty .empty) .empty)) (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨2,3,[3,0],[0,0],3⟩ .empty .empty)) (.node ⟨3,3,[0,0],[3,0],3⟩ (.node ⟨3,0,[0,0],[3,0],3⟩ .empty .empty) .empty)))
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨[[0,0],[3,0]],[[0,0],[3,0]],c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := fun q b => if q.val = 0 then (if b then (false, .L, none) else (false, .R, some 1)) else if q.val = 1 then (if b then (true, .R, some 2) else (false, .L, some 2)) else if q.val = 2 then (if b then (true, .L, some 3) else (false, .R, some 3)) else (if b then (false, .L, none) else (true, .R, some 1))
noncomputable def c85t : GhostNGram.LocalTree 4 := (.node ⟨2,3,[0,0],[0,0],3⟩ (.node ⟨1,3,[3,3],[0,0],3⟩ (.node ⟨1,0,[3,0],[0,0],0⟩ (.node ⟨1,0,[0,0],[0,0],0⟩ (.node ⟨0,0,[0,0],[0,0],0⟩ .empty .empty) .empty) (.node ⟨1,3,[3,0],[0,0],3⟩ .empty .empty)) (.node ⟨2,0,[0,3],[0,0],0⟩ (.node ⟨2,0,[0,0],[0,0],0⟩ .empty .empty) (.node ⟨2,0,[3,3],[0,0],0⟩ .empty .empty))) (.node ⟨3,0,[0,3],[0,0],3⟩ (.node ⟨3,0,[0,0],[0,0],3⟩ (.node ⟨2,3,[0,3],[0,0],3⟩ .empty .empty) (.node ⟨3,0,[0,0],[3,0],3⟩ .empty .empty)) (.node ⟨3,0,[3,0],[3,0],3⟩ (.node ⟨3,0,[0,3],[3,0],3⟩ .empty .empty) (.node ⟨3,0,[3,3],[3,0],3⟩ .empty .empty))))
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨[[0,0],[0,3],[3,0],[3,3]],[[0,0]],c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def db : CertificateDB4 := (.node 19103453657 c9 (.node 1607090885 c80 (.node 1598894900 c59 (.node 1594931234 c54 (.node 1112988857 c16 (.node 1031325359 c26 (.node 1031325317 c19 .empty .empty) .empty) (.node 1594921931 c53 (.node 1594903409 c52 .empty .empty) .empty)) (.node 1598848784 c57 (.node 1594931276 c56 (.node 1594931255 c55 .empty .empty) .empty) (.node 1598848994 c58 .empty .empty))) (.node 1607017154 c74 (.node 1598987720 c62 (.node 1598922683 c61 (.node 1598913422 c60 .empty .empty) .empty) (.node 1599006032 c64 (.node 1598987930 c63 .empty .empty) .empty)) (.node 1607072363 c78 (.node 1607063102 c77 (.node 1607017196 c75 .empty .empty) .empty) (.node 1607081624 c79 .empty .empty)))) (.node 14206635080 c65 (.node 6495833870 c4 (.node 1607174234 c85 (.node 1607155712 c82 (.node 1607109764 c81 .empty .empty) .empty) (.node 5209342055 c83 (.node 4694745329 c3 .empty .empty) .empty)) (.node 13638945125 c20 (.node 10098010952 c6 (.node 8296922411 c5 .empty .empty) .empty) (.node 13638945335 c32 .empty .empty))) (.node 17241122375 c27 (.node 15501276575 c7 (.node 15440033876 c33 (.node 15440033666 c21 .empty .empty) .empty) (.node 17241122207 c22 (.node 17241122165 c17 .empty .empty) .empty)) (.node 19042210937 c29 (.node 19042210748 c23 (.node 17302365116 c8 .empty .empty) .empty) (.node 19042210958 c34 .empty .empty))))) (.node 33671432663 c38 (.node 28108896362 c13 (.node 23220227465 c84 (.node 22836340493 c37 (.node 22828172291 c36 (.node 22705630739 c10 .empty .empty) .empty) (.node 23216134103 c67 (.node 22877162981 c35 .empty .empty) .empty)) (.node 26307807821 c12 (.node 25017130034 c68 (.node 24506719280 c11 .empty .empty) .empty) (.node 28104812261 c1 .empty .empty))) (.node 32217520490 c66 (.node 31649830535 c24 (.node 28619399726 c70 (.node 28619307116 c69 .empty .empty) .empty) (.node 32213380823 c50 (.node 31706989343 c2 .empty .empty) .empty)) (.node 33450919265 c30 (.node 32225549777 c76 (.node 32221419371 c71 .empty .empty) .empty) (.node 33512161985 c14 .empty .empty)))) (.node 37053096347 c31 (.node 35252007785 c28 (.node 33683592356 c41 (.node 33675424154 c40 (.node 33671451185 c39 .empty .empty) .empty) (.node 35252007617 c25 (.node 35252007575 c18 .empty .empty) .empty)) (.node 35823596453 c72 (.node 35815557905 c51 (.node 35313250526 c15 .empty .empty) .empty) (.node 37053040571 c0 .empty .empty))) (.node 37273498613 c46 (.node 37236695399 c44 (.node 37232611571 c43 (.node 37232611361 c42 .empty .empty) .empty) (.node 37273480091 c45 .empty .empty)) (.node 37273544918 c49 (.node 37273535657 c48 (.node 37273526396 c47 .empty .empty) .empty) (.node 37624684994 c73 .empty .empty))))))
noncomputable def seed : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else none)
noncomputable def p_0 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (false, .L, some 0))
theorem bound_0 : SubtreeBound4 4 4 false p_0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_1 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (false, .L, some 1))
theorem bound_1 : SubtreeBound4 4 4 false p_1 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_2 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (false, .L, some 2))
theorem bound_2 : SubtreeBound4 4 4 false p_2 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_3 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (false, .L, some 3))
theorem bound_3 : SubtreeBound4 4 4 false p_3 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_4 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (false, .R, some 0))
theorem bound_4 : SubtreeBound4 4 4 false p_4 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_5 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (false, .R, some 1))
theorem bound_5 : SubtreeBound4 4 4 false p_5 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_6 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (false, .R, some 2))
theorem bound_6 : SubtreeBound4 4 4 false p_6 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_7 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (false, .R, some 3))
theorem bound_7 : SubtreeBound4 4 4 false p_7 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_8 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (true, .L, some 0))
noncomputable def p_8_0 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then some (false, .L, some 0) else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (true, .L, some 0))
theorem bound_8_0 : SubtreeBound4 3 4 false p_8_0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_8_1 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then some (false, .L, some 1) else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (true, .L, some 0))
theorem bound_8_1 : SubtreeBound4 3 4 false p_8_1 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_8_2 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then some (false, .L, some 2) else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (true, .L, some 0))
theorem bound_8_2 : SubtreeBound4 3 4 false p_8_2 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_8_3 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then some (false, .L, some 3) else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (true, .L, some 0))
theorem bound_8_3 : SubtreeBound4 3 4 false p_8_3 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_8_4 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then some (false, .R, some 0) else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (true, .L, some 0))
theorem bound_8_4 : SubtreeBound4 3 4 false p_8_4 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_8_5 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then some (false, .R, some 1) else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (true, .L, some 0))
theorem bound_8_5 : SubtreeBound4 3 4 false p_8_5 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_8_6 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then some (false, .R, some 2) else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (true, .L, some 0))
theorem bound_8_6 : SubtreeBound4 3 4 false p_8_6 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_8_7 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then some (false, .R, some 3) else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (true, .L, some 0))
theorem bound_8_7 : SubtreeBound4 3 4 false p_8_7 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_8_8 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then some (true, .L, some 0) else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (true, .L, some 0))
theorem bound_8_8 : SubtreeBound4 3 4 false p_8_8 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_8_9 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then some (true, .L, some 1) else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (true, .L, some 0))
theorem bound_8_9 : SubtreeBound4 3 4 false p_8_9 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_8_10 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then some (true, .L, some 2) else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (true, .L, some 0))
theorem bound_8_10 : SubtreeBound4 3 4 false p_8_10 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_8_11 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then some (true, .L, some 3) else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (true, .L, some 0))
theorem bound_8_11 : SubtreeBound4 3 4 false p_8_11 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_8_12 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then some (true, .R, some 0) else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (true, .L, some 0))
theorem bound_8_12 : SubtreeBound4 3 4 false p_8_12 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_8_13 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then some (true, .R, some 1) else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (true, .L, some 0))
theorem bound_8_13 : SubtreeBound4 3 4 false p_8_13 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_8_14 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then some (true, .R, some 2) else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (true, .L, some 0))
theorem bound_8_14 : SubtreeBound4 3 4 false p_8_14 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_8_15 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then some (true, .R, some 3) else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (true, .L, some 0))
theorem bound_8_15 : SubtreeBound4 3 4 false p_8_15 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
theorem bound_8 : SubtreeBound4 4 4 false p_8 := by
  have query : firstQuery p_8 107 initial = some (1, true) := by decide +kernel
  apply subtree4_of_children
  · intro h; rw [query] at h; cases h
  · intro q b h hf a ha
    rw [query] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    change a ∈ [(false, .L, some 0),(false, .L, some 1),(false, .L, some 2),(false, .L, some 3),(false, .R, some 0),(false, .R, some 1),(false, .R, some 2),(false, .R, some 3),(true, .L, some 0),(true, .L, some 1),(true, .L, some 2),(true, .L, some 3),(true, .R, some 0),(true, .R, some 1),(true, .R, some 2),(true, .R, some 3)] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq : defineAction p_8 1 true (false, .L, some 0) = p_8_0 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_8_0
    · have eq : defineAction p_8 1 true (false, .L, some 1) = p_8_1 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_8_1
    · have eq : defineAction p_8 1 true (false, .L, some 2) = p_8_2 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_8_2
    · have eq : defineAction p_8 1 true (false, .L, some 3) = p_8_3 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_8_3
    · have eq : defineAction p_8 1 true (false, .R, some 0) = p_8_4 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_8_4
    · have eq : defineAction p_8 1 true (false, .R, some 1) = p_8_5 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_8_5
    · have eq : defineAction p_8 1 true (false, .R, some 2) = p_8_6 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_8_6
    · have eq : defineAction p_8 1 true (false, .R, some 3) = p_8_7 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_8_7
    · have eq : defineAction p_8 1 true (true, .L, some 0) = p_8_8 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_8_8
    · have eq : defineAction p_8 1 true (true, .L, some 1) = p_8_9 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_8_9
    · have eq : defineAction p_8 1 true (true, .L, some 2) = p_8_10 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_8_10
    · have eq : defineAction p_8 1 true (true, .L, some 3) = p_8_11 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_8_11
    · have eq : defineAction p_8 1 true (true, .R, some 0) = p_8_12 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_8_12
    · have eq : defineAction p_8 1 true (true, .R, some 1) = p_8_13 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_8_13
    · have eq : defineAction p_8 1 true (true, .R, some 2) = p_8_14 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_8_14
    · have eq : defineAction p_8 1 true (true, .R, some 3) = p_8_15 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_8_15
noncomputable def p_9 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (true, .L, some 1))
theorem bound_9 : SubtreeBound4 4 4 false p_9 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_10 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (true, .L, some 2))
noncomputable def p_10_0 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then some (false, .L, some 0) else some (true, .L, some 2))
theorem bound_10_0 : SubtreeBound4 3 4 false p_10_0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_10_1 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then some (false, .L, some 1) else some (true, .L, some 2))
theorem bound_10_1 : SubtreeBound4 3 4 false p_10_1 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_10_2 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then some (false, .L, some 2) else some (true, .L, some 2))
theorem bound_10_2 : SubtreeBound4 3 4 false p_10_2 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_10_3 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then some (false, .L, some 3) else some (true, .L, some 2))
theorem bound_10_3 : SubtreeBound4 3 4 false p_10_3 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_10_4 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then some (false, .R, some 0) else some (true, .L, some 2))
theorem bound_10_4 : SubtreeBound4 3 4 false p_10_4 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_10_5 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then some (false, .R, some 1) else some (true, .L, some 2))
theorem bound_10_5 : SubtreeBound4 3 4 false p_10_5 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_10_6 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then some (false, .R, some 2) else some (true, .L, some 2))
theorem bound_10_6 : SubtreeBound4 3 4 false p_10_6 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_10_7 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then some (false, .R, some 3) else some (true, .L, some 2))
theorem bound_10_7 : SubtreeBound4 3 4 false p_10_7 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_10_8 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then some (true, .L, some 0) else some (true, .L, some 2))
theorem bound_10_8 : SubtreeBound4 3 4 false p_10_8 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_10_9 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then some (true, .L, some 1) else some (true, .L, some 2))
theorem bound_10_9 : SubtreeBound4 3 4 false p_10_9 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_10_10 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then some (true, .L, some 2) else some (true, .L, some 2))
theorem bound_10_10 : SubtreeBound4 3 4 false p_10_10 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_10_11 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then some (true, .L, some 3) else some (true, .L, some 2))
theorem bound_10_11 : SubtreeBound4 3 4 false p_10_11 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_10_12 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then some (true, .R, some 0) else some (true, .L, some 2))
theorem bound_10_12 : SubtreeBound4 3 4 false p_10_12 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_10_13 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then some (true, .R, some 1) else some (true, .L, some 2))
theorem bound_10_13 : SubtreeBound4 3 4 false p_10_13 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_10_14 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then some (true, .R, some 2) else some (true, .L, some 2))
theorem bound_10_14 : SubtreeBound4 3 4 false p_10_14 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_10_15 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then some (true, .R, some 3) else some (true, .L, some 2))
theorem bound_10_15 : SubtreeBound4 3 4 false p_10_15 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
theorem bound_10 : SubtreeBound4 4 4 false p_10 := by
  have query : firstQuery p_10 107 initial = some (3, true) := by decide +kernel
  apply subtree4_of_children
  · intro h; rw [query] at h; cases h
  · intro q b h hf a ha
    rw [query] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    change a ∈ [(false, .L, some 0),(false, .L, some 1),(false, .L, some 2),(false, .L, some 3),(false, .R, some 0),(false, .R, some 1),(false, .R, some 2),(false, .R, some 3),(true, .L, some 0),(true, .L, some 1),(true, .L, some 2),(true, .L, some 3),(true, .R, some 0),(true, .R, some 1),(true, .R, some 2),(true, .R, some 3)] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq : defineAction p_10 3 true (false, .L, some 0) = p_10_0 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_10_0
    · have eq : defineAction p_10 3 true (false, .L, some 1) = p_10_1 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_10_1
    · have eq : defineAction p_10 3 true (false, .L, some 2) = p_10_2 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_10_2
    · have eq : defineAction p_10 3 true (false, .L, some 3) = p_10_3 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_10_3
    · have eq : defineAction p_10 3 true (false, .R, some 0) = p_10_4 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_10_4
    · have eq : defineAction p_10 3 true (false, .R, some 1) = p_10_5 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_10_5
    · have eq : defineAction p_10 3 true (false, .R, some 2) = p_10_6 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_10_6
    · have eq : defineAction p_10 3 true (false, .R, some 3) = p_10_7 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_10_7
    · have eq : defineAction p_10 3 true (true, .L, some 0) = p_10_8 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_10_8
    · have eq : defineAction p_10 3 true (true, .L, some 1) = p_10_9 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_10_9
    · have eq : defineAction p_10 3 true (true, .L, some 2) = p_10_10 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_10_10
    · have eq : defineAction p_10 3 true (true, .L, some 3) = p_10_11 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_10_11
    · have eq : defineAction p_10 3 true (true, .R, some 0) = p_10_12 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_10_12
    · have eq : defineAction p_10 3 true (true, .R, some 1) = p_10_13 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_10_13
    · have eq : defineAction p_10 3 true (true, .R, some 2) = p_10_14 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_10_14
    · have eq : defineAction p_10 3 true (true, .R, some 3) = p_10_15 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_10_15
noncomputable def p_11 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (true, .L, some 3))
theorem bound_11 : SubtreeBound4 4 4 false p_11 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_12 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (true, .R, some 0))
theorem bound_12 : SubtreeBound4 4 4 false p_12 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_13 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (true, .R, some 1))
noncomputable def p_13_0 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then some (false, .L, some 0) else some (false, .R, some 3)) else (if b then none else some (true, .R, some 1))
theorem bound_13_0 : SubtreeBound4 3 4 false p_13_0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_13_1 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then some (false, .L, some 1) else some (false, .R, some 3)) else (if b then none else some (true, .R, some 1))
theorem bound_13_1 : SubtreeBound4 3 4 false p_13_1 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_13_2 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then some (false, .L, some 2) else some (false, .R, some 3)) else (if b then none else some (true, .R, some 1))
theorem bound_13_2 : SubtreeBound4 3 4 false p_13_2 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_13_3 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then some (false, .L, some 3) else some (false, .R, some 3)) else (if b then none else some (true, .R, some 1))
theorem bound_13_3 : SubtreeBound4 3 4 false p_13_3 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_13_4 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then some (false, .R, some 0) else some (false, .R, some 3)) else (if b then none else some (true, .R, some 1))
theorem bound_13_4 : SubtreeBound4 3 4 false p_13_4 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_13_5 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then some (false, .R, some 1) else some (false, .R, some 3)) else (if b then none else some (true, .R, some 1))
theorem bound_13_5 : SubtreeBound4 3 4 false p_13_5 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_13_6 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then some (false, .R, some 2) else some (false, .R, some 3)) else (if b then none else some (true, .R, some 1))
theorem bound_13_6 : SubtreeBound4 3 4 false p_13_6 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_13_7 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then some (false, .R, some 3) else some (false, .R, some 3)) else (if b then none else some (true, .R, some 1))
theorem bound_13_7 : SubtreeBound4 3 4 false p_13_7 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_13_8 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then some (true, .L, some 0) else some (false, .R, some 3)) else (if b then none else some (true, .R, some 1))
theorem bound_13_8 : SubtreeBound4 3 4 false p_13_8 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_13_9 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then some (true, .L, some 1) else some (false, .R, some 3)) else (if b then none else some (true, .R, some 1))
theorem bound_13_9 : SubtreeBound4 3 4 false p_13_9 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_13_10 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then some (true, .L, some 2) else some (false, .R, some 3)) else (if b then none else some (true, .R, some 1))
theorem bound_13_10 : SubtreeBound4 3 4 false p_13_10 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_13_11 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then some (true, .L, some 3) else some (false, .R, some 3)) else (if b then none else some (true, .R, some 1))
theorem bound_13_11 : SubtreeBound4 3 4 false p_13_11 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_13_12 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then some (true, .R, some 0) else some (false, .R, some 3)) else (if b then none else some (true, .R, some 1))
theorem bound_13_12 : SubtreeBound4 3 4 false p_13_12 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_13_13 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then some (true, .R, some 1) else some (false, .R, some 3)) else (if b then none else some (true, .R, some 1))
theorem bound_13_13 : SubtreeBound4 3 4 false p_13_13 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_13_14 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then some (true, .R, some 2) else some (false, .R, some 3)) else (if b then none else some (true, .R, some 1))
theorem bound_13_14 : SubtreeBound4 3 4 false p_13_14 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_13_15 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then some (true, .R, some 3) else some (false, .R, some 3)) else (if b then none else some (true, .R, some 1))
theorem bound_13_15 : SubtreeBound4 3 4 false p_13_15 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
theorem bound_13 : SubtreeBound4 4 4 false p_13 := by
  have query : firstQuery p_13 107 initial = some (2, true) := by decide +kernel
  apply subtree4_of_children
  · intro h; rw [query] at h; cases h
  · intro q b h hf a ha
    rw [query] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    change a ∈ [(false, .L, some 0),(false, .L, some 1),(false, .L, some 2),(false, .L, some 3),(false, .R, some 0),(false, .R, some 1),(false, .R, some 2),(false, .R, some 3),(true, .L, some 0),(true, .L, some 1),(true, .L, some 2),(true, .L, some 3),(true, .R, some 0),(true, .R, some 1),(true, .R, some 2),(true, .R, some 3)] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq : defineAction p_13 2 true (false, .L, some 0) = p_13_0 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_13_0
    · have eq : defineAction p_13 2 true (false, .L, some 1) = p_13_1 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_13_1
    · have eq : defineAction p_13 2 true (false, .L, some 2) = p_13_2 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_13_2
    · have eq : defineAction p_13 2 true (false, .L, some 3) = p_13_3 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_13_3
    · have eq : defineAction p_13 2 true (false, .R, some 0) = p_13_4 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_13_4
    · have eq : defineAction p_13 2 true (false, .R, some 1) = p_13_5 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_13_5
    · have eq : defineAction p_13 2 true (false, .R, some 2) = p_13_6 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_13_6
    · have eq : defineAction p_13 2 true (false, .R, some 3) = p_13_7 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_13_7
    · have eq : defineAction p_13 2 true (true, .L, some 0) = p_13_8 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_13_8
    · have eq : defineAction p_13 2 true (true, .L, some 1) = p_13_9 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_13_9
    · have eq : defineAction p_13 2 true (true, .L, some 2) = p_13_10 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_13_10
    · have eq : defineAction p_13 2 true (true, .L, some 3) = p_13_11 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_13_11
    · have eq : defineAction p_13 2 true (true, .R, some 0) = p_13_12 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_13_12
    · have eq : defineAction p_13 2 true (true, .R, some 1) = p_13_13 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_13_13
    · have eq : defineAction p_13 2 true (true, .R, some 2) = p_13_14 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_13_14
    · have eq : defineAction p_13 2 true (true, .R, some 3) = p_13_15 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_13_15
noncomputable def p_14 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (true, .R, some 2))
theorem bound_14 : SubtreeBound4 4 4 false p_14 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p_15 : PartialMachine 4 := fun q b => if q.val = 0 then (if b then none else some (false, .R, some 1)) else if q.val = 1 then (if b then none else some (false, .L, some 2)) else if q.val = 2 then (if b then none else some (false, .R, some 3)) else (if b then none else some (true, .R, some 3))
theorem bound_15 : SubtreeBound4 4 4 false p_15 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
theorem bound : SubtreeBound4 5 4 false seed := by
  have query : firstQuery seed 107 initial = some (3, false) := by decide +kernel
  apply subtree4_of_children
  · intro h; rw [query] at h; cases h
  · intro q b h hf a ha
    rw [query] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    change a ∈ [(false, .L, some 0),(false, .L, some 1),(false, .L, some 2),(false, .L, some 3),(false, .R, some 0),(false, .R, some 1),(false, .R, some 2),(false, .R, some 3),(true, .L, some 0),(true, .L, some 1),(true, .L, some 2),(true, .L, some 3),(true, .R, some 0),(true, .R, some 1),(true, .R, some 2),(true, .R, some 3)] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq : defineAction seed 3 false (false, .L, some 0) = p_0 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_0
    · have eq : defineAction seed 3 false (false, .L, some 1) = p_1 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_1
    · have eq : defineAction seed 3 false (false, .L, some 2) = p_2 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_2
    · have eq : defineAction seed 3 false (false, .L, some 3) = p_3 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_3
    · have eq : defineAction seed 3 false (false, .R, some 0) = p_4 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_4
    · have eq : defineAction seed 3 false (false, .R, some 1) = p_5 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_5
    · have eq : defineAction seed 3 false (false, .R, some 2) = p_6 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_6
    · have eq : defineAction seed 3 false (false, .R, some 3) = p_7 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_7
    · have eq : defineAction seed 3 false (true, .L, some 0) = p_8 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_8
    · have eq : defineAction seed 3 false (true, .L, some 1) = p_9 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_9
    · have eq : defineAction seed 3 false (true, .L, some 2) = p_10 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_10
    · have eq : defineAction seed 3 false (true, .L, some 3) = p_11 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_11
    · have eq : defineAction seed 3 false (true, .R, some 0) = p_12 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_12
    · have eq : defineAction seed 3 false (true, .R, some 1) = p_13 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_13
    · have eq : defineAction seed 3 false (true, .R, some 2) = p_14 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_14
    · have eq : defineAction seed 3 false (true, .R, some 3) = p_15 := by
        funext q b
        rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl
      simpa only [eq] using bound_15
end SchneewolfMath.BusyBeaver.BB4.Part010
