import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c515M : Machine 4 := unpackMachine4 8444643237
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc30330c33c30c00cc3fc0cff030c3303f0c33c0ccf0c03c00030c00c00330303c0c3f0
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c0cf300fcc0cf20ccc83f3203cf83fc10cf04cfc1033043ccc00304c0c130f040332
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 2) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 9724643237
noncomputable def c516tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c30cf0c3cc0cf30c03c0cc30c0cc0c030000c30030c30c0c330
noncomputable def c516tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c33c30cc0c0f030c30c33fc0c00cc0fc0c3f0c3fc0300c
noncomputable def c516tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52464) c516tll c516tlr
noncomputable def c516trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c133f04ccc10f304c3c100304c0c10c3303ccc00c0430c1
noncomputable def c516trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30333c0f3e003cc0cf30fcc80cf2030c803320ccc8033e
noncomputable def c516tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c516trl c516trr
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c516t⟩
theorem c516tll_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tll.values = true := by
  decide +kernel
theorem c516tlr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlr.values = true := by
  decide +kernel
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52464) c516tll c516tlr (by decide +kernel) c516tll_closed c516tlr_closed
theorem c516trl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trl.values = true := by
  decide +kernel
theorem c516trr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trr.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c516trl c516trr (by decide +kernel) c516trl_closed c516trr_closed
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 2) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
