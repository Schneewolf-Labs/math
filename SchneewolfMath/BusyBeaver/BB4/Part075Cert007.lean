import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part075
noncomputable def c898M : Machine 4 := unpackMachine4 14977463327
noncomputable def c898tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf033fc00030c0c3303cc00003c00fc00fc0
noncomputable def c898tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1ccc40f1c3c4031fc33cccff33031
noncomputable def c898tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c898tll c898tlr
noncomputable def c898trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08cc2f3083c23c37f0d3037c0d0c340c2
noncomputable def c898trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3ffc3f0ccccf33fcc33f
noncomputable def c898tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c898trl c898trr
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c898t⟩
theorem c898tll_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tll.values = true := by
  decide +kernel
theorem c898tlr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tlr.values = true := by
  decide +kernel
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c898tll c898tlr (by decide +kernel) c898tll_closed c898tlr_closed
theorem c898trl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898trl.values = true := by
  decide +kernel
theorem c898trr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898trr.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c898trl c898trr (by decide +kernel) c898trl_closed c898trr_closed
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part075
