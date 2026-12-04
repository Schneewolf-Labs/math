import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c2277M : Machine 4 := unpackMachine4 7694703467
noncomputable def c2277tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff303f3c03fc03ff00fc303fc003cc03f00000000f0003f003f300
noncomputable def c2277tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3d3f0f40ff10c0f4f03d0fff000310c0f03c3c0cff003f1
noncomputable def c2277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262080) c2277tll c2277tlr
noncomputable def c2277trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf203fc8fc323ccc8ff320f3f403fd3fcf400fd0c3f4f032
noncomputable def c2277trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3cff3f3fcf0ff033fcccff003fcc0f3f338f3ce3ff3bc30f
noncomputable def c2277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c2277trl c2277trr
noncomputable def c2277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c2277tl c2277tr
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2277t⟩
theorem c2277tll_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tll.values = true := by
  decide +kernel
theorem c2277tlr_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tlr.values = true := by
  decide +kernel
theorem c2277tl_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262080) c2277tll c2277tlr (by decide +kernel) c2277tll_closed c2277tlr_closed
theorem c2277trl_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277trl.values = true := by
  decide +kernel
theorem c2277trr_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277trr.values = true := by
  decide +kernel
theorem c2277tr_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c2277trl c2277trr (by decide +kernel) c2277trl_closed c2277trr_closed
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c2277tl c2277tr (by decide +kernel) c2277tl_closed c2277tr_closed
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 8974703467
noncomputable def c2278tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fc0fff0303cfcf03ffc00f0f3ff00fc303fc0000003f000fcc03fcc0
noncomputable def c2278tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fd0f3f4f33d3c0f4fc3d3fcf4f3313fcc43c310c0c4f0313f0c40ff1
noncomputable def c2278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c2278tll c2278tlr
noncomputable def c2278trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ce3ff383cce0c338f0ce3f33800f203fc8f3323c0c8fc323fcc800ce
noncomputable def c2278trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3cff3f3fc0cf33c3fcf0ff333fcc0f30c3c0c0f3003fc00f3303fc30f
noncomputable def c2278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c2278trl c2278trr
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2278t⟩
theorem c2278tll_closed : every (GhostNGram.checkLocal c2278M c2278S 2) c2278tll.values = true := by
  decide +kernel
theorem c2278tlr_closed : every (GhostNGram.checkLocal c2278M c2278S 2) c2278tlr.values = true := by
  decide +kernel
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 2) c2278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c2278tll c2278tlr (by decide +kernel) c2278tll_closed c2278tlr_closed
theorem c2278trl_closed : every (GhostNGram.checkLocal c2278M c2278S 2) c2278trl.values = true := by
  decide +kernel
theorem c2278trr_closed : every (GhostNGram.checkLocal c2278M c2278S 2) c2278trr.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 2) c2278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c2278trl c2278trr (by decide +kernel) c2278trl_closed c2278trr_closed
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 2) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 10254703467
noncomputable def c2279tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f3fcc0fcf03ffc0fcc03ff0000003f000ff003f0c0
noncomputable def c2279tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd3f0f4f33d3fcf40ff10cff03ffc000c4f03d
noncomputable def c2279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c2279tll c2279tlr
noncomputable def c2279trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcce003c80ff23c338f33200ff4f0323f0c8ff32
noncomputable def c2279trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfcff033fcccff0f3fc30f3ff3bc00ff303fcf0f
noncomputable def c2279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c2279trl c2279trr
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2279t⟩
theorem c2279tll_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tll.values = true := by
  decide +kernel
theorem c2279tlr_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tlr.values = true := by
  decide +kernel
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c2279tll c2279tlr (by decide +kernel) c2279tll_closed c2279tlr_closed
theorem c2279trl_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279trl.values = true := by
  decide +kernel
theorem c2279trr_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279trr.values = true := by
  decide +kernel
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c2279trl c2279trr (by decide +kernel) c2279trl_closed c2279trr_closed
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
