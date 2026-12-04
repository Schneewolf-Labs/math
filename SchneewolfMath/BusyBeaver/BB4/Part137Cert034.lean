import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c2312M : Machine 4 := unpackMachine4 11950883237
noncomputable def c2312tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc333f03033c0c03c30f000c3030ccc03f0
noncomputable def c2312tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23f07fc10ccbcc1fc300c133043c1
noncomputable def c2312tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2312tll c2312tlr
noncomputable def c2312trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330c003f00ff03fcfbcfef0f833e3cfbffe
noncomputable def c2312trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f3f0ffc3003fc0f
noncomputable def c2312tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c2312trl c2312trr
noncomputable def c2312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2312tl c2312tr
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2312t⟩
theorem c2312tll_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tll.values = true := by
  decide +kernel
theorem c2312tlr_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tlr.values = true := by
  decide +kernel
theorem c2312tl_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2312tll c2312tlr (by decide +kernel) c2312tll_closed c2312tlr_closed
theorem c2312trl_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312trl.values = true := by
  decide +kernel
theorem c2312trr_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312trr.values = true := by
  decide +kernel
theorem c2312tr_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c2312trl c2312trr (by decide +kernel) c2312trl_closed c2312trr_closed
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2312tl c2312tr (by decide +kernel) c2312tl_closed c2312tr_closed
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
