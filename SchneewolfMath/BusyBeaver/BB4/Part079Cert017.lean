import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c913M : Machine 4 := unpackMachine4 6165583207
noncomputable def c913tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x310f300c3c033f0030c000000030030300ccc0
noncomputable def c913tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00cc03f203338033d0ccc43f31033c400f2
noncomputable def c913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c913tll c913tlr
noncomputable def c913trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f333ccf00f3c33ccc333c30cccc33c0ccf0f33
noncomputable def c913trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33ccf0f0c33c3c0f3003c300f3303cc30f
noncomputable def c913tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200691) c913trl c913trr
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c913t⟩
theorem c913tll_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tll.values = true := by
  decide +kernel
theorem c913tlr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tlr.values = true := by
  decide +kernel
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c913tll c913tlr (by decide +kernel) c913tll_closed c913tlr_closed
theorem c913trl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913trl.values = true := by
  decide +kernel
theorem c913trr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913trr.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200691) c913trl c913trr (by decide +kernel) c913trl_closed c913trr_closed
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 2) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 6175183207
noncomputable def c914tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x310cf00cfc00ff000cc000000c0c00c300c3c0
noncomputable def c914tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcce003c80cf200fc8033d0ccc43f31033c40f3d
noncomputable def c914tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c914tll c914tlr
noncomputable def c914trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff3333cf03f330fccc0f3300cc0333c03cf0cf3
noncomputable def c914trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c3f0f0c33c330f3003c300f30c3ccf0f
noncomputable def c914tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53235) c914trl c914trr
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c914t⟩
theorem c914tll_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tll.values = true := by
  decide +kernel
theorem c914tlr_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tlr.values = true := by
  decide +kernel
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c914tll c914tlr (by decide +kernel) c914tll_closed c914tlr_closed
theorem c914trl_closed : every (GhostNGram.checkLocal c914M c914S 2) c914trl.values = true := by
  decide +kernel
theorem c914trr_closed : every (GhostNGram.checkLocal c914M c914S 2) c914trr.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 2) c914tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53235) c914trl c914trr (by decide +kernel) c914trl_closed c914trr_closed
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 2) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
