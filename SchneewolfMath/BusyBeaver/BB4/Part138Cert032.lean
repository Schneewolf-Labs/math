import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c3271M : Machine 4 := unpackMachine4 773547237
noncomputable def c3271tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33000cc0300ccc3c03f000c303003c33f0
noncomputable def c3271tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1c304cc1cf33c010307cc1
noncomputable def c3271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c3271tll c3271tlr
noncomputable def c3271trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3bf32303bc0e0ccb332f3f7ffdf0c8f32
noncomputable def c3271trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcffce3c3bf0ef33bc33
noncomputable def c3271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c3271trl c3271trr
noncomputable def c3271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3271tl c3271tr
noncomputable def c3271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3271t⟩
theorem c3271tll_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271tll.values = true := by
  decide +kernel
theorem c3271tlr_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271tlr.values = true := by
  decide +kernel
theorem c3271tl_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c3271tll c3271tlr (by decide +kernel) c3271tll_closed c3271tlr_closed
theorem c3271trl_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271trl.values = true := by
  decide +kernel
theorem c3271trr_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271trr.values = true := by
  decide +kernel
theorem c3271tr_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c3271trl c3271trr (by decide +kernel) c3271trl_closed c3271trr_closed
theorem c3271t_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3271tl c3271tr (by decide +kernel) c3271tl_closed c3271tr_closed
noncomputable def c3271 : VerifiedNonhalting4 := ⟨c3271M,
  GhostNGram.check_neverHalts c3271M c3271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3271t_closed)⟩
noncomputable def c3272M : Machine 4 := unpackMachine4 773547257
noncomputable def c3272tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0040c1c3333cc00043f0cfc00f000c3030c3c300c
noncomputable def c3272tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff403df0f40fdcf04fc13307cc10f07fc1
noncomputable def c3272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c3272tll c3272tlr
noncomputable def c3272trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3b30efcc8c0ef038332ccc8c3200cb032f0c8f32
noncomputable def c3272trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf33f3bfcefc38ccef338c33
noncomputable def c3272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3272trl c3272trr
noncomputable def c3272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3272tl c3272tr
noncomputable def c3272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3272t⟩
theorem c3272tll_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272tll.values = true := by
  decide +kernel
theorem c3272tlr_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272tlr.values = true := by
  decide +kernel
theorem c3272tl_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c3272tll c3272tlr (by decide +kernel) c3272tll_closed c3272tlr_closed
theorem c3272trl_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272trl.values = true := by
  decide +kernel
theorem c3272trr_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272trr.values = true := by
  decide +kernel
theorem c3272tr_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3272trl c3272trr (by decide +kernel) c3272trl_closed c3272trr_closed
theorem c3272t_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3272tl c3272tr (by decide +kernel) c3272tl_closed c3272tr_closed
noncomputable def c3272 : VerifiedNonhalting4 := ⟨c3272M,
  GhostNGram.check_neverHalts c3272M c3272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3272t_closed)⟩
noncomputable def c3273M : Machine 4 := unpackMachine4 773547277
noncomputable def c3273tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cc0f3000cc0300ccc3c03f000c303003c33f0
noncomputable def c3273tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3df3f73c13f07fc13307cc1f0040c1c3043c1
noncomputable def c3273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c3273tll c3273tlr
noncomputable def c3273trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc3800e303bc0eccc8f3200cbc320ccbf32
noncomputable def c3273trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf30f3bfcefc380cef338c33
noncomputable def c3273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3273trl c3273trr
noncomputable def c3273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3273tl c3273tr
noncomputable def c3273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3273t⟩
theorem c3273tll_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273tll.values = true := by
  decide +kernel
theorem c3273tlr_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273tlr.values = true := by
  decide +kernel
theorem c3273tl_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c3273tll c3273tlr (by decide +kernel) c3273tll_closed c3273tlr_closed
theorem c3273trl_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273trl.values = true := by
  decide +kernel
theorem c3273trr_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273trr.values = true := by
  decide +kernel
theorem c3273tr_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3273trl c3273trr (by decide +kernel) c3273trl_closed c3273trr_closed
theorem c3273t_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3273tl c3273tr (by decide +kernel) c3273tl_closed c3273tr_closed
noncomputable def c3273 : VerifiedNonhalting4 := ⟨c3273M,
  GhostNGram.check_neverHalts c3273M c3273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3273t_closed)⟩
noncomputable def c3274M : Machine 4 := unpackMachine4 773547337
noncomputable def c3274tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fc00ff000fc0c0f0f03c0c3f03fcc0f330fccc0f030000c3c030fc0c3ff30
noncomputable def c3274tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f043fc13cf07f0c10cf07f3c100307cfccfc007c0ccf3fc3c00cf0f30f0c1
noncomputable def c3274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c3274tll c3274tlr
noncomputable def c3274trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc8f00efc0c8f3fd3fff403323f3f7f0fd0f3f430fdfff04f03d3c3f7fcfd
noncomputable def c3274trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc3ff3fc0cff3cefff3830f3ffc383f0e3fc3bf30e0cc38f30e03c3bf0ce
noncomputable def c3274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c3274trl c3274trr
noncomputable def c3274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c3274tl c3274tr
noncomputable def c3274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xfcf0c0), c3274t⟩
theorem c3274tll_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274tll.values = true := by
  decide +kernel
theorem c3274tlr_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274tlr.values = true := by
  decide +kernel
theorem c3274tl_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c3274tll c3274tlr (by decide +kernel) c3274tll_closed c3274tlr_closed
theorem c3274trl_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274trl.values = true := by
  decide +kernel
theorem c3274trr_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274trr.values = true := by
  decide +kernel
theorem c3274tr_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c3274trl c3274trr (by decide +kernel) c3274trl_closed c3274trr_closed
theorem c3274t_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c3274tl c3274tr (by decide +kernel) c3274tl_closed c3274tr_closed
noncomputable def c3274 : VerifiedNonhalting4 := ⟨c3274M,
  GhostNGram.check_neverHalts c3274M c3274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3274t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
