import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c3276M : Machine 4 := unpackMachine4 773547377
noncomputable def c3276tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cccfc300cc3330f000c303003c03f0
noncomputable def c3276tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7fc1f0f43c10304cc1f304fc1
noncomputable def c3276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c3276tll c3276tlr
noncomputable def c3276trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc38c0ef038f3230cbc320ccbf32
noncomputable def c3276trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcfc33fc3bcceff38cf3
noncomputable def c3276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3276trl c3276trr
noncomputable def c3276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3276tl c3276tr
noncomputable def c3276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3276t⟩
theorem c3276tll_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276tll.values = true := by
  decide +kernel
theorem c3276tlr_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276tlr.values = true := by
  decide +kernel
theorem c3276tl_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c3276tll c3276tlr (by decide +kernel) c3276tll_closed c3276tlr_closed
theorem c3276trl_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276trl.values = true := by
  decide +kernel
theorem c3276trr_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276trr.values = true := by
  decide +kernel
theorem c3276tr_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3276trl c3276trr (by decide +kernel) c3276trl_closed c3276trr_closed
theorem c3276t_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3276tl c3276tr (by decide +kernel) c3276tl_closed c3276tr_closed
noncomputable def c3276 : VerifiedNonhalting4 := ⟨c3276M,
  GhostNGram.check_neverHalts c3276M c3276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3276t_closed)⟩
noncomputable def c3277M : Machine 4 := unpackMachine4 773547397
noncomputable def c3277tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3333f0c0330f000c303003c03f0
noncomputable def c3277tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f4fc1ff07cc1f0040c133043c1
noncomputable def c3277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c3277tll c3277tlr
noncomputable def c3277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcff3333cfc33ff38c333ccff0e0c38f0e303bffdf0c8332f03bcce
noncomputable def c3277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3277tl c3277tr
noncomputable def c3277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3277t⟩
theorem c3277tll_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277tll.values = true := by
  decide +kernel
theorem c3277tlr_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277tlr.values = true := by
  decide +kernel
theorem c3277tl_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c3277tll c3277tlr (by decide +kernel) c3277tll_closed c3277tlr_closed
theorem c3277tr_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277tr.values = true := by
  decide +kernel
theorem c3277t_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3277tl c3277tr (by decide +kernel) c3277tl_closed c3277tr_closed
noncomputable def c3277 : VerifiedNonhalting4 := ⟨c3277M,
  GhostNGram.check_neverHalts c3277M c3277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3277t_closed)⟩
noncomputable def c3278M : Machine 4 := unpackMachine4 773547437
noncomputable def c3278tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f30fccfc303c30f00f0c3c0c3000c3030f0c03f0
noncomputable def c3278tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc13307cc10f07c010304ffcf3f33fcfff30c1
noncomputable def c3278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c3278tll c3278tlr
noncomputable def c3278trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc8c0e0ccb3323ccbcfdfff70fdf0f40fd33f7c32
noncomputable def c3278trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf3fc3bcce0c3b30e3c3bfce
noncomputable def c3278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3278trl c3278trr
noncomputable def c3278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c3278tl c3278tr
noncomputable def c3278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3278t⟩
theorem c3278tll_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278tll.values = true := by
  decide +kernel
theorem c3278tlr_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278tlr.values = true := by
  decide +kernel
theorem c3278tl_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c3278tll c3278tlr (by decide +kernel) c3278tll_closed c3278tlr_closed
theorem c3278trl_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278trl.values = true := by
  decide +kernel
theorem c3278trr_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278trr.values = true := by
  decide +kernel
theorem c3278tr_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3278trl c3278trr (by decide +kernel) c3278trl_closed c3278trr_closed
theorem c3278t_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c3278tl c3278tr (by decide +kernel) c3278tl_closed c3278tr_closed
noncomputable def c3278 : VerifiedNonhalting4 := ⟨c3278M,
  GhostNGram.check_neverHalts c3278M c3278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3278t_closed)⟩
noncomputable def c3279M : Machine 4 := unpackMachine4 773547457
noncomputable def c3279tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc01f00703cc3f33fcc3c03f000c303003c33f0
noncomputable def c3279tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7fc130f7c3d0f073c1c304cc1f304fc1
noncomputable def c3279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3279tll c3279tlr
noncomputable def c3279trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef03bf32003b00e0ccb3323ff7ffdf0c8f32
noncomputable def c3279trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3f33bfcecc38f0efc3bc33
noncomputable def c3279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c3279trl c3279trr
noncomputable def c3279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3279tl c3279tr
noncomputable def c3279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3279t⟩
theorem c3279tll_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279tll.values = true := by
  decide +kernel
theorem c3279tlr_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279tlr.values = true := by
  decide +kernel
theorem c3279tl_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3279tll c3279tlr (by decide +kernel) c3279tll_closed c3279tlr_closed
theorem c3279trl_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279trl.values = true := by
  decide +kernel
theorem c3279trr_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279trr.values = true := by
  decide +kernel
theorem c3279tr_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c3279trl c3279trr (by decide +kernel) c3279trl_closed c3279trr_closed
theorem c3279t_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3279tl c3279tr (by decide +kernel) c3279tl_closed c3279tr_closed
noncomputable def c3279 : VerifiedNonhalting4 := ⟨c3279M,
  GhostNGram.check_neverHalts c3279M c3279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3279t_closed)⟩
noncomputable def c3280M : Machine 4 := unpackMachine4 773547477
noncomputable def c3280tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00703cc3f33fcc3c03f000c303003c33f0
noncomputable def c3280tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7fc1f0f7cfd0f073c1c304cc1f304fc1
noncomputable def c3280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3280tll c3280tlr
noncomputable def c3280trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3bc0e0c3b30e3ccbf32f0c8332ccc8c0e
noncomputable def c3280trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcffce333bcce3f3bc33
noncomputable def c3280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c3280trl c3280trr
noncomputable def c3280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3280tl c3280tr
noncomputable def c3280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3280t⟩
theorem c3280tll_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280tll.values = true := by
  decide +kernel
theorem c3280tlr_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280tlr.values = true := by
  decide +kernel
theorem c3280tl_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3280tll c3280tlr (by decide +kernel) c3280tll_closed c3280tlr_closed
theorem c3280trl_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280trl.values = true := by
  decide +kernel
theorem c3280trr_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280trr.values = true := by
  decide +kernel
theorem c3280tr_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c3280trl c3280trr (by decide +kernel) c3280trl_closed c3280trr_closed
theorem c3280t_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3280tl c3280tr (by decide +kernel) c3280tl_closed c3280tr_closed
noncomputable def c3280 : VerifiedNonhalting4 := ⟨c3280M,
  GhostNGram.check_neverHalts c3280M c3280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3280t_closed)⟩
noncomputable def c3281M : Machine 4 := unpackMachine4 773547537
noncomputable def c3281tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c303003c0cf0
noncomputable def c3281tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc13307cc10f07c01c0f30fccff00c1
noncomputable def c3281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c3281tll c3281tlr
noncomputable def c3281trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ef0c83323038ffdf0f7cfd0ff7ffd
noncomputable def c3281trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3ff3bc3333cfcce3c3bf0e3338fce
noncomputable def c3281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c3281trl c3281trr
noncomputable def c3281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c3281tl c3281tr
noncomputable def c3281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3281t⟩
theorem c3281tll_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281tll.values = true := by
  decide +kernel
theorem c3281tlr_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281tlr.values = true := by
  decide +kernel
theorem c3281tl_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c3281tll c3281tlr (by decide +kernel) c3281tll_closed c3281tlr_closed
theorem c3281trl_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281trl.values = true := by
  decide +kernel
theorem c3281trr_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281trr.values = true := by
  decide +kernel
theorem c3281tr_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c3281trl c3281trr (by decide +kernel) c3281trl_closed c3281trr_closed
theorem c3281t_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c3281tl c3281tr (by decide +kernel) c3281tl_closed c3281tr_closed
noncomputable def c3281 : VerifiedNonhalting4 := ⟨c3281M,
  GhostNGram.check_neverHalts c3281M c3281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3281t_closed)⟩
noncomputable def c3282M : Machine 4 := unpackMachine4 773547557
noncomputable def c3282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc1f3043c103073fcf004cc1c0f03f0cfc00f000c3030c3c30fc
noncomputable def c3282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3f0cccf3f338f0efc3bfcef038332303bffdf0f7cfdf0c830e
noncomputable def c3282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c3282tl c3282tr
noncomputable def c3282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3282t⟩
theorem c3282tl_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tl.values = true := by
  decide +kernel
theorem c3282tr_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tr.values = true := by
  decide +kernel
theorem c3282t_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c3282tl c3282tr (by decide +kernel) c3282tl_closed c3282tr_closed
noncomputable def c3282 : VerifiedNonhalting4 := ⟨c3282M,
  GhostNGram.check_neverHalts c3282M c3282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3282t_closed)⟩
noncomputable def c3283M : Machine 4 := unpackMachine4 773547597
noncomputable def c3283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff043c13f04cc1f0040c1f3070fccfc303cc3c0030c0c00f00fc33fc
noncomputable def c3283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcfc33f33bfce33ccf0ef03830e0ccbcfdfff7c32303bf0e
noncomputable def c3283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3283tl c3283tr
noncomputable def c3283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3283t⟩
theorem c3283tl_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283tl.values = true := by
  decide +kernel
theorem c3283tr_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283tr.values = true := by
  decide +kernel
theorem c3283t_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3283tl c3283tr (by decide +kernel) c3283tl_closed c3283tr_closed
noncomputable def c3283 : VerifiedNonhalting4 := ⟨c3283M,
  GhostNGram.check_neverHalts c3283M c3283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3283t_closed)⟩
noncomputable def c3284M : Machine 4 := unpackMachine4 776747217
noncomputable def c3284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf30cc8c0ef03bc3d30cbc0100c30010307c32
noncomputable def c3284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3284t⟩
theorem c3284t_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284t.values = true := by
  decide +kernel
noncomputable def c3284 : VerifiedNonhalting4 := ⟨c3284M,
  GhostNGram.check_neverHalts c3284M c3284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3284t_closed)⟩
noncomputable def c3285M : Machine 4 := unpackMachine4 779947217
noncomputable def c3285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccb032f0cb0c100c3c010307c3d
noncomputable def c3285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc0e3ccbf323038c33
noncomputable def c3285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3285tl c3285tr
noncomputable def c3285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3285t⟩
theorem c3285tl_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285tl.values = true := by
  decide +kernel
theorem c3285tr_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285tr.values = true := by
  decide +kernel
theorem c3285t_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3285tl c3285tr (by decide +kernel) c3285tl_closed c3285tr_closed
noncomputable def c3285 : VerifiedNonhalting4 := ⟨c3285M,
  GhostNGram.check_neverHalts c3285M c3285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3285t_closed)⟩
noncomputable def c3286M : Machine 4 := unpackMachine4 783147217
noncomputable def c3286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbc320ccb33203070c100c0c01f007c3d
noncomputable def c3286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c0cfc3333cfc0e003b00e3038033
noncomputable def c3286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3286tl c3286tr
noncomputable def c3286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3286t⟩
theorem c3286tl_closed : every (GhostNGram.checkLocal c3286M c3286S 1) c3286tl.values = true := by
  decide +kernel
theorem c3286tr_closed : every (GhostNGram.checkLocal c3286M c3286S 1) c3286tr.values = true := by
  decide +kernel
theorem c3286t_closed : every (GhostNGram.checkLocal c3286M c3286S 1) c3286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3286tl c3286tr (by decide +kernel) c3286tl_closed c3286tr_closed
noncomputable def c3286 : VerifiedNonhalting4 := ⟨c3286M,
  GhostNGram.check_neverHalts c3286M c3286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3286t_closed)⟩
noncomputable def c3287M : Machine 4 := unpackMachine4 789547257
noncomputable def c3287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3dc007c010307c0c00c000c3030001
noncomputable def c3287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0ccc0e30cbc320ccbc0e
noncomputable def c3287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3287tl c3287tr
noncomputable def c3287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3287t⟩
theorem c3287tl_closed : every (GhostNGram.checkLocal c3287M c3287S 1) c3287tl.values = true := by
  decide +kernel
theorem c3287tr_closed : every (GhostNGram.checkLocal c3287M c3287S 1) c3287tr.values = true := by
  decide +kernel
theorem c3287t_closed : every (GhostNGram.checkLocal c3287M c3287S 1) c3287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3287tl c3287tr (by decide +kernel) c3287tl_closed c3287tr_closed
noncomputable def c3287 : VerifiedNonhalting4 := ⟨c3287M,
  GhostNGram.check_neverHalts c3287M c3287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3287t_closed)⟩
noncomputable def c3288M : Machine 4 := unpackMachine4 789547277
noncomputable def c3288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0c80c1c307c3d3033c0c00c000cc033c01
noncomputable def c3288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf3fcc8c0e0ccb3323ccbc0e
noncomputable def c3288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3288tl c3288tr
noncomputable def c3288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3288t⟩
theorem c3288tl_closed : every (GhostNGram.checkLocal c3288M c3288S 1) c3288tl.values = true := by
  decide +kernel
theorem c3288tr_closed : every (GhostNGram.checkLocal c3288M c3288S 1) c3288tr.values = true := by
  decide +kernel
theorem c3288t_closed : every (GhostNGram.checkLocal c3288M c3288S 1) c3288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3288tl c3288tr (by decide +kernel) c3288tl_closed c3288tr_closed
noncomputable def c3288 : VerifiedNonhalting4 := ⟨c3288M,
  GhostNGram.check_neverHalts c3288M c3288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3288t_closed)⟩
noncomputable def c3289M : Machine 4 := unpackMachine4 789547297
noncomputable def c3289tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fd3c0f400fdfc0043001cc00400c13c030000c0c030f030000c03030fc0c3f00c
noncomputable def c3289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0cc30f3300cff00e000cfc0330c038c00ef00380332fc3f7f03200038f00e
noncomputable def c3289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c3289tl c3289tr
noncomputable def c3289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c3289t⟩
theorem c3289tl_closed : every (GhostNGram.checkLocal c3289M c3289S 2) c3289tl.values = true := by
  decide +kernel
theorem c3289tr_closed : every (GhostNGram.checkLocal c3289M c3289S 2) c3289tr.values = true := by
  decide +kernel
theorem c3289t_closed : every (GhostNGram.checkLocal c3289M c3289S 2) c3289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c3289tl c3289tr (by decide +kernel) c3289tl_closed c3289tr_closed
noncomputable def c3289 : VerifiedNonhalting4 := ⟨c3289M,
  GhostNGram.check_neverHalts c3289M c3289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3289t_closed)⟩
noncomputable def c3290M : Machine 4 := unpackMachine4 789547337
noncomputable def c3290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333ccc0ef0c8332f03bc010304c0c00c000cf033c3d
noncomputable def c3290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3290t⟩
theorem c3290t_closed : every (GhostNGram.checkLocal c3290M c3290S 1) c3290t.values = true := by
  decide +kernel
noncomputable def c3290 : VerifiedNonhalting4 := ⟨c3290M,
  GhostNGram.check_neverHalts c3290M c3290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3290t_closed)⟩
noncomputable def c3291M : Machine 4 := unpackMachine4 789547357
noncomputable def c3291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df0040c100f7c0c00c000c3030001
noncomputable def c3291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f038c33f0cc33200c8c32f0c8c0e
noncomputable def c3291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3291tl c3291tr
noncomputable def c3291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3291t⟩
theorem c3291tl_closed : every (GhostNGram.checkLocal c3291M c3291S 1) c3291tl.values = true := by
  decide +kernel
theorem c3291tr_closed : every (GhostNGram.checkLocal c3291M c3291S 1) c3291tr.values = true := by
  decide +kernel
theorem c3291t_closed : every (GhostNGram.checkLocal c3291M c3291S 1) c3291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3291tl c3291tr (by decide +kernel) c3291tl_closed c3291tr_closed
noncomputable def c3291 : VerifiedNonhalting4 := ⟨c3291M,
  GhostNGram.check_neverHalts c3291M c3291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3291t_closed)⟩
noncomputable def c3292M : Machine 4 := unpackMachine4 789547377
noncomputable def c3292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc33f0ccc0e0cc800ef0380320307c3df0300300030c0cf007c32
noncomputable def c3292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3292t⟩
theorem c3292t_closed : every (GhostNGram.checkLocal c3292M c3292S 1) c3292t.values = true := by
  decide +kernel
noncomputable def c3292 : VerifiedNonhalting4 := ⟨c3292M,
  GhostNGram.check_neverHalts c3292M c3292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3292t_closed)⟩
noncomputable def c3293M : Machine 4 := unpackMachine4 789547437
noncomputable def c3293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0f3c01030403c00c0c30f0c0c3c
noncomputable def c3293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfc0ef0cc33233f7cfdf0c8c0e
noncomputable def c3293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3293tl c3293tr
noncomputable def c3293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3293t⟩
theorem c3293tl_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293tl.values = true := by
  decide +kernel
theorem c3293tr_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293tr.values = true := by
  decide +kernel
theorem c3293t_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3293tl c3293tr (by decide +kernel) c3293tl_closed c3293tr_closed
noncomputable def c3293 : VerifiedNonhalting4 := ⟨c3293M,
  GhostNGram.check_neverHalts c3293M c3293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3293t_closed)⟩
noncomputable def c3294M : Machine 4 := unpackMachine4 789547457
noncomputable def c3294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3f03bc33003bc320cc8c0e0304c01f004c3c00c003cf0f3c3d
noncomputable def c3294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3294t⟩
theorem c3294t_closed : every (GhostNGram.checkLocal c3294M c3294S 1) c3294t.values = true := by
  decide +kernel
noncomputable def c3294 : VerifiedNonhalting4 := ⟨c3294M,
  GhostNGram.check_neverHalts c3294M c3294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3294t_closed)⟩
noncomputable def c3295M : Machine 4 := unpackMachine4 789547477
noncomputable def c3295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf3303bc320ccbc0ef0f7c010304c3c00c003cf0f0c32
noncomputable def c3295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3295t⟩
theorem c3295t_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295t.values = true := by
  decide +kernel
noncomputable def c3295 : VerifiedNonhalting4 := ⟨c3295M,
  GhostNGram.check_neverHalts c3295M c3295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3295t_closed)⟩
noncomputable def c3296M : Machine 4 := unpackMachine4 789547497
noncomputable def c3296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf3f0383323038c33f0f7c010304c3c00c003cf0f3c32
noncomputable def c3296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3296t⟩
theorem c3296t_closed : every (GhostNGram.checkLocal c3296M c3296S 1) c3296t.values = true := by
  decide +kernel
noncomputable def c3296 : VerifiedNonhalting4 := ⟨c3296M,
  GhostNGram.check_neverHalts c3296M c3296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3296t_closed)⟩
noncomputable def c3297M : Machine 4 := unpackMachine4 789547537
noncomputable def c3297tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x167480002010000000c80407792d38ac000f5646af0003da71abc000138d6670ef5809699c0000000060000046b31800000c8d6670077c6ac8ac
noncomputable def c3297tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38003793000f598de4cef5b23564e3bd738d5939eb3800048300000190e080004c6438201de0001634077c6b358d3bd60000e09eb38004b26
noncomputable def c3297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90583553) c3297tl c3297tr
noncomputable def c3297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x12d38d591a92d38d6769c6ac8c6ac0009598c0018000), (unpackWindows 5 3 5 0xef3bd6f59c0038000), c3297t⟩
theorem c3297tl_closed : every (GhostNGram.checkLocal c3297M c3297S 2) c3297tl.values = true := by
  decide +kernel
theorem c3297tr_closed : every (GhostNGram.checkLocal c3297M c3297S 2) c3297tr.values = true := by
  decide +kernel
theorem c3297t_closed : every (GhostNGram.checkLocal c3297M c3297S 2) c3297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90583553) c3297tl c3297tr (by decide +kernel) c3297tl_closed c3297tr_closed
noncomputable def c3297 : VerifiedNonhalting4 := ⟨c3297M,
  GhostNGram.check_neverHalts c3297M c3297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3297t_closed)⟩
noncomputable def c3298M : Machine 4 := unpackMachine4 789547557
noncomputable def c3298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cfc0ef0cc332f3f7c3230380fd0307c3df0f003000f0c3cf004cfd
noncomputable def c3298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3298t⟩
theorem c3298t_closed : every (GhostNGram.checkLocal c3298M c3298S 1) c3298t.values = true := by
  decide +kernel
noncomputable def c3298 : VerifiedNonhalting4 := ⟨c3298M,
  GhostNGram.check_neverHalts c3298M c3298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3298t_closed)⟩
noncomputable def c3299M : Machine 4 := unpackMachine4 792747217
noncomputable def c3299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333ccc0ef0c8332f038c3df0f40c100c3c0100f4c32
noncomputable def c3299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3299t⟩
theorem c3299t_closed : every (GhostNGram.checkLocal c3299M c3299S 1) c3299t.values = true := by
  decide +kernel
noncomputable def c3299 : VerifiedNonhalting4 := ⟨c3299M,
  GhostNGram.check_neverHalts c3299M c3299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3299t_closed)⟩
noncomputable def c3300M : Machine 4 := unpackMachine4 795947217
noncomputable def c3300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cfc0e0038c0e30cc032f0c80c100c3c01f0f4332
noncomputable def c3300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3300t⟩
theorem c3300t_closed : every (GhostNGram.checkLocal c3300M c3300S 1) c3300t.values = true := by
  decide +kernel
noncomputable def c3300 : VerifiedNonhalting4 := ⟨c3300M,
  GhostNGram.check_neverHalts c3300M c3300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3300t_closed)⟩
noncomputable def c3301M : Machine 4 := unpackMachine4 2079147217
noncomputable def c3301tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x135e5ad84003d795e6900136b5ad84004f2bcb413b560257924004f2d6b6101da000163567480002010000000c80407d72bcab80000000060007d12bcab86ae40012b8000492bcb41
noncomputable def c3301tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b56026247c003d78ed370001cb6120c000579048300016b6120c003800369301da4af1cb800072d6c2600015e5b099ab38004c2600000190e0800072bc81e00016b5b099ab38000483
noncomputable def c3301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019383645058) c3301tl c3301tr
noncomputable def c3301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x395e12bcaf2dcb5ad6b5795012a00100018000), (unpackWindows 5 3 5 0xed3b56d59c0038000), c3301t⟩
theorem c3301tl_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301tl.values = true := by
  decide +kernel
theorem c3301tr_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301tr.values = true := by
  decide +kernel
theorem c3301t_closed : every (GhostNGram.checkLocal c3301M c3301S 2) c3301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019383645058) c3301tl c3301tr (by decide +kernel) c3301tl_closed c3301tr_closed
noncomputable def c3301 : VerifiedNonhalting4 := ⟨c3301M,
  GhostNGram.check_neverHalts c3301M c3301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3301t_closed)⟩
noncomputable def c3302M : Machine 4 := unpackMachine4 14879147217
noncomputable def c3302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f40fd33f7c0100c0c30f0c00c1
noncomputable def c3302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffc330cc8c0ef038cf3
noncomputable def c3302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3302tl c3302tr
noncomputable def c3302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3302t⟩
theorem c3302tl_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302tl.values = true := by
  decide +kernel
theorem c3302tr_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302tr.values = true := by
  decide +kernel
theorem c3302t_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3302tl c3302tr (by decide +kernel) c3302tl_closed c3302tr_closed
noncomputable def c3302 : VerifiedNonhalting4 := ⟨c3302M,
  GhostNGram.check_neverHalts c3302M c3302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3302t_closed)⟩
noncomputable def c3303M : Machine 4 := unpackMachine4 805547217
noncomputable def c3303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333ccc3ef0c8332f0fbc3d33f7c0100c3c300307cfd
noncomputable def c3303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3303t⟩
theorem c3303t_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303t.values = true := by
  decide +kernel
noncomputable def c3303 : VerifiedNonhalting4 := ⟨c3303M,
  GhostNGram.check_neverHalts c3303M c3303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3303t_closed)⟩
noncomputable def c3304M : Machine 4 := unpackMachine4 808747217
noncomputable def c3304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccc3ef0fbc33f0f7c3200c3c010304332
noncomputable def c3304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3304t⟩
theorem c3304t_closed : every (GhostNGram.checkLocal c3304M c3304S 1) c3304t.values = true := by
  decide +kernel
noncomputable def c3304 : VerifiedNonhalting4 := ⟨c3304M,
  GhostNGram.check_neverHalts c3304M c3304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3304t_closed)⟩
noncomputable def c3305M : Machine 4 := unpackMachine4 811947217
noncomputable def c3305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccc3ef0fbc33f0f7c3200c3c010304332
noncomputable def c3305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3305t⟩
theorem c3305t_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305t.values = true := by
  decide +kernel
noncomputable def c3305 : VerifiedNonhalting4 := ⟨c3305M,
  GhostNGram.check_neverHalts c3305M c3305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3305t_closed)⟩
noncomputable def c3306M : Machine 4 := unpackMachine4 815147217
noncomputable def c3306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccc3ef0fbc33f0f7c3200c3c010304332
noncomputable def c3306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3306t⟩
theorem c3306t_closed : every (GhostNGram.checkLocal c3306M c3306S 1) c3306t.values = true := by
  decide +kernel
noncomputable def c3306 : VerifiedNonhalting4 := ⟨c3306M,
  GhostNGram.check_neverHalts c3306M c3306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3306t_closed)⟩
noncomputable def c3307M : Machine 4 := unpackMachine4 821547237
noncomputable def c3307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc307cccf0040c103330cc00c000cc030ccc
noncomputable def c3307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc3ef0cccf33ccbf32f0c8332ccc8c3e
noncomputable def c3307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3307tl c3307tr
noncomputable def c3307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3307t⟩
theorem c3307tl_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307tl.values = true := by
  decide +kernel
theorem c3307tr_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307tr.values = true := by
  decide +kernel
theorem c3307t_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3307tl c3307tr (by decide +kernel) c3307tl_closed c3307tr_closed
noncomputable def c3307 : VerifiedNonhalting4 := ⟨c3307M,
  GhostNGram.check_neverHalts c3307M c3307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3307t_closed)⟩
noncomputable def c3308M : Machine 4 := unpackMachine4 821547257
noncomputable def c3308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303df0f40c1c30403d3333ccc00c00ccc333c01
noncomputable def c3308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc3ef0cccf33ccbf32f0c8332ccc8c3e
noncomputable def c3308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3308tl c3308tr
noncomputable def c3308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3308t⟩
theorem c3308tl_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308tl.values = true := by
  decide +kernel
theorem c3308tr_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308tr.values = true := by
  decide +kernel
theorem c3308t_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3308tl c3308tr (by decide +kernel) c3308tl_closed c3308tr_closed
noncomputable def c3308 : VerifiedNonhalting4 := ⟨c3308M,
  GhostNGram.check_neverHalts c3308M c3308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3308t_closed)⟩
noncomputable def c3309M : Machine 4 := unpackMachine4 821547277
noncomputable def c3309tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc3fc3ff00333cf000c00f033c03f0
noncomputable def c3309tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f07c3df3f7c010f30fccff300c1
noncomputable def c3309tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3309tll c3309tlr
noncomputable def c3309trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe30fbc3e03f803efff7c320ccb03e
noncomputable def c3309trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfc3333ccffef3f83fecffbffe
noncomputable def c3309tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3309trl c3309trr
noncomputable def c3309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3309tl c3309tr
noncomputable def c3309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3309t⟩
theorem c3309tll_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309tll.values = true := by
  decide +kernel
theorem c3309tlr_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309tlr.values = true := by
  decide +kernel
theorem c3309tl_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3309tll c3309tlr (by decide +kernel) c3309tll_closed c3309tlr_closed
theorem c3309trl_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309trl.values = true := by
  decide +kernel
theorem c3309trr_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309trr.values = true := by
  decide +kernel
theorem c3309tr_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3309trl c3309trr (by decide +kernel) c3309trl_closed c3309trr_closed
theorem c3309t_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3309tl c3309tr (by decide +kernel) c3309tl_closed c3309tr_closed
noncomputable def c3309 : VerifiedNonhalting4 := ⟨c3309M,
  GhostNGram.check_neverHalts c3309M c3309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3309t_closed)⟩
noncomputable def c3310M : Machine 4 := unpackMachine4 821547337
noncomputable def c3310tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x18b0c804079800058d000fbb5313167480002010000000c8040799376a2c01e6cdda8b00005a98b1c0000000060000053161803cd6026ec70f35d99bb3c
noncomputable def c3310tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf8b0e64e6b7eed48e33cd76a61f6a6b38000483000e000e64c00058643829ace0013698f3580003825be24dd99456f8b37665100000190e0a6b7eeccdc6
noncomputable def c3310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32702031245) c3310tl c3310tr
noncomputable def c3310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb336026ed4c337626ed4c5b76a6ecc00098b0c0018000), (unpackWindows 6 3 5 0x79cd6f3cd7359c0038000), c3310t⟩
theorem c3310tl_closed : every (GhostNGram.checkLocal c3310M c3310S 2) c3310tl.values = true := by
  decide +kernel
theorem c3310tr_closed : every (GhostNGram.checkLocal c3310M c3310S 2) c3310tr.values = true := by
  decide +kernel
theorem c3310t_closed : every (GhostNGram.checkLocal c3310M c3310S 2) c3310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32702031245) c3310tl c3310tr (by decide +kernel) c3310tl_closed c3310tr_closed
noncomputable def c3310 : VerifiedNonhalting4 := ⟨c3310M,
  GhostNGram.check_neverHalts c3310M c3310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3310t_closed)⟩
noncomputable def c3311M : Machine 4 := unpackMachine4 821547437
noncomputable def c3311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc133f3cfcf007c3c00c3c3030f00fc
noncomputable def c3311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfc3ef0cc33233f7cfdf0c8c3e
noncomputable def c3311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3311tl c3311tr
noncomputable def c3311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3311t⟩
theorem c3311tl_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311tl.values = true := by
  decide +kernel
theorem c3311tr_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311tr.values = true := by
  decide +kernel
theorem c3311t_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3311tl c3311tr (by decide +kernel) c3311tl_closed c3311tr_closed
noncomputable def c3311 : VerifiedNonhalting4 := ⟨c3311M,
  GhostNGram.check_neverHalts c3311M c3311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3311t_closed)⟩
noncomputable def c3312M : Machine 4 := unpackMachine4 821547457
noncomputable def c3312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf330fbc320ccbc3e30f7c010304cfc00c00fcf3f3c3d
noncomputable def c3312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3312t⟩
theorem c3312t_closed : every (GhostNGram.checkLocal c3312M c3312S 1) c3312t.values = true := by
  decide +kernel
noncomputable def c3312 : VerifiedNonhalting4 := ⟨c3312M,
  GhostNGram.check_neverHalts c3312M c3312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3312t_closed)⟩
noncomputable def c3313M : Machine 4 := unpackMachine4 821547477
noncomputable def c3313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333ccc3ef0c8332f0fbc010304cfc00c00fcf3f3c3d
noncomputable def c3313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3313t⟩
theorem c3313t_closed : every (GhostNGram.checkLocal c3313M c3313S 1) c3313t.values = true := by
  decide +kernel
noncomputable def c3313 : VerifiedNonhalting4 := ⟨c3313M,
  GhostNGram.check_neverHalts c3313M c3313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3313t_closed)⟩
noncomputable def c3314M : Machine 4 := unpackMachine4 821547537
noncomputable def c3314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f04ffcfff3c0133f3cfc00c03f003f03fc
noncomputable def c3314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcfcfefffbc330cc8c3ef3f7ffdf0cbc3e
noncomputable def c3314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3314tl c3314tr
noncomputable def c3314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3314t⟩
theorem c3314tl_closed : every (GhostNGram.checkLocal c3314M c3314S 1) c3314tl.values = true := by
  decide +kernel
theorem c3314tr_closed : every (GhostNGram.checkLocal c3314M c3314S 1) c3314tr.values = true := by
  decide +kernel
theorem c3314t_closed : every (GhostNGram.checkLocal c3314M c3314S 1) c3314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3314tl c3314tr (by decide +kernel) c3314tl_closed c3314tr_closed
noncomputable def c3314 : VerifiedNonhalting4 := ⟨c3314M,
  GhostNGram.check_neverHalts c3314M c3314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3314t_closed)⟩
noncomputable def c3315M : Machine 4 := unpackMachine4 821547557
noncomputable def c3315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff43c1f0040c1f0f43fc3ff0cfc00c00fcf3f3ffc
noncomputable def c3315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff33ffbffef0cfc3e33f8332fff7c3230fbcfe
noncomputable def c3315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3315tl c3315tr
noncomputable def c3315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3315t⟩
theorem c3315tl_closed : every (GhostNGram.checkLocal c3315M c3315S 1) c3315tl.values = true := by
  decide +kernel
theorem c3315tr_closed : every (GhostNGram.checkLocal c3315M c3315S 1) c3315tr.values = true := by
  decide +kernel
theorem c3315t_closed : every (GhostNGram.checkLocal c3315M c3315S 1) c3315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3315tl c3315tr (by decide +kernel) c3315tl_closed c3315tr_closed
noncomputable def c3315 : VerifiedNonhalting4 := ⟨c3315M,
  GhostNGram.check_neverHalts c3315M c3315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3315t_closed)⟩
noncomputable def c3316M : Machine 4 := unpackMachine4 824747217
noncomputable def c3316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333ccc3ef0c8332f0f80fd33f40c100c3c01f0f7cfd
noncomputable def c3316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3316t⟩
theorem c3316t_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316t.values = true := by
  decide +kernel
noncomputable def c3316 : VerifiedNonhalting4 := ⟨c3316M,
  GhostNGram.check_neverHalts c3316M c3316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3316t_closed)⟩
noncomputable def c3317M : Machine 4 := unpackMachine4 776755217
noncomputable def c3317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf30cc8c0ef03bc3d30cbc0100c30010307c32
noncomputable def c3317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3317t⟩
theorem c3317t_closed : every (GhostNGram.checkLocal c3317M c3317S 1) c3317t.values = true := by
  decide +kernel
noncomputable def c3317 : VerifiedNonhalting4 := ⟨c3317M,
  GhostNGram.check_neverHalts c3317M c3317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3317t_closed)⟩
noncomputable def c3318M : Machine 4 := unpackMachine4 779955217
noncomputable def c3318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cfc0efcc8c0e30cf332c0c8332c304030f0040c1f0f4f32
noncomputable def c3318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3318t⟩
theorem c3318t_closed : every (GhostNGram.checkLocal c3318M c3318S 1) c3318t.values = true := by
  decide +kernel
noncomputable def c3318 : VerifiedNonhalting4 := ⟨c3318M,
  GhostNGram.check_neverHalts c3318M c3318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3318t_closed)⟩
noncomputable def c3319M : Machine 4 := unpackMachine4 783155217
noncomputable def c3319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32f0f4332ccc80c100c0c01f0070c1
noncomputable def c3319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c0cfc3333cfc0e003b00e3038033
noncomputable def c3319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3319tl c3319tr
noncomputable def c3319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3319t⟩
theorem c3319tl_closed : every (GhostNGram.checkLocal c3319M c3319S 1) c3319tl.values = true := by
  decide +kernel
theorem c3319tr_closed : every (GhostNGram.checkLocal c3319M c3319S 1) c3319tr.values = true := by
  decide +kernel
theorem c3319t_closed : every (GhostNGram.checkLocal c3319M c3319S 1) c3319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3319tl c3319tr (by decide +kernel) c3319tl_closed c3319tr_closed
noncomputable def c3319 : VerifiedNonhalting4 := ⟨c3319M,
  GhostNGram.check_neverHalts c3319M c3319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3319t_closed)⟩
noncomputable def c3320M : Machine 4 := unpackMachine4 789555237
noncomputable def c3320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3307cc1f007f01030400c303033000c3030ccc3c0c
noncomputable def c3320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cff0ef0cff33f03830efcf43323038f0e
noncomputable def c3320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3320tl c3320tr
noncomputable def c3320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3320t⟩
theorem c3320tl_closed : every (GhostNGram.checkLocal c3320M c3320S 1) c3320tl.values = true := by
  decide +kernel
theorem c3320tr_closed : every (GhostNGram.checkLocal c3320M c3320S 1) c3320tr.values = true := by
  decide +kernel
theorem c3320t_closed : every (GhostNGram.checkLocal c3320M c3320S 1) c3320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3320tl c3320tr (by decide +kernel) c3320tl_closed c3320tr_closed
noncomputable def c3320 : VerifiedNonhalting4 := ⟨c3320M,
  GhostNGram.check_neverHalts c3320M c3320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3320t_closed)⟩
noncomputable def c3321M : Machine 4 := unpackMachine4 789555257
noncomputable def c3321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3dc007c010307c0c00c000c3030001
noncomputable def c3321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0ccc0e30cbc320ccbc0e
noncomputable def c3321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3321tl c3321tr
noncomputable def c3321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3321t⟩
theorem c3321tl_closed : every (GhostNGram.checkLocal c3321M c3321S 1) c3321tl.values = true := by
  decide +kernel
theorem c3321tr_closed : every (GhostNGram.checkLocal c3321M c3321S 1) c3321tr.values = true := by
  decide +kernel
theorem c3321t_closed : every (GhostNGram.checkLocal c3321M c3321S 1) c3321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3321tl c3321tr (by decide +kernel) c3321tl_closed c3321tr_closed
noncomputable def c3321 : VerifiedNonhalting4 := ⟨c3321M,
  GhostNGram.check_neverHalts c3321M c3321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3321t_closed)⟩
noncomputable def c3322M : Machine 4 := unpackMachine4 789555277
noncomputable def c3322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80c1c307c3d3033c0c00c000cc033c01
noncomputable def c3322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf3fcc8c0e0ccb3323ccbc0e
noncomputable def c3322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3322tl c3322tr
noncomputable def c3322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3322t⟩
theorem c3322tl_closed : every (GhostNGram.checkLocal c3322M c3322S 1) c3322tl.values = true := by
  decide +kernel
theorem c3322tr_closed : every (GhostNGram.checkLocal c3322M c3322S 1) c3322tr.values = true := by
  decide +kernel
theorem c3322t_closed : every (GhostNGram.checkLocal c3322M c3322S 1) c3322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3322tl c3322tr (by decide +kernel) c3322tl_closed c3322tr_closed
noncomputable def c3322 : VerifiedNonhalting4 := ⟨c3322M,
  GhostNGram.check_neverHalts c3322M c3322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3322t_closed)⟩
noncomputable def c3323M : Machine 4 := unpackMachine4 789555337
noncomputable def c3323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf30cc8c0ef03bc010304c0c00c000cf033c3d
noncomputable def c3323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3323t⟩
theorem c3323t_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323t.values = true := by
  decide +kernel
noncomputable def c3323 : VerifiedNonhalting4 := ⟨c3323M,
  GhostNGram.check_neverHalts c3323M c3323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3323t_closed)⟩
noncomputable def c3324M : Machine 4 := unpackMachine4 789555357
noncomputable def c3324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf7c010307c0c00c000c3030001
noncomputable def c3324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0ccc0ef0f40320ccbc0e
noncomputable def c3324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3324tl c3324tr
noncomputable def c3324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3324t⟩
theorem c3324tl_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324tl.values = true := by
  decide +kernel
theorem c3324tr_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324tr.values = true := by
  decide +kernel
theorem c3324t_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3324tl c3324tr (by decide +kernel) c3324tl_closed c3324tr_closed
noncomputable def c3324 : VerifiedNonhalting4 := ⟨c3324M,
  GhostNGram.check_neverHalts c3324M c3324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3324t_closed)⟩
noncomputable def c3325M : Machine 4 := unpackMachine4 789555377
noncomputable def c3325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf330cfc333038332003bc0ef0f7c010304c0c00c000cf030032
noncomputable def c3325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3325t⟩
theorem c3325t_closed : every (GhostNGram.checkLocal c3325M c3325S 1) c3325t.values = true := by
  decide +kernel
noncomputable def c3325 : VerifiedNonhalting4 := ⟨c3325M,
  GhostNGram.check_neverHalts c3325M c3325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3325t_closed)⟩
noncomputable def c3326M : Machine 4 := unpackMachine4 789555457
noncomputable def c3326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf33038332003bc0e0304c01f004c3c00c003cf0f3c3d
noncomputable def c3326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3326t⟩
theorem c3326t_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326t.values = true := by
  decide +kernel
noncomputable def c3326 : VerifiedNonhalting4 := ⟨c3326M,
  GhostNGram.check_neverHalts c3326M c3326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3326t_closed)⟩
noncomputable def c3327M : Machine 4 := unpackMachine4 789555477
noncomputable def c3327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf3303bc320ccbc0ef0f7c010304c3c00c003cf0f0c32
noncomputable def c3327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3327t⟩
theorem c3327t_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327t.values = true := by
  decide +kernel
noncomputable def c3327 : VerifiedNonhalting4 := ⟨c3327M,
  GhostNGram.check_neverHalts c3327M c3327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3327t_closed)⟩
noncomputable def c3328M : Machine 4 := unpackMachine4 789555497
noncomputable def c3328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cfc0e0cc8c0e30cfc010304c3c00c003cf0f3c3d
noncomputable def c3328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3328t⟩
theorem c3328t_closed : every (GhostNGram.checkLocal c3328M c3328S 1) c3328t.values = true := by
  decide +kernel
noncomputable def c3328 : VerifiedNonhalting4 := ⟨c3328M,
  GhostNGram.check_neverHalts c3328M c3328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3328t_closed)⟩
noncomputable def c3329M : Machine 4 := unpackMachine4 792755217
noncomputable def c3329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf3303bc0e30ccc3df0f40c100c3c0100f4332
noncomputable def c3329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3329t⟩
theorem c3329t_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329t.values = true := by
  decide +kernel
noncomputable def c3329 : VerifiedNonhalting4 := ⟨c3329M,
  GhostNGram.check_neverHalts c3329M c3329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3329t_closed)⟩
noncomputable def c3330M : Machine 4 := unpackMachine4 795955217
noncomputable def c3330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf3303bc0e30cc0320cc80c100c3c01f0f400e
noncomputable def c3330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3330t⟩
theorem c3330t_closed : every (GhostNGram.checkLocal c3330M c3330S 1) c3330t.values = true := by
  decide +kernel
noncomputable def c3330 : VerifiedNonhalting4 := ⟨c3330M,
  GhostNGram.check_neverHalts c3330M c3330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3330t_closed)⟩
noncomputable def c3331M : Machine 4 := unpackMachine4 2079155217
noncomputable def c3331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf4332f3040c13307c3d3c04c01f00433000c3030ccc3f01
noncomputable def c3331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcf3fccccf3003ff0e00cc30e303bc0e3c3bc33
noncomputable def c3331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3331tl c3331tr
noncomputable def c3331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3331t⟩
theorem c3331tl_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331tl.values = true := by
  decide +kernel
theorem c3331tr_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331tr.values = true := by
  decide +kernel
theorem c3331t_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3331tl c3331tr (by decide +kernel) c3331tl_closed c3331tr_closed
noncomputable def c3331 : VerifiedNonhalting4 := ⟨c3331M,
  GhostNGram.check_neverHalts c3331M c3331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3331t_closed)⟩
noncomputable def c3332M : Machine 4 := unpackMachine4 14879155217
noncomputable def c3332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3d03f7c0100c0c30f0c00c1
noncomputable def c3332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffc330cc8c0ef038cf3
noncomputable def c3332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3332tl c3332tr
noncomputable def c3332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3332t⟩
theorem c3332tl_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332tl.values = true := by
  decide +kernel
theorem c3332tr_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332tr.values = true := by
  decide +kernel
theorem c3332t_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3332tl c3332tr (by decide +kernel) c3332tl_closed c3332tr_closed
noncomputable def c3332 : VerifiedNonhalting4 := ⟨c3332M,
  GhostNGram.check_neverHalts c3332M c3332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3332t_closed)⟩
noncomputable def c3333M : Machine 4 := unpackMachine4 4645555217
noncomputable def c3333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8cfdf3f703203070c100c3c30f007c3d
noncomputable def c3333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cccf3f3cfc3e3ccbf3230f8c33
noncomputable def c3333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3333tl c3333tr
noncomputable def c3333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3333t⟩
theorem c3333tl_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333tl.values = true := by
  decide +kernel
theorem c3333tr_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333tr.values = true := by
  decide +kernel
theorem c3333t_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3333tl c3333tr (by decide +kernel) c3333tl_closed c3333tr_closed
noncomputable def c3333 : VerifiedNonhalting4 := ⟨c3333M,
  GhostNGram.check_neverHalts c3333M c3333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3333t_closed)⟩
noncomputable def c3334M : Machine 4 := unpackMachine4 14885555217
noncomputable def c3334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f0ffc3e0cc8c3ef0cfc3d33f7c0100c3c300307cfd
noncomputable def c3334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3334t⟩
theorem c3334t_closed : every (GhostNGram.checkLocal c3334M c3334S 1) c3334t.values = true := by
  decide +kernel
noncomputable def c3334 : VerifiedNonhalting4 := ⟨c3334M,
  GhostNGram.check_neverHalts c3334M c3334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3334t_closed)⟩
noncomputable def c3335M : Machine 4 := unpackMachine4 17445555217
noncomputable def c3335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc3ff0f833230fbc33f3f7c3d33f7c0100c3c300307c32
noncomputable def c3335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3335t⟩
theorem c3335t_closed : every (GhostNGram.checkLocal c3335M c3335S 1) c3335t.values = true := by
  decide +kernel
noncomputable def c3335 : VerifiedNonhalting4 := ⟨c3335M,
  GhostNGram.check_neverHalts c3335M c3335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3335t_closed)⟩
noncomputable def c3336M : Machine 4 := unpackMachine4 808755217
noncomputable def c3336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf330fbc3ef0cfc3d00c3c010304332
noncomputable def c3336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3336t⟩
theorem c3336t_closed : every (GhostNGram.checkLocal c3336M c3336S 1) c3336t.values = true := by
  decide +kernel
noncomputable def c3336 : VerifiedNonhalting4 := ⟨c3336M,
  GhostNGram.check_neverHalts c3336M c3336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3336t_closed)⟩
noncomputable def c3337M : Machine 4 := unpackMachine4 811955217
noncomputable def c3337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccc3ef0fbc33f0f7c3200c3c010304332
noncomputable def c3337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3337t⟩
theorem c3337t_closed : every (GhostNGram.checkLocal c3337M c3337S 1) c3337t.values = true := by
  decide +kernel
noncomputable def c3337 : VerifiedNonhalting4 := ⟨c3337M,
  GhostNGram.check_neverHalts c3337M c3337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3337t_closed)⟩
noncomputable def c3338M : Machine 4 := unpackMachine4 815155217
noncomputable def c3338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf330fbc3ef0cfc3d00c3c010304332
noncomputable def c3338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3338t⟩
theorem c3338t_closed : every (GhostNGram.checkLocal c3338M c3338S 1) c3338t.values = true := by
  decide +kernel
noncomputable def c3338 : VerifiedNonhalting4 := ⟨c3338M,
  GhostNGram.check_neverHalts c3338M c3338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3338t_closed)⟩
noncomputable def c3339M : Machine 4 := unpackMachine4 821555237
noncomputable def c3339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc307cccf0040c103330cc00c000cc030ccc
noncomputable def c3339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0fbc3333cff320ccb3323cc8c3e
noncomputable def c3339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3339tl c3339tr
noncomputable def c3339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3339t⟩
theorem c3339tl_closed : every (GhostNGram.checkLocal c3339M c3339S 1) c3339tl.values = true := by
  decide +kernel
theorem c3339tr_closed : every (GhostNGram.checkLocal c3339M c3339S 1) c3339tr.values = true := by
  decide +kernel
theorem c3339t_closed : every (GhostNGram.checkLocal c3339M c3339S 1) c3339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3339tl c3339tr (by decide +kernel) c3339tl_closed c3339tr_closed
noncomputable def c3339 : VerifiedNonhalting4 := ⟨c3339M,
  GhostNGram.check_neverHalts c3339M c3339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3339t_closed)⟩
noncomputable def c3340M : Machine 4 := unpackMachine4 821555257
noncomputable def c3340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f40c1c30403d3333ccc00c00ccc333c01
noncomputable def c3340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf3fcc8c3e0ccb3323ccbc3e
noncomputable def c3340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3340tl c3340tr
noncomputable def c3340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3340t⟩
theorem c3340tl_closed : every (GhostNGram.checkLocal c3340M c3340S 1) c3340tl.values = true := by
  decide +kernel
theorem c3340tr_closed : every (GhostNGram.checkLocal c3340M c3340S 1) c3340tr.values = true := by
  decide +kernel
theorem c3340t_closed : every (GhostNGram.checkLocal c3340M c3340S 1) c3340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3340tl c3340tr (by decide +kernel) c3340tl_closed c3340tr_closed
noncomputable def c3340 : VerifiedNonhalting4 := ⟨c3340M,
  GhostNGram.check_neverHalts c3340M c3340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3340t_closed)⟩
noncomputable def c3341M : Machine 4 := unpackMachine4 821555337
noncomputable def c3341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c01fc04cccfc300ccf333c0c0c3000c00c03303030f0c
noncomputable def c3341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fcfbc33fcccc3ef0fbf3df307c3d0cc8f3e
noncomputable def c3341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3341tl c3341tr
noncomputable def c3341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3341t⟩
theorem c3341tl_closed : every (GhostNGram.checkLocal c3341M c3341S 1) c3341tl.values = true := by
  decide +kernel
theorem c3341tr_closed : every (GhostNGram.checkLocal c3341M c3341S 1) c3341tr.values = true := by
  decide +kernel
theorem c3341t_closed : every (GhostNGram.checkLocal c3341M c3341S 1) c3341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3341tl c3341tr (by decide +kernel) c3341tl_closed c3341tr_closed
noncomputable def c3341 : VerifiedNonhalting4 := ⟨c3341M,
  GhostNGram.check_neverHalts c3341M c3341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3341t_closed)⟩
noncomputable def c3342M : Machine 4 := unpackMachine4 821555357
noncomputable def c3342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4f3d0307cc1f0f7c010c04ccc00c00ccf333f01
noncomputable def c3342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f0ccf33fcccf3efcf8c3e00c8332f0f8c33
noncomputable def c3342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3342tl c3342tr
noncomputable def c3342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3342t⟩
theorem c3342tl_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342tl.values = true := by
  decide +kernel
theorem c3342tr_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342tr.values = true := by
  decide +kernel
theorem c3342t_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3342tl c3342tr (by decide +kernel) c3342tl_closed c3342tr_closed
noncomputable def c3342 : VerifiedNonhalting4 := ⟨c3342M,
  GhostNGram.check_neverHalts c3342M c3342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3342t_closed)⟩
noncomputable def c3343M : Machine 4 := unpackMachine4 821555377
noncomputable def c3343tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b57800020101db785e151b56de178547ad200008040768097854000000006000005e1791c01de025e0b1b568097854
noncomputable def c3343tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x10bc8e09b56c2f0add00000190e09b5692f0add01de0001635b568004add01da4bc2b74076c2f0add
noncomputable def c3343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c3343tll c3343tlr
noncomputable def c3343trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xab6a0012efaadac2f0bb63b6a0012ef8003c2f0bb6000e4bc2ed8eda92f0bb6ab6a4bc2ed8edac2f0bb6
noncomputable def c3343trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf785db2cedade176c3ab6b785db0ceda80976c33bd6000120eada8000793000e000de4eada80976c3
noncomputable def c3343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 959384510) c3343trl c3343trr
noncomputable def c3343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027973598118) c3343tl c3343tr
noncomputable def c3343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1785c04bc2f025e000100018000), (unpackWindows 8 3 5 0xab6a76d4077b6ad01da77ac0038000), c3343t⟩
theorem c3343tll_closed : every (GhostNGram.checkLocal c3343M c3343S 2) c3343tll.values = true := by
  decide +kernel
theorem c3343tlr_closed : every (GhostNGram.checkLocal c3343M c3343S 2) c3343tlr.values = true := by
  decide +kernel
theorem c3343tl_closed : every (GhostNGram.checkLocal c3343M c3343S 2) c3343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c3343tll c3343tlr (by decide +kernel) c3343tll_closed c3343tlr_closed
theorem c3343trl_closed : every (GhostNGram.checkLocal c3343M c3343S 2) c3343trl.values = true := by
  decide +kernel
theorem c3343trr_closed : every (GhostNGram.checkLocal c3343M c3343S 2) c3343trr.values = true := by
  decide +kernel
theorem c3343tr_closed : every (GhostNGram.checkLocal c3343M c3343S 2) c3343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 959384510) c3343trl c3343trr (by decide +kernel) c3343trl_closed c3343trr_closed
theorem c3343t_closed : every (GhostNGram.checkLocal c3343M c3343S 2) c3343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027973598118) c3343tl c3343tr (by decide +kernel) c3343tl_closed c3343tr_closed
noncomputable def c3343 : VerifiedNonhalting4 := ⟨c3343M,
  GhostNGram.check_neverHalts c3343M c3343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3343t_closed)⟩
noncomputable def c3344M : Machine 4 := unpackMachine4 821555457
noncomputable def c3344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333ccc3ef0f4332f0fbc010304cfc00c00fcf3f0c3d
noncomputable def c3344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3344t⟩
theorem c3344t_closed : every (GhostNGram.checkLocal c3344M c3344S 1) c3344t.values = true := by
  decide +kernel
noncomputable def c3344 : VerifiedNonhalting4 := ⟨c3344M,
  GhostNGram.check_neverHalts c3344M c3344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3344t_closed)⟩
noncomputable def c3345M : Machine 4 := unpackMachine4 821555477
noncomputable def c3345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf30cc8c3ef0fbc010304cfc00c00fcf3f3c3d
noncomputable def c3345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3345t⟩
theorem c3345t_closed : every (GhostNGram.checkLocal c3345M c3345S 1) c3345t.values = true := by
  decide +kernel
noncomputable def c3345 : VerifiedNonhalting4 := ⟨c3345M,
  GhostNGram.check_neverHalts c3345M c3345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3345t_closed)⟩
noncomputable def c3346M : Machine 4 := unpackMachine4 14904755217
noncomputable def c3346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33ccc3ff0f833230fbc3333f7c3d03f7c0100c3c300307cfd
noncomputable def c3346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3346t⟩
theorem c3346t_closed : every (GhostNGram.checkLocal c3346M c3346S 1) c3346t.values = true := by
  decide +kernel
noncomputable def c3346 : VerifiedNonhalting4 := ⟨c3346M,
  GhostNGram.check_neverHalts c3346M c3346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3346t_closed)⟩
noncomputable def c3347M : Machine 4 := unpackMachine4 770371237
noncomputable def c3347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccf320ccb332fcc80c1c304ccc00c300cf333c3d
noncomputable def c3347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3347t⟩
theorem c3347t_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347t.values = true := by
  decide +kernel
noncomputable def c3347 : VerifiedNonhalting4 := ⟨c3347M,
  GhostNGram.check_neverHalts c3347M c3347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3347t_closed)⟩
noncomputable def c3348M : Machine 4 := unpackMachine4 770371257
noncomputable def c3348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3f300c10f04ff000c0cf00fc0ccc
noncomputable def c3348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc33233cf3fdc3f7cfd0ff7ffd
noncomputable def c3348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3348tl c3348tr
noncomputable def c3348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3348t⟩
theorem c3348tl_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tl.values = true := by
  decide +kernel
theorem c3348tr_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tr.values = true := by
  decide +kernel
theorem c3348t_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3348tl c3348tr (by decide +kernel) c3348tl_closed c3348tr_closed
noncomputable def c3348 : VerifiedNonhalting4 := ⟨c3348M,
  GhostNGram.check_neverHalts c3348M c3348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3348t_closed)⟩
noncomputable def c3349M : Machine 4 := unpackMachine4 773571277
noncomputable def c3349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cff32ccc8f32c03b0c1f0f7ccc00c0ccc0304332
noncomputable def c3349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3349t⟩
theorem c3349t_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349t.values = true := by
  decide +kernel
noncomputable def c3349 : VerifiedNonhalting4 := ⟨c3349M,
  GhostNGram.check_neverHalts c3349M c3349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3349t_closed)⟩
noncomputable def c3350M : Machine 4 := unpackMachine4 779971277
noncomputable def c3350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c307c3d00cbc0100c0cccf3300c1
noncomputable def c3350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f038c3333cf00eccc8f32fcc8c0e
noncomputable def c3350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3350tl c3350tr
noncomputable def c3350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3350t⟩
theorem c3350tl_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350tl.values = true := by
  decide +kernel
theorem c3350tr_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350tr.values = true := by
  decide +kernel
theorem c3350t_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3350tl c3350tr (by decide +kernel) c3350tl_closed c3350tr_closed
noncomputable def c3350 : VerifiedNonhalting4 := ⟨c3350M,
  GhostNGram.check_neverHalts c3350M c3350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3350t_closed)⟩
noncomputable def c3351M : Machine 4 := unpackMachine4 783171277
noncomputable def c3351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc03333cc00e3ccbf32c038332c307c3d30040303333ccc0307332
noncomputable def c3351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3351t⟩
theorem c3351t_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351t.values = true := by
  decide +kernel
noncomputable def c3351 : VerifiedNonhalting4 := ⟨c3351M,
  GhostNGram.check_neverHalts c3351M c3351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3351t_closed)⟩
noncomputable def c3352M : Machine 4 := unpackMachine4 789571277
noncomputable def c3352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf40c10f07c3d0fc0ccc00c0c303cc0fcc
noncomputable def c3352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3c33b3ce33cf00ef3f7ffd0ccb30e
noncomputable def c3352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3352tl c3352tr
noncomputable def c3352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3352t⟩
theorem c3352tl_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352tl.values = true := by
  decide +kernel
theorem c3352tr_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352tr.values = true := by
  decide +kernel
theorem c3352t_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3352tl c3352tr (by decide +kernel) c3352tl_closed c3352tr_closed
noncomputable def c3352 : VerifiedNonhalting4 := ⟨c3352M,
  GhostNGram.check_neverHalts c3352M c3352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3352t_closed)⟩
noncomputable def c3353M : Machine 4 := unpackMachine4 805571277
noncomputable def c3353tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccc0f30c0c3fc3ff03333cf00fc3c3000c0c3033c33f0
noncomputable def c3353tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd3f07fc1f0f70c10f07c013f33fcc03073c1
noncomputable def c3353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c3353tll c3353tlr
noncomputable def c3353trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0fbf32ccc8f32c0fbffdc0cb3fdf3f43fd3ff4332
noncomputable def c3353trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff330cccf3f3cf0fe0ffbf3eccf8f3e03fb3fe
noncomputable def c3353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c3353trl c3353trr
noncomputable def c3353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3353tl c3353tr
noncomputable def c3353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3353t⟩
theorem c3353tll_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353tll.values = true := by
  decide +kernel
theorem c3353tlr_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353tlr.values = true := by
  decide +kernel
theorem c3353tl_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c3353tll c3353tlr (by decide +kernel) c3353tll_closed c3353tlr_closed
theorem c3353trl_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353trl.values = true := by
  decide +kernel
theorem c3353trr_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353trr.values = true := by
  decide +kernel
theorem c3353tr_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c3353trl c3353trr (by decide +kernel) c3353trl_closed c3353trr_closed
theorem c3353t_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3353tl c3353tr (by decide +kernel) c3353tl_closed c3353tr_closed
noncomputable def c3353 : VerifiedNonhalting4 := ⟨c3353M,
  GhostNGram.check_neverHalts c3353M c3353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3353t_closed)⟩
noncomputable def c3354M : Machine 4 := unpackMachine4 811971277
noncomputable def c3354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c307c3d30cbc0100c0cccf3300c1
noncomputable def c3354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0fbc3333cf03eccc8f32fcc8c3e
noncomputable def c3354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3354tl c3354tr
noncomputable def c3354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3354t⟩
theorem c3354tl_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354tl.values = true := by
  decide +kernel
theorem c3354tr_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354tr.values = true := by
  decide +kernel
theorem c3354t_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3354tl c3354tr (by decide +kernel) c3354tl_closed c3354tr_closed
noncomputable def c3354 : VerifiedNonhalting4 := ⟨c3354M,
  GhostNGram.check_neverHalts c3354M c3354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3354t_closed)⟩
noncomputable def c3355M : Machine 4 := unpackMachine4 815171277
noncomputable def c3355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332c307c3d0ccbc0100c0cccf3300c1
noncomputable def c3355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc3efccb03e30f8c33
noncomputable def c3355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3355tl c3355tr
noncomputable def c3355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3355t⟩
theorem c3355tl_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355tl.values = true := by
  decide +kernel
theorem c3355tr_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355tr.values = true := by
  decide +kernel
theorem c3355t_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3355tl c3355tr (by decide +kernel) c3355tl_closed c3355tr_closed
noncomputable def c3355 : VerifiedNonhalting4 := ⟨c3355M,
  GhostNGram.check_neverHalts c3355M c3355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3355t_closed)⟩
noncomputable def c3356M : Machine 4 := unpackMachine4 831171277
noncomputable def c3356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccb03e03040303333c3d
noncomputable def c3356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3356t⟩
theorem c3356t_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356t.values = true := by
  decide +kernel
noncomputable def c3356 : VerifiedNonhalting4 := ⟨c3356M,
  GhostNGram.check_neverHalts c3356M c3356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3356t_closed)⟩
noncomputable def c3357M : Machine 4 := unpackMachine4 2050371297
noncomputable def c3357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3c03ff32ccc8f3233cf0c1f0f7ccc00c0ccc0304332
noncomputable def c3357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3357t⟩
theorem c3357t_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357t.values = true := by
  decide +kernel
noncomputable def c3357 : VerifiedNonhalting4 := ⟨c3357M,
  GhostNGram.check_neverHalts c3357M c3357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3357t_closed)⟩
noncomputable def c3358M : Machine 4 := unpackMachine4 8450371297
noncomputable def c3358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf40c10f07c3d0fc0ccc00c0c303cc0fcc
noncomputable def c3358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33ccf3f3f7ffd0cc8ff3
noncomputable def c3358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3358tl c3358tr
noncomputable def c3358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3358t⟩
theorem c3358tl_closed : every (GhostNGram.checkLocal c3358M c3358S 1) c3358tl.values = true := by
  decide +kernel
theorem c3358tr_closed : every (GhostNGram.checkLocal c3358M c3358S 1) c3358tr.values = true := by
  decide +kernel
theorem c3358t_closed : every (GhostNGram.checkLocal c3358M c3358S 1) c3358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3358tl c3358tr (by decide +kernel) c3358tl_closed c3358tr_closed
noncomputable def c3358 : VerifiedNonhalting4 := ⟨c3358M,
  GhostNGram.check_neverHalts c3358M c3358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3358t_closed)⟩
noncomputable def c3359M : Machine 4 := unpackMachine4 14850371297
noncomputable def c3359tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2705e5b96c03da796e5b0170580796c09c1601e5b01705e5b96c0000196d46000038009b3c0000000060170580001803da60000600003b6a9b3c
noncomputable def c3359tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc8067058f2d8645c16dcb6192705b72d8645c16000e19270580038643da6dcb615000380796d8000f96e5b617058f2d864
noncomputable def c3359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1059128006740) c3359tll c3359tlr
noncomputable def c3359trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7b0003ccd01ecdcb7336d380f2dcad82e0dcb72b6d38372dcad0000dcb6a760b80003cad01de0001234077e5b548d00003cb6a760b80f2dcad
noncomputable def c3359trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb4e196e56de0b800795b7b4e001e56de0b865b95b7000eda8de4c07b00009a700015190e0a0b8000058f000e000de4c07b65b59a7
noncomputable def c3359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c3359trl c3359trr
noncomputable def c3359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57291265) c3359tl c3359tr
noncomputable def c3359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcb7201e72dab72d1e5ada8c0018000), (unpackWindows 8 3 5 0x1ec7b4ed3841709c16b82c0038000), c3359t⟩
theorem c3359tll_closed : every (GhostNGram.checkLocal c3359M c3359S 2) c3359tll.values = true := by
  decide +kernel
theorem c3359tlr_closed : every (GhostNGram.checkLocal c3359M c3359S 2) c3359tlr.values = true := by
  decide +kernel
theorem c3359tl_closed : every (GhostNGram.checkLocal c3359M c3359S 2) c3359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1059128006740) c3359tll c3359tlr (by decide +kernel) c3359tll_closed c3359tlr_closed
theorem c3359trl_closed : every (GhostNGram.checkLocal c3359M c3359S 2) c3359trl.values = true := by
  decide +kernel
theorem c3359trr_closed : every (GhostNGram.checkLocal c3359M c3359S 2) c3359trr.values = true := by
  decide +kernel
theorem c3359tr_closed : every (GhostNGram.checkLocal c3359M c3359S 2) c3359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c3359trl c3359trr (by decide +kernel) c3359trl_closed c3359trr_closed
theorem c3359t_closed : every (GhostNGram.checkLocal c3359M c3359S 2) c3359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57291265) c3359tl c3359tr (by decide +kernel) c3359tl_closed c3359tr_closed
noncomputable def c3359 : VerifiedNonhalting4 := ⟨c3359M,
  GhostNGram.check_neverHalts c3359M c3359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3359t_closed)⟩
noncomputable def c3360M : Machine 4 := unpackMachine4 21250371297
noncomputable def c3360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d3f300c10f04ff000c0cf00fc0ccc
noncomputable def c3360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fccf30ff7ffd0cc8ff3
noncomputable def c3360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3360tl c3360tr
noncomputable def c3360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3360t⟩
theorem c3360tl_closed : every (GhostNGram.checkLocal c3360M c3360S 1) c3360tl.values = true := by
  decide +kernel
theorem c3360tr_closed : every (GhostNGram.checkLocal c3360M c3360S 1) c3360tr.values = true := by
  decide +kernel
theorem c3360t_closed : every (GhostNGram.checkLocal c3360M c3360S 1) c3360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3360tl c3360tr (by decide +kernel) c3360tl_closed c3360tr_closed
noncomputable def c3360 : VerifiedNonhalting4 := ⟨c3360M,
  GhostNGram.check_neverHalts c3360M c3360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3360t_closed)⟩
noncomputable def c3361M : Machine 4 := unpackMachine4 25090371297
noncomputable def c3361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303f0cc8cf303040303333c3d
noncomputable def c3361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3361t⟩
theorem c3361t_closed : every (GhostNGram.checkLocal c3361M c3361S 1) c3361t.values = true := by
  decide +kernel
noncomputable def c3361 : VerifiedNonhalting4 := ⟨c3361M,
  GhostNGram.check_neverHalts c3361M c3361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3361t_closed)⟩
noncomputable def c3362M : Machine 4 := unpackMachine4 770371337
noncomputable def c3362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cff3d0cc80c100c030c3333c3d
noncomputable def c3362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3362t⟩
theorem c3362t_closed : every (GhostNGram.checkLocal c3362M c3362S 1) c3362t.values = true := by
  decide +kernel
noncomputable def c3362 : VerifiedNonhalting4 := ⟨c3362M,
  GhostNGram.check_neverHalts c3362M c3362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3362t_closed)⟩
noncomputable def c3363M : Machine 4 := unpackMachine4 770371357
noncomputable def c3363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3fff7f3df3f4332f0f40c10f04ccc00c00f03f3033d
noncomputable def c3363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3363t⟩
theorem c3363t_closed : every (GhostNGram.checkLocal c3363M c3363S 1) c3363t.values = true := by
  decide +kernel
noncomputable def c3363 : VerifiedNonhalting4 := ⟨c3363M,
  GhostNGram.check_neverHalts c3363M c3363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3363t_closed)⟩
noncomputable def c3364M : Machine 4 := unpackMachine4 799171377
noncomputable def c3364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf30cc800e0c380c1f0f4c0100c0ccc3c07f3d
noncomputable def c3364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3364t⟩
theorem c3364t_closed : every (GhostNGram.checkLocal c3364M c3364S 1) c3364t.values = true := by
  decide +kernel
noncomputable def c3364 : VerifiedNonhalting4 := ⟨c3364M,
  GhostNGram.check_neverHalts c3364M c3364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3364t_closed)⟩
noncomputable def c3365M : Machine 4 := unpackMachine4 831171377
noncomputable def c3365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cccf3fcf43320cf8c3df0f4ccc00c00cc0304f3d
noncomputable def c3365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3365t⟩
theorem c3365t_closed : every (GhostNGram.checkLocal c3365M c3365S 1) c3365t.values = true := by
  decide +kernel
noncomputable def c3365 : VerifiedNonhalting4 := ⟨c3365M,
  GhostNGram.check_neverHalts c3365M c3365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3365t_closed)⟩
noncomputable def c3366M : Machine 4 := unpackMachine4 2050371397
noncomputable def c3366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc30f0ccbcfdfff4cf30f04fcc03043f000c00f03333c3d
noncomputable def c3366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3366t⟩
theorem c3366t_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366t.values = true := by
  decide +kernel
noncomputable def c3366 : VerifiedNonhalting4 := ⟨c3366M,
  GhostNGram.check_neverHalts c3366M c3366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3366t_closed)⟩
noncomputable def c3367M : Machine 4 := unpackMachine4 3330371397
noncomputable def c3367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f0cc8cf303040303333c3d
noncomputable def c3367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3367t⟩
theorem c3367t_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367t.values = true := by
  decide +kernel
noncomputable def c3367 : VerifiedNonhalting4 := ⟨c3367M,
  GhostNGram.check_neverHalts c3367M c3367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3367t_closed)⟩
noncomputable def c3368M : Machine 4 := unpackMachine4 8450371397
noncomputable def c3368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c33233cfc3d00c0ccc0307f3d
noncomputable def c3368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3368t⟩
theorem c3368t_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368t.values = true := by
  decide +kernel
noncomputable def c3368 : VerifiedNonhalting4 := ⟨c3368M,
  GhostNGram.check_neverHalts c3368M c3368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3368t_closed)⟩
noncomputable def c3369M : Machine 4 := unpackMachine4 14850371397
noncomputable def c3369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfccf33fcfffdf3f43fd0cc83c13f300c13fc003033c03f03333c3d
noncomputable def c3369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3369t⟩
theorem c3369t_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369t.values = true := by
  decide +kernel
noncomputable def c3369 : VerifiedNonhalting4 := ⟨c3369M,
  GhostNGram.check_neverHalts c3369M c3369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3369t_closed)⟩
noncomputable def c3370M : Machine 4 := unpackMachine4 18690371397
noncomputable def c3370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33f0cc8cf303040303333c3d
noncomputable def c3370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3370t⟩
theorem c3370t_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370t.values = true := by
  decide +kernel
noncomputable def c3370 : VerifiedNonhalting4 := ⟨c3370M,
  GhostNGram.check_neverHalts c3370M c3370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3370t_closed)⟩
noncomputable def c3371M : Machine 4 := unpackMachine4 21250371397
noncomputable def c3371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc33f0ccbcfdfff4cf3f0f40c10f04ccc00c00f03f33f3d
noncomputable def c3371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3371t⟩
theorem c3371t_closed : every (GhostNGram.checkLocal c3371M c3371S 1) c3371t.values = true := by
  decide +kernel
noncomputable def c3371 : VerifiedNonhalting4 := ⟨c3371M,
  GhostNGram.check_neverHalts c3371M c3371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3371t_closed)⟩
noncomputable def c3372M : Machine 4 := unpackMachine4 22530371397
noncomputable def c3372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc33233cfc3d00c0ccc0307f3d
noncomputable def c3372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3372t⟩
theorem c3372t_closed : every (GhostNGram.checkLocal c3372M c3372S 1) c3372t.values = true := by
  decide +kernel
noncomputable def c3372 : VerifiedNonhalting4 := ⟨c3372M,
  GhostNGram.check_neverHalts c3372M c3372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3372t_closed)⟩
noncomputable def c3373M : Machine 4 := unpackMachine4 770371437
noncomputable def c3373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc8cf333f40c1f0f7cfd3ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c3373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3373t⟩
theorem c3373t_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373t.values = true := by
  decide +kernel
noncomputable def c3373 : VerifiedNonhalting4 := ⟨c3373M,
  GhostNGram.check_neverHalts c3373M c3373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3373t_closed)⟩
noncomputable def c3374M : Machine 4 := unpackMachine4 770371457
noncomputable def c3374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xcc8cf3030403033f3c3d
noncomputable def c3374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3374t⟩
theorem c3374t_closed : every (GhostNGram.checkLocal c3374M c3374S 1) c3374t.values = true := by
  decide +kernel
noncomputable def c3374 : VerifiedNonhalting4 := ⟨c3374M,
  GhostNGram.check_neverHalts c3374M c3374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3374t_closed)⟩
noncomputable def c3375M : Machine 4 := unpackMachine4 773571477
noncomputable def c3375tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfccff303cc3f0cfcc3c03f000c303003c33f0
noncomputable def c3375tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1c304cc1fff3c010307cc1
noncomputable def c3375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3375tll c3375tlr
noncomputable def c3375trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc3bf32303bc0e0ccb332f3f7ffd30c8f32
noncomputable def c3375trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff33f3bfcefc38ccef33bc33
noncomputable def c3375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3375trl c3375trr
noncomputable def c3375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3375tl c3375tr
noncomputable def c3375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3375t⟩
theorem c3375tll_closed : every (GhostNGram.checkLocal c3375M c3375S 1) c3375tll.values = true := by
  decide +kernel
theorem c3375tlr_closed : every (GhostNGram.checkLocal c3375M c3375S 1) c3375tlr.values = true := by
  decide +kernel
theorem c3375tl_closed : every (GhostNGram.checkLocal c3375M c3375S 1) c3375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3375tll c3375tlr (by decide +kernel) c3375tll_closed c3375tlr_closed
theorem c3375trl_closed : every (GhostNGram.checkLocal c3375M c3375S 1) c3375trl.values = true := by
  decide +kernel
theorem c3375trr_closed : every (GhostNGram.checkLocal c3375M c3375S 1) c3375trr.values = true := by
  decide +kernel
theorem c3375tr_closed : every (GhostNGram.checkLocal c3375M c3375S 1) c3375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3375trl c3375trr (by decide +kernel) c3375trl_closed c3375trr_closed
theorem c3375t_closed : every (GhostNGram.checkLocal c3375M c3375S 1) c3375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3375tl c3375tr (by decide +kernel) c3375tl_closed c3375tr_closed
noncomputable def c3375 : VerifiedNonhalting4 := ⟨c3375M,
  GhostNGram.check_neverHalts c3375M c3375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3375t_closed)⟩
noncomputable def c3376M : Machine 4 := unpackMachine4 779971477
noncomputable def c3376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb0c1f0f7c0100c0cfcf3f00c1
noncomputable def c3376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccc0eccc8f32fccbc0e
noncomputable def c3376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3376tl c3376tr
noncomputable def c3376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3376t⟩
theorem c3376tl_closed : every (GhostNGram.checkLocal c3376M c3376S 1) c3376tl.values = true := by
  decide +kernel
theorem c3376tr_closed : every (GhostNGram.checkLocal c3376M c3376S 1) c3376tr.values = true := by
  decide +kernel
theorem c3376t_closed : every (GhostNGram.checkLocal c3376M c3376S 1) c3376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3376tl c3376tr (by decide +kernel) c3376tl_closed c3376tr_closed
noncomputable def c3376 : VerifiedNonhalting4 := ⟨c3376M,
  GhostNGram.check_neverHalts c3376M c3376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3376t_closed)⟩
noncomputable def c3377M : Machine 4 := unpackMachine4 783171477
noncomputable def c3377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332c307c3d0cc8c0100c0cfcf3f00c1
noncomputable def c3377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf03333cfc0efcc800ec038033
noncomputable def c3377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3377tl c3377tr
noncomputable def c3377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3377t⟩
theorem c3377tl_closed : every (GhostNGram.checkLocal c3377M c3377S 1) c3377tl.values = true := by
  decide +kernel
theorem c3377tr_closed : every (GhostNGram.checkLocal c3377M c3377S 1) c3377tr.values = true := by
  decide +kernel
theorem c3377t_closed : every (GhostNGram.checkLocal c3377M c3377S 1) c3377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3377tl c3377tr (by decide +kernel) c3377tl_closed c3377tr_closed
noncomputable def c3377 : VerifiedNonhalting4 := ⟨c3377M,
  GhostNGram.check_neverHalts c3377M c3377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3377t_closed)⟩
noncomputable def c3378M : Machine 4 := unpackMachine4 789571477
noncomputable def c3378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cfc0ef0cc33230cbc3230380c1f3f3c01f0f003000f0c3c33f3c3d
noncomputable def c3378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3378t⟩
theorem c3378t_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378t.values = true := by
  decide +kernel
noncomputable def c3378 : VerifiedNonhalting4 := ⟨c3378M,
  GhostNGram.check_neverHalts c3378M c3378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3378t_closed)⟩
noncomputable def c3379M : Machine 4 := unpackMachine4 805571477
noncomputable def c3379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304ffcfff3c0133f3cfc00c3c30f0f03fc
noncomputable def c3379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cccfef3fbc330cc8c3e33f7cfdf0cbc3e
noncomputable def c3379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3379tl c3379tr
noncomputable def c3379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3379t⟩
theorem c3379tl_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tl.values = true := by
  decide +kernel
theorem c3379tr_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tr.values = true := by
  decide +kernel
theorem c3379t_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3379tl c3379tr (by decide +kernel) c3379tl_closed c3379tr_closed
noncomputable def c3379 : VerifiedNonhalting4 := ⟨c3379M,
  GhostNGram.check_neverHalts c3379M c3379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3379t_closed)⟩
noncomputable def c3380M : Machine 4 := unpackMachine4 811971477
noncomputable def c3380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf30cc8c3ef0f80c1f0f7cfc00c0cfcf007c32
noncomputable def c3380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3380t⟩
theorem c3380t_closed : every (GhostNGram.checkLocal c3380M c3380S 1) c3380t.values = true := by
  decide +kernel
noncomputable def c3380 : VerifiedNonhalting4 := ⟨c3380M,
  GhostNGram.check_neverHalts c3380M c3380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3380t_closed)⟩
noncomputable def c3381M : Machine 4 := unpackMachine4 815171477
noncomputable def c3381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333cc33230fbc3ef0040c100c0cfcf3f3c3d
noncomputable def c3381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3381t⟩
theorem c3381t_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381t.values = true := by
  decide +kernel
noncomputable def c3381 : VerifiedNonhalting4 := ⟨c3381M,
  GhostNGram.check_neverHalts c3381M c3381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3381t_closed)⟩
noncomputable def c3382M : Machine 4 := unpackMachine4 9730371497
noncomputable def c3382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d3cf43c100f4c3d33f0ffc00c00f003f00c1
noncomputable def c3382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0f33ccff3f3f7ffd0cc8c0f
noncomputable def c3382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3382tl c3382tr
noncomputable def c3382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3382t⟩
theorem c3382tl_closed : every (GhostNGram.checkLocal c3382M c3382S 1) c3382tl.values = true := by
  decide +kernel
theorem c3382tr_closed : every (GhostNGram.checkLocal c3382M c3382S 1) c3382tr.values = true := by
  decide +kernel
theorem c3382t_closed : every (GhostNGram.checkLocal c3382M c3382S 1) c3382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3382tl c3382tr (by decide +kernel) c3382tl_closed c3382tr_closed
noncomputable def c3382 : VerifiedNonhalting4 := ⟨c3382M,
  GhostNGram.check_neverHalts c3382M c3382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3382t_closed)⟩
noncomputable def c3383M : Machine 4 := unpackMachine4 21250371497
noncomputable def c3383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0cc8cf3030403033f3c3d
noncomputable def c3383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3383t⟩
theorem c3383t_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383t.values = true := by
  decide +kernel
noncomputable def c3383 : VerifiedNonhalting4 := ⟨c3383M,
  GhostNGram.check_neverHalts c3383M c3383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3383t_closed)⟩
noncomputable def c3384M : Machine 4 := unpackMachine4 22530371497
noncomputable def c3384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f43c1f0f4cfd0ff0ffc00c03f033f00c1
noncomputable def c3384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff33ccff33ff7ffd0ccbc3f
noncomputable def c3384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3384tl c3384tr
noncomputable def c3384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3384t⟩
theorem c3384tl_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384tl.values = true := by
  decide +kernel
theorem c3384tr_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384tr.values = true := by
  decide +kernel
theorem c3384t_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3384tl c3384tr (by decide +kernel) c3384tl_closed c3384tr_closed
noncomputable def c3384 : VerifiedNonhalting4 := ⟨c3384M,
  GhostNGram.check_neverHalts c3384M c3384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3384t_closed)⟩
noncomputable def c3385M : Machine 4 := unpackMachine4 25090371497
noncomputable def c3385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff4cfdf3f4ffd3ff00c100c0cfc0ff3c3d
noncomputable def c3385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f33cc3f33fcccff
noncomputable def c3385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3385tl c3385tr
noncomputable def c3385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3385t⟩
theorem c3385tl_closed : every (GhostNGram.checkLocal c3385M c3385S 1) c3385tl.values = true := by
  decide +kernel
theorem c3385tr_closed : every (GhostNGram.checkLocal c3385M c3385S 1) c3385tr.values = true := by
  decide +kernel
theorem c3385t_closed : every (GhostNGram.checkLocal c3385M c3385S 1) c3385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3385tl c3385tr (by decide +kernel) c3385tl_closed c3385tr_closed
noncomputable def c3385 : VerifiedNonhalting4 := ⟨c3385M,
  GhostNGram.check_neverHalts c3385M c3385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3385t_closed)⟩
noncomputable def c3386M : Machine 4 := unpackMachine4 770371537
noncomputable def c3386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfffdf0f7cfd0cc8ffc0304cfc00c03f00ff03c1
noncomputable def c3386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3386t⟩
theorem c3386t_closed : every (GhostNGram.checkLocal c3386M c3386S 1) c3386t.values = true := by
  decide +kernel
noncomputable def c3386 : VerifiedNonhalting4 := ⟨c3386M,
  GhostNGram.check_neverHalts c3386M c3386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3386t_closed)⟩
noncomputable def c3387M : Machine 4 := unpackMachine4 770371557
noncomputable def c3387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfffdf3f43fd0cc80c10f04cfc00c03f03ff3c3d
noncomputable def c3387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3387t⟩
theorem c3387t_closed : every (GhostNGram.checkLocal c3387M c3387S 1) c3387t.values = true := by
  decide +kernel
noncomputable def c3387 : VerifiedNonhalting4 := ⟨c3387M,
  GhostNGram.check_neverHalts c3387M c3387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3387t_closed)⟩
noncomputable def c3388M : Machine 4 := unpackMachine4 776771577
noncomputable def c3388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30f38cf3fff7cfd0ff4332f0f40c10f04cfc00c03f03ff00fd
noncomputable def c3388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3388t⟩
theorem c3388t_closed : every (GhostNGram.checkLocal c3388M c3388S 1) c3388t.values = true := by
  decide +kernel
noncomputable def c3388 : VerifiedNonhalting4 := ⟨c3388M,
  GhostNGram.check_neverHalts c3388M c3388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3388t_closed)⟩
noncomputable def c3389M : Machine 4 := unpackMachine4 779971577
noncomputable def c3389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3200cb0320cc80c1c307cfc00c0cfcf007c3d
noncomputable def c3389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33f3bfce30cf0ce0f3bc0e0038c0e033b3ce
noncomputable def c3389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3389tl c3389tr
noncomputable def c3389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3389t⟩
theorem c3389tl_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389tl.values = true := by
  decide +kernel
theorem c3389tr_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389tr.values = true := by
  decide +kernel
theorem c3389t_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3389tl c3389tr (by decide +kernel) c3389tl_closed c3389tr_closed
noncomputable def c3389 : VerifiedNonhalting4 := ⟨c3389M,
  GhostNGram.check_neverHalts c3389M c3389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3389t_closed)⟩
noncomputable def c3390M : Machine 4 := unpackMachine4 789571577
noncomputable def c3390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcc332f3f7ffd0f380c1f0f4cfc00c03303ff3f3d
noncomputable def c3390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3390t⟩
theorem c3390t_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390t.values = true := by
  decide +kernel
noncomputable def c3390 : VerifiedNonhalting4 := ⟨c3390M,
  GhostNGram.check_neverHalts c3390M c3390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3390t_closed)⟩
noncomputable def c3391M : Machine 4 := unpackMachine4 792771577
noncomputable def c3391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0403d0307cc10f07c010c04cfc00c00f03ff3f01
noncomputable def c3391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30f38c333ccc332303bffdfcf7cfd00c8f0e
noncomputable def c3391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3391tl c3391tr
noncomputable def c3391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3391t⟩
theorem c3391tl_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391tl.values = true := by
  decide +kernel
theorem c3391tr_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391tr.values = true := by
  decide +kernel
theorem c3391t_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3391tl c3391tr (by decide +kernel) c3391tl_closed c3391tr_closed
noncomputable def c3391 : VerifiedNonhalting4 := ⟨c3391M,
  GhostNGram.check_neverHalts c3391M c3391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3391t_closed)⟩
noncomputable def c3392M : Machine 4 := unpackMachine4 795971577
noncomputable def c3392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcfffd0cc83ce0307c3d00c0cfc3ff3cfd
noncomputable def c3392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3392t⟩
theorem c3392t_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392t.values = true := by
  decide +kernel
noncomputable def c3392 : VerifiedNonhalting4 := ⟨c3392M,
  GhostNGram.check_neverHalts c3392M c3392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3392t_closed)⟩
noncomputable def c3393M : Machine 4 := unpackMachine4 799171577
noncomputable def c3393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf4cc13f07c3d3004f0100c0cfc3ff00c1
noncomputable def c3393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff300cc33333cc30efff433200383ce
noncomputable def c3393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3393tl c3393tr
noncomputable def c3393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3393t⟩
theorem c3393tl_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393tl.values = true := by
  decide +kernel
theorem c3393tr_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393tr.values = true := by
  decide +kernel
theorem c3393t_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3393tl c3393tr (by decide +kernel) c3393tl_closed c3393tr_closed
noncomputable def c3393 : VerifiedNonhalting4 := ⟨c3393M,
  GhostNGram.check_neverHalts c3393M c3393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3393t_closed)⟩
noncomputable def c3394M : Machine 4 := unpackMachine4 805571577
noncomputable def c3394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc83fe030403033f3c3d
noncomputable def c3394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3394t⟩
theorem c3394t_closed : every (GhostNGram.checkLocal c3394M c3394S 1) c3394t.values = true := by
  decide +kernel
noncomputable def c3394 : VerifiedNonhalting4 := ⟨c3394M,
  GhostNGram.check_neverHalts c3394M c3394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3394t_closed)⟩
noncomputable def c3395M : Machine 4 := unpackMachine4 811971577
noncomputable def c3395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccbc3df0cbc0100c0cfcf3f00c1
noncomputable def c3395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfffef0cc3fef0f8cfef3f8ffe
noncomputable def c3395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3395tl c3395tr
noncomputable def c3395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3395t⟩
theorem c3395tl_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395tl.values = true := by
  decide +kernel
theorem c3395tr_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395tr.values = true := by
  decide +kernel
theorem c3395t_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3395tl c3395tr (by decide +kernel) c3395tl_closed c3395tr_closed
noncomputable def c3395 : VerifiedNonhalting4 := ⟨c3395M,
  GhostNGram.check_neverHalts c3395M c3395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3395t_closed)⟩
noncomputable def c3396M : Machine 4 := unpackMachine4 821571577
noncomputable def c3396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcc332f3f7ffd0ff80c10f04cfc00c03f03ff3c3d
noncomputable def c3396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3396t⟩
theorem c3396t_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396t.values = true := by
  decide +kernel
noncomputable def c3396 : VerifiedNonhalting4 := ⟨c3396M,
  GhostNGram.check_neverHalts c3396M c3396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3396t_closed)⟩
noncomputable def c3397M : Machine 4 := unpackMachine4 824771577
noncomputable def c3397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3fff43320ff83c1f0f4ffc00c0cfc0307cfd
noncomputable def c3397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3397t⟩
theorem c3397t_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397t.values = true := by
  decide +kernel
noncomputable def c3397 : VerifiedNonhalting4 := ⟨c3397M,
  GhostNGram.check_neverHalts c3397M c3397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3397t_closed)⟩
noncomputable def c3398M : Machine 4 := unpackMachine4 2050371597
noncomputable def c3398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3f33fcc3323ff7ffd33cccfd0307c3d0ff003003f0cfc3ff3cfd
noncomputable def c3398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3398t⟩
theorem c3398t_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398t.values = true := by
  decide +kernel
noncomputable def c3398 : VerifiedNonhalting4 := ⟨c3398M,
  GhostNGram.check_neverHalts c3398M c3398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3398t_closed)⟩
noncomputable def c3399M : Machine 4 := unpackMachine4 3330371597
noncomputable def c3399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf33ccff3fff7cfd0ff4332f0f40c10f04cfc00c03f03ff00fd
noncomputable def c3399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3399t⟩
theorem c3399t_closed : every (GhostNGram.checkLocal c3399M c3399S 1) c3399t.values = true := by
  decide +kernel
noncomputable def c3399 : VerifiedNonhalting4 := ⟨c3399M,
  GhostNGram.check_neverHalts c3399M c3399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3399t_closed)⟩
noncomputable def c3400M : Machine 4 := unpackMachine4 8450371597
noncomputable def c3400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30f3c332f3f7ffd33cc0c1f0f4cfc00c03303ff3f3d
noncomputable def c3400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3400t⟩
theorem c3400t_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400t.values = true := by
  decide +kernel
noncomputable def c3400 : VerifiedNonhalting4 := ⟨c3400M,
  GhostNGram.check_neverHalts c3400M c3400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3400t_closed)⟩
noncomputable def c3401M : Machine 4 := unpackMachine4 11010371597
noncomputable def c3401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff30f3fffd0cc8cf30307c3d00c0cfc3ff3cfd
noncomputable def c3401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3401t⟩
theorem c3401t_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401t.values = true := by
  decide +kernel
noncomputable def c3401 : VerifiedNonhalting4 := ⟨c3401M,
  GhostNGram.check_neverHalts c3401M c3401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3401t_closed)⟩
noncomputable def c3402M : Machine 4 := unpackMachine4 14850371597
noncomputable def c3402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0cc8cf3030403033f3c3d
noncomputable def c3402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3402t⟩
theorem c3402t_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402t.values = true := by
  decide +kernel
noncomputable def c3402 : VerifiedNonhalting4 := ⟨c3402M,
  GhostNGram.check_neverHalts c3402M c3402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3402t_closed)⟩
noncomputable def c3403M : Machine 4 := unpackMachine4 16130371597
noncomputable def c3403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fccff30cc8ffdfff4cf333f40c1f0f43fc00c0cfc3ff3cfd
noncomputable def c3403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3403t⟩
theorem c3403t_closed : every (GhostNGram.checkLocal c3403M c3403S 1) c3403t.values = true := by
  decide +kernel
noncomputable def c3403 : VerifiedNonhalting4 := ⟨c3403M,
  GhostNGram.check_neverHalts c3403M c3403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3403t_closed)⟩
noncomputable def c3404M : Machine 4 := unpackMachine4 21250371597
noncomputable def c3404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30ffc332f3f7ffd33cc0c10f04cfc00c03f03ff3c3d
noncomputable def c3404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3404t⟩
theorem c3404t_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404t.values = true := by
  decide +kernel
noncomputable def c3404 : VerifiedNonhalting4 := ⟨c3404M,
  GhostNGram.check_neverHalts c3404M c3404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3404t_closed)⟩
noncomputable def c3405M : Machine 4 := unpackMachine4 22530371597
noncomputable def c3405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc3fffff433233cc3c1f0f4ffc00c0cfc0307cfd
noncomputable def c3405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3405t⟩
theorem c3405t_closed : every (GhostNGram.checkLocal c3405M c3405S 1) c3405t.values = true := by
  decide +kernel
noncomputable def c3405 : VerifiedNonhalting4 := ⟨c3405M,
  GhostNGram.check_neverHalts c3405M c3405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3405t_closed)⟩
noncomputable def c3406M : Machine 4 := unpackMachine4 25090371597
noncomputable def c3406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fccff30cc8ffdfff4cf333f40c1f0f43fc00c0cfc3ff3cfd
noncomputable def c3406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3406t⟩
theorem c3406t_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406t.values = true := by
  decide +kernel
noncomputable def c3406 : VerifiedNonhalting4 := ⟨c3406M,
  GhostNGram.check_neverHalts c3406M c3406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3406t_closed)⟩
noncomputable def c3407M : Machine 4 := unpackMachine4 770379217
noncomputable def c3407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff33ff7ffd0cc8cfdf3f43c100c00c1f0f43fd
noncomputable def c3407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3407t⟩
theorem c3407t_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407t.values = true := by
  decide +kernel
noncomputable def c3407 : VerifiedNonhalting4 := ⟨c3407M,
  GhostNGram.check_neverHalts c3407M c3407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3407t_closed)⟩
noncomputable def c3408M : Machine 4 := unpackMachine4 773587277
noncomputable def c3408tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cc0f3000cc0300ccc3c03f000c303003c33f0
noncomputable def c3408tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3df3f73c13f07fc13307cc1f0040c1c3043c1
noncomputable def c3408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c3408tll c3408tlr
noncomputable def c3408trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e3c38c0ef03830e3ccbf3200c8332ccc800e
noncomputable def c3408trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffccc3333cfcf30f38fce0338ccef33bfce
noncomputable def c3408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c3408trl c3408trr
noncomputable def c3408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3408tl c3408tr
noncomputable def c3408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3408t⟩
theorem c3408tll_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408tll.values = true := by
  decide +kernel
theorem c3408tlr_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408tlr.values = true := by
  decide +kernel
theorem c3408tl_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c3408tll c3408tlr (by decide +kernel) c3408tll_closed c3408tlr_closed
theorem c3408trl_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408trl.values = true := by
  decide +kernel
theorem c3408trr_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408trr.values = true := by
  decide +kernel
theorem c3408tr_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c3408trl c3408trr (by decide +kernel) c3408trl_closed c3408trr_closed
theorem c3408t_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3408tl c3408tr (by decide +kernel) c3408tl_closed c3408tr_closed
noncomputable def c3408 : VerifiedNonhalting4 := ⟨c3408M,
  GhostNGram.check_neverHalts c3408M c3408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3408t_closed)⟩
noncomputable def c3409M : Machine 4 := unpackMachine4 773587297
noncomputable def c3409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccbc3d0cc80c100c300c30070c1
noncomputable def c3409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc03333ccccefcc800ec03bcce
noncomputable def c3409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3409tl c3409tr
noncomputable def c3409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3409t⟩
theorem c3409tl_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409tl.values = true := by
  decide +kernel
theorem c3409tr_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409tr.values = true := by
  decide +kernel
theorem c3409t_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3409tl c3409tr (by decide +kernel) c3409tl_closed c3409tr_closed
noncomputable def c3409 : VerifiedNonhalting4 := ⟨c3409M,
  GhostNGram.check_neverHalts c3409M c3409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3409t_closed)⟩
noncomputable def c3410M : Machine 4 := unpackMachine4 773587477
noncomputable def c3410tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00703cc3f33fcc3c03f000c303003c33f0
noncomputable def c3410tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd3f07fc1f0f43c1c304cc1f3073c1
noncomputable def c3410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3410tll c3410tlr
noncomputable def c3410trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3bc0e0c3b30e3ccbf3230c8332ccc8c0e
noncomputable def c3410trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcffce333bcce3f3bc33
noncomputable def c3410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c3410trl c3410trr
noncomputable def c3410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3410tl c3410tr
noncomputable def c3410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3410t⟩
theorem c3410tll_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410tll.values = true := by
  decide +kernel
theorem c3410tlr_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410tlr.values = true := by
  decide +kernel
theorem c3410tl_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3410tll c3410tlr (by decide +kernel) c3410tll_closed c3410tlr_closed
theorem c3410trl_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410trl.values = true := by
  decide +kernel
theorem c3410trr_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410trr.values = true := by
  decide +kernel
theorem c3410tr_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c3410trl c3410trr (by decide +kernel) c3410trl_closed c3410trr_closed
theorem c3410t_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3410tl c3410tr (by decide +kernel) c3410tl_closed c3410tr_closed
noncomputable def c3410 : VerifiedNonhalting4 := ⟨c3410M,
  GhostNGram.check_neverHalts c3410M c3410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3410t_closed)⟩
noncomputable def c3411M : Machine 4 := unpackMachine4 2056787217
noncomputable def c3411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccb03df0f4332c304cc100c30300307cc1
noncomputable def c3411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcce33cfcf33c3bf0e33cbcf20c38cce
noncomputable def c3411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3411tl c3411tr
noncomputable def c3411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3411t⟩
theorem c3411tl_closed : every (GhostNGram.checkLocal c3411M c3411S 1) c3411tl.values = true := by
  decide +kernel
theorem c3411tr_closed : every (GhostNGram.checkLocal c3411M c3411S 1) c3411tr.values = true := by
  decide +kernel
theorem c3411t_closed : every (GhostNGram.checkLocal c3411M c3411S 1) c3411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3411tl c3411tr (by decide +kernel) c3411tl_closed c3411tr_closed
noncomputable def c3411 : VerifiedNonhalting4 := ⟨c3411M,
  GhostNGram.check_neverHalts c3411M c3411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3411t_closed)⟩
noncomputable def c3412M : Machine 4 := unpackMachine4 779987217
noncomputable def c3412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333200cb0320ccb0c100c3c010307c3d
noncomputable def c3412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f338c3333cfc0efccb00e3038cce
noncomputable def c3412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3412tl c3412tr
noncomputable def c3412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3412t⟩
theorem c3412tl_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412tl.values = true := by
  decide +kernel
theorem c3412tr_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412tr.values = true := by
  decide +kernel
theorem c3412t_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3412tl c3412tr (by decide +kernel) c3412tl_closed c3412tr_closed
noncomputable def c3412 : VerifiedNonhalting4 := ⟨c3412M,
  GhostNGram.check_neverHalts c3412M c3412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3412t_closed)⟩
noncomputable def c3413M : Machine 4 := unpackMachine4 2063187217
noncomputable def c3413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3c03fccefcc8cce33cc332cccb0c100c00c1f0f4f32
noncomputable def c3413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3413t⟩
theorem c3413t_closed : every (GhostNGram.checkLocal c3413M c3413S 1) c3413t.values = true := by
  decide +kernel
noncomputable def c3413 : VerifiedNonhalting4 := ⟨c3413M,
  GhostNGram.check_neverHalts c3413M c3413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3413t_closed)⟩
noncomputable def c3414M : Machine 4 := unpackMachine4 789587237
noncomputable def c3414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3333bffd0cc8fcef0f40c10f043f000c00f00c33cfd
noncomputable def c3414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3414t⟩
theorem c3414t_closed : every (GhostNGram.checkLocal c3414M c3414S 1) c3414t.values = true := by
  decide +kernel
noncomputable def c3414 : VerifiedNonhalting4 := ⟨c3414M,
  GhostNGram.check_neverHalts c3414M c3414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3414t_closed)⟩
noncomputable def c3415M : Machine 4 := unpackMachine4 789587257
noncomputable def c3415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc8cce03040300c33c3d
noncomputable def c3415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3415t⟩
theorem c3415t_closed : every (GhostNGram.checkLocal c3415M c3415S 1) c3415t.values = true := by
  decide +kernel
noncomputable def c3415 : VerifiedNonhalting4 := ⟨c3415M,
  GhostNGram.check_neverHalts c3415M c3415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3415t_closed)⟩
noncomputable def c3416M : Machine 4 := unpackMachine4 789587297
noncomputable def c3416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf333cc0cefcf43323338c3df0f430c00c03300304f3d
noncomputable def c3416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3416t⟩
theorem c3416t_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416t.values = true := by
  decide +kernel
noncomputable def c3416 : VerifiedNonhalting4 := ⟨c3416M,
  GhostNGram.check_neverHalts c3416M c3416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3416t_closed)⟩
noncomputable def c3417M : Machine 4 := unpackMachine4 789587337
noncomputable def c3417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc332333bc3d00c030c0307f3d
noncomputable def c3417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3417t⟩
theorem c3417t_closed : every (GhostNGram.checkLocal c3417M c3417S 1) c3417t.values = true := by
  decide +kernel
noncomputable def c3417 : VerifiedNonhalting4 := ⟨c3417M,
  GhostNGram.check_neverHalts c3417M c3417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3417t_closed)⟩
noncomputable def c3418M : Machine 4 := unpackMachine4 789587357
noncomputable def c3418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3dfc040c1f30400100c000c0c33c01
noncomputable def c3418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc333cccf0e00c83323038cce
noncomputable def c3418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3418tl c3418tr
noncomputable def c3418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3418t⟩
theorem c3418tl_closed : every (GhostNGram.checkLocal c3418M c3418S 1) c3418tl.values = true := by
  decide +kernel
theorem c3418tr_closed : every (GhostNGram.checkLocal c3418M c3418S 1) c3418tr.values = true := by
  decide +kernel
theorem c3418t_closed : every (GhostNGram.checkLocal c3418M c3418S 1) c3418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3418tl c3418tr (by decide +kernel) c3418tl_closed c3418tr_closed
noncomputable def c3418 : VerifiedNonhalting4 := ⟨c3418M,
  GhostNGram.check_neverHalts c3418M c3418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3418t_closed)⟩
noncomputable def c3419M : Machine 4 := unpackMachine4 789587377
noncomputable def c3419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40c1f307c0100c000c0c33f01
noncomputable def c3419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc333cccf0e00c83323038cce
noncomputable def c3419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3419tl c3419tr
noncomputable def c3419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3419t⟩
theorem c3419tl_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419tl.values = true := by
  decide +kernel
theorem c3419tr_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419tr.values = true := by
  decide +kernel
theorem c3419t_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3419tl c3419tr (by decide +kernel) c3419tl_closed c3419tr_closed
noncomputable def c3419 : VerifiedNonhalting4 := ⟨c3419M,
  GhostNGram.check_neverHalts c3419M c3419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3419t_closed)⟩
noncomputable def c3420M : Machine 4 := unpackMachine4 789587397
noncomputable def c3420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf30cc800e33380c1f0f4c0100c030c3c07f3d
noncomputable def c3420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3420t⟩
theorem c3420t_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420t.values = true := by
  decide +kernel
noncomputable def c3420 : VerifiedNonhalting4 := ⟨c3420M,
  GhostNGram.check_neverHalts c3420M c3420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3420t_closed)⟩
noncomputable def c3421M : Machine 4 := unpackMachine4 789587457
noncomputable def c3421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3320c38cce3307c3d00c033c0307f3d
noncomputable def c3421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3421t⟩
theorem c3421t_closed : every (GhostNGram.checkLocal c3421M c3421S 1) c3421t.values = true := by
  decide +kernel
noncomputable def c3421 : VerifiedNonhalting4 := ⟨c3421M,
  GhostNGram.check_neverHalts c3421M c3421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3421t_closed)⟩
noncomputable def c3422M : Machine 4 := unpackMachine4 789587497
noncomputable def c3422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc8cce03040300cf3c3d
noncomputable def c3422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3422t⟩
theorem c3422t_closed : every (GhostNGram.checkLocal c3422M c3422S 1) c3422t.values = true := by
  decide +kernel
noncomputable def c3422 : VerifiedNonhalting4 := ⟨c3422M,
  GhostNGram.check_neverHalts c3422M c3422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3422t_closed)⟩
noncomputable def c3423M : Machine 4 := unpackMachine4 789587537
noncomputable def c3423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3333bffd0cc8fcefcf43c1f0f433c00c00f00307cfd
noncomputable def c3423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3423t⟩
theorem c3423t_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423t.values = true := by
  decide +kernel
noncomputable def c3423 : VerifiedNonhalting4 := ⟨c3423M,
  GhostNGram.check_neverHalts c3423M c3423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3423t_closed)⟩
noncomputable def c3424M : Machine 4 := unpackMachine4 789587557
noncomputable def c3424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc332333bc3d00c033c0307f3d
noncomputable def c3424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3424t⟩
theorem c3424t_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424t.values = true := by
  decide +kernel
noncomputable def c3424 : VerifiedNonhalting4 := ⟨c3424M,
  GhostNGram.check_neverHalts c3424M c3424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3424t_closed)⟩
noncomputable def c3425M : Machine 4 := unpackMachine4 789587597
noncomputable def c3425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf333cc0cefcf43323338c3df0f433c00c03300304f3d
noncomputable def c3425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3425t⟩
theorem c3425t_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425t.values = true := by
  decide +kernel
noncomputable def c3425 : VerifiedNonhalting4 := ⟨c3425M,
  GhostNGram.check_neverHalts c3425M c3425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3425t_closed)⟩
noncomputable def c3426M : Machine 4 := unpackMachine4 2072787217
noncomputable def c3426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf403df0f4fc13307cc1ff07f010007c01c3c0030c0c3330cfc00c1
noncomputable def c3426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cff3303cf333f38c3333ccf0e303830e0ccbcfdfff403203c8cce
noncomputable def c3426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3426tl c3426tr
noncomputable def c3426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3426t⟩
theorem c3426tl_closed : every (GhostNGram.checkLocal c3426M c3426S 1) c3426tl.values = true := by
  decide +kernel
theorem c3426tr_closed : every (GhostNGram.checkLocal c3426M c3426S 1) c3426tr.values = true := by
  decide +kernel
theorem c3426t_closed : every (GhostNGram.checkLocal c3426M c3426S 1) c3426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3426tl c3426tr (by decide +kernel) c3426tl_closed c3426tr_closed
noncomputable def c3426 : VerifiedNonhalting4 := ⟨c3426M,
  GhostNGram.check_neverHalts c3426M c3426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3426t_closed)⟩
noncomputable def c3427M : Machine 4 := unpackMachine4 14872787217
noncomputable def c3427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f433dfcf403df307fc1f0f7f01f004301f3c0030f0c3f30ffc00c1
noncomputable def c3427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcff330fcf333f38c3333cccce3038f0e0cc8ffdfff403203c83ce
noncomputable def c3427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3427tl c3427tr
noncomputable def c3427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3427t⟩
theorem c3427tl_closed : every (GhostNGram.checkLocal c3427M c3427S 1) c3427tl.values = true := by
  decide +kernel
theorem c3427tr_closed : every (GhostNGram.checkLocal c3427M c3427S 1) c3427tr.values = true := by
  decide +kernel
theorem c3427t_closed : every (GhostNGram.checkLocal c3427M c3427S 1) c3427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3427tl c3427tr (by decide +kernel) c3427tl_closed c3427tr_closed
noncomputable def c3427 : VerifiedNonhalting4 := ⟨c3427M,
  GhostNGram.check_neverHalts c3427M c3427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3427t_closed)⟩
noncomputable def c3428M : Machine 4 := unpackMachine4 8479187217
noncomputable def c3428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccce33cff3d00c00c1f0f4332
noncomputable def c3428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3428t⟩
theorem c3428t_closed : every (GhostNGram.checkLocal c3428M c3428S 1) c3428t.values = true := by
  decide +kernel
noncomputable def c3428 : VerifiedNonhalting4 := ⟨c3428M,
  GhostNGram.check_neverHalts c3428M c3428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3428t_closed)⟩
noncomputable def c3429M : Machine 4 := unpackMachine4 21279187217
noncomputable def c3429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc33f3f383323338cf3f3f7c3dfcf40c100c00f00f07ffd
noncomputable def c3429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3429t⟩
theorem c3429t_closed : every (GhostNGram.checkLocal c3429M c3429S 1) c3429t.values = true := by
  decide +kernel
noncomputable def c3429 : VerifiedNonhalting4 := ⟨c3429M,
  GhostNGram.check_neverHalts c3429M c3429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3429t_closed)⟩
noncomputable def c3430M : Machine 4 := unpackMachine4 805587237
noncomputable def c3430tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03d0cff700c1ccf3000c13c304f00c30330f0f0000c3c030c003033cc
noncomputable def c3430tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cf30f303ffb0ffe33ffb333e0c3f8c33200ccb03320ccfb30fe
noncomputable def c3430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c3430tl c3430tr
noncomputable def c3430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c3430t⟩
theorem c3430tl_closed : every (GhostNGram.checkLocal c3430M c3430S 2) c3430tl.values = true := by
  decide +kernel
theorem c3430tr_closed : every (GhostNGram.checkLocal c3430M c3430S 2) c3430tr.values = true := by
  decide +kernel
theorem c3430t_closed : every (GhostNGram.checkLocal c3430M c3430S 2) c3430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c3430tl c3430tr (by decide +kernel) c3430tl_closed c3430tr_closed
noncomputable def c3430 : VerifiedNonhalting4 := ⟨c3430M,
  GhostNGram.check_neverHalts c3430M c3430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3430t_closed)⟩
noncomputable def c3431M : Machine 4 := unpackMachine4 805587337
noncomputable def c3431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f0f433233fbc0c00c000c30300c1
noncomputable def c3431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3431t⟩
theorem c3431t_closed : every (GhostNGram.checkLocal c3431M c3431S 1) c3431t.values = true := by
  decide +kernel
noncomputable def c3431 : VerifiedNonhalting4 := ⟨c3431M,
  GhostNGram.check_neverHalts c3431M c3431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3431t_closed)⟩
noncomputable def c3432M : Machine 4 := unpackMachine4 805587437
noncomputable def c3432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccffefffbcfe0cc8cfe0ff8cfd0307c3d33f0030f0c3c3cf3f3cfd
noncomputable def c3432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3432t⟩
theorem c3432t_closed : every (GhostNGram.checkLocal c3432M c3432S 1) c3432t.values = true := by
  decide +kernel
noncomputable def c3432 : VerifiedNonhalting4 := ⟨c3432M,
  GhostNGram.check_neverHalts c3432M c3432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3432t_closed)⟩
noncomputable def c3433M : Machine 4 := unpackMachine4 805587457
noncomputable def c3433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0040c1f0f4cfc00c3c30f0f3cfc
noncomputable def c3433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30ff8ffefff8cfe0cc8c3ef0fbcfe
noncomputable def c3433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3433tl c3433tr
noncomputable def c3433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3433t⟩
theorem c3433tl_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433tl.values = true := by
  decide +kernel
theorem c3433tr_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433tr.values = true := by
  decide +kernel
theorem c3433t_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3433tl c3433tr (by decide +kernel) c3433tl_closed c3433tr_closed
noncomputable def c3433 : VerifiedNonhalting4 := ⟨c3433M,
  GhostNGram.check_neverHalts c3433M c3433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3433t_closed)⟩
noncomputable def c3434M : Machine 4 := unpackMachine4 805587477
noncomputable def c3434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40c1f0f4cfd33f3cfc00c3c30f0f3c01
noncomputable def c3434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccffefffbc3333fbcfe0cc8c3ef0f83fe
noncomputable def c3434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3434tl c3434tr
noncomputable def c3434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3434t⟩
theorem c3434tl_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434tl.values = true := by
  decide +kernel
theorem c3434tr_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434tr.values = true := by
  decide +kernel
theorem c3434t_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3434tl c3434tr (by decide +kernel) c3434tl_closed c3434tr_closed
noncomputable def c3434 : VerifiedNonhalting4 := ⟨c3434M,
  GhostNGram.check_neverHalts c3434M c3434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3434t_closed)⟩
noncomputable def c3435M : Machine 4 := unpackMachine4 805587537
noncomputable def c3435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c3435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccffe33cc332f0f7cfdfff4cfe
noncomputable def c3435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c3435tl c3435tr
noncomputable def c3435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3435t⟩
theorem c3435tl_closed : every (GhostNGram.checkLocal c3435M c3435S 1) c3435tl.values = true := by
  decide +kernel
theorem c3435tr_closed : every (GhostNGram.checkLocal c3435M c3435S 1) c3435tr.values = true := by
  decide +kernel
theorem c3435t_closed : every (GhostNGram.checkLocal c3435M c3435S 1) c3435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c3435tl c3435tr (by decide +kernel) c3435tl_closed c3435tr_closed
noncomputable def c3435 : VerifiedNonhalting4 := ⟨c3435M,
  GhostNGram.check_neverHalts c3435M c3435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3435t_closed)⟩
noncomputable def c3436M : Machine 4 := unpackMachine4 805587577
noncomputable def c3436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc8cfe0304030f0f3c3d
noncomputable def c3436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3436t⟩
theorem c3436t_closed : every (GhostNGram.checkLocal c3436M c3436S 1) c3436t.values = true := by
  decide +kernel
noncomputable def c3436 : VerifiedNonhalting4 := ⟨c3436M,
  GhostNGram.check_neverHalts c3436M c3436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3436t_closed)⟩
noncomputable def c3437M : Machine 4 := unpackMachine4 811987217
noncomputable def c3437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf3f0f8cfef3fbc320cc80c100c3c01f0f4c3e
noncomputable def c3437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3437t⟩
theorem c3437t_closed : every (GhostNGram.checkLocal c3437M c3437S 1) c3437t.values = true := by
  decide +kernel
noncomputable def c3437 : VerifiedNonhalting4 := ⟨c3437M,
  GhostNGram.check_neverHalts c3437M c3437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3437t_closed)⟩
noncomputable def c3438M : Machine 4 := unpackMachine4 2095187217
noncomputable def c3438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cfcf333f8f3efcfbcfe0ccbcc1f0f40c100c3030330433e
noncomputable def c3438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3438t⟩
theorem c3438t_closed : every (GhostNGram.checkLocal c3438M c3438S 1) c3438t.values = true := by
  decide +kernel
noncomputable def c3438 : VerifiedNonhalting4 := ⟨c3438M,
  GhostNGram.check_neverHalts c3438M c3438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3438t_closed)⟩
noncomputable def c3439M : Machine 4 := unpackMachine4 821587237
noncomputable def c3439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f0f433233f83cc00c000c03300c1
noncomputable def c3439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3439t⟩
theorem c3439t_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439t.values = true := by
  decide +kernel
noncomputable def c3439 : VerifiedNonhalting4 := ⟨c3439M,
  GhostNGram.check_neverHalts c3439M c3439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3439t_closed)⟩
noncomputable def c3440M : Machine 4 := unpackMachine4 821587277
noncomputable def c3440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ff8cf333f833203f83fef3f43c1f0f43cc00c03f00307ffd
noncomputable def c3440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3440t⟩
theorem c3440t_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440t.values = true := by
  decide +kernel
noncomputable def c3440 : VerifiedNonhalting4 := ⟨c3440M,
  GhostNGram.check_neverHalts c3440M c3440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3440t_closed)⟩
noncomputable def c3441M : Machine 4 := unpackMachine4 821587337
noncomputable def c3441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcccfefff43323ffbc3dfcf43cc00c03300307cfd
noncomputable def c3441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3441t⟩
theorem c3441t_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441t.values = true := by
  decide +kernel
noncomputable def c3441 : VerifiedNonhalting4 := ⟨c3441M,
  GhostNGram.check_neverHalts c3441M c3441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3441t_closed)⟩
noncomputable def c3442M : Machine 4 := unpackMachine4 821587357
noncomputable def c3442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3dfcf40c1f307fc1f00430100c00cc0f33f01
noncomputable def c3442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccffe30ccf3330f8f3efff40320cc8cfe
noncomputable def c3442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3442tl c3442tr
noncomputable def c3442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3442t⟩
theorem c3442tl_closed : every (GhostNGram.checkLocal c3442M c3442S 1) c3442tl.values = true := by
  decide +kernel
theorem c3442tr_closed : every (GhostNGram.checkLocal c3442M c3442S 1) c3442tr.values = true := by
  decide +kernel
theorem c3442t_closed : every (GhostNGram.checkLocal c3442M c3442S 1) c3442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3442tl c3442tr (by decide +kernel) c3442tl_closed c3442tr_closed
noncomputable def c3442 : VerifiedNonhalting4 := ⟨c3442M,
  GhostNGram.check_neverHalts c3442M c3442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3442t_closed)⟩
noncomputable def c3443M : Machine 4 := unpackMachine4 821587377
noncomputable def c3443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc33233f8ffef0f7cfd00c03cc0307ffd
noncomputable def c3443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3443t⟩
theorem c3443t_closed : every (GhostNGram.checkLocal c3443M c3443S 1) c3443t.values = true := by
  decide +kernel
noncomputable def c3443 : VerifiedNonhalting4 := ⟨c3443M,
  GhostNGram.check_neverHalts c3443M c3443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3443t_closed)⟩
noncomputable def c3444M : Machine 4 := unpackMachine4 821587397
noncomputable def c3444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d0f04fc1f0f40c100c00f00f30cc1
noncomputable def c3444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc33333cccfefff43320cf8ffe
noncomputable def c3444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3444tl c3444tr
noncomputable def c3444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3444t⟩
theorem c3444tl_closed : every (GhostNGram.checkLocal c3444M c3444S 1) c3444tl.values = true := by
  decide +kernel
theorem c3444tr_closed : every (GhostNGram.checkLocal c3444M c3444S 1) c3444tr.values = true := by
  decide +kernel
theorem c3444t_closed : every (GhostNGram.checkLocal c3444M c3444S 1) c3444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3444tl c3444tr (by decide +kernel) c3444tl_closed c3444tr_closed
noncomputable def c3444 : VerifiedNonhalting4 := ⟨c3444M,
  GhostNGram.check_neverHalts c3444M c3444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3444t_closed)⟩
noncomputable def c3445M : Machine 4 := unpackMachine4 821587437
noncomputable def c3445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c3445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc3fe3ffbffe0cc8cfe33f7cfdfff7cfe
noncomputable def c3445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3445tl c3445tr
noncomputable def c3445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3445t⟩
theorem c3445tl_closed : every (GhostNGram.checkLocal c3445M c3445S 1) c3445tl.values = true := by
  decide +kernel
theorem c3445tr_closed : every (GhostNGram.checkLocal c3445M c3445S 1) c3445tr.values = true := by
  decide +kernel
theorem c3445t_closed : every (GhostNGram.checkLocal c3445M c3445S 1) c3445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3445tl c3445tr (by decide +kernel) c3445tl_closed c3445tr_closed
noncomputable def c3445 : VerifiedNonhalting4 := ⟨c3445M,
  GhostNGram.check_neverHalts c3445M c3445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3445t_closed)⟩
noncomputable def c3446M : Machine 4 := unpackMachine4 821587457
noncomputable def c3446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccffe33cccfefff43320ffbcfdf0f4cfd03040300fc03fc0f04ffd
noncomputable def c3446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3446t⟩
theorem c3446t_closed : every (GhostNGram.checkLocal c3446M c3446S 1) c3446t.values = true := by
  decide +kernel
noncomputable def c3446 : VerifiedNonhalting4 := ⟨c3446M,
  GhostNGram.check_neverHalts c3446M c3446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3446t_closed)⟩
noncomputable def c3447M : Machine 4 := unpackMachine4 821587477
noncomputable def c3447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc8cfe03040300ff3c3d
noncomputable def c3447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3447t⟩
theorem c3447t_closed : every (GhostNGram.checkLocal c3447M c3447S 1) c3447t.values = true := by
  decide +kernel
noncomputable def c3447 : VerifiedNonhalting4 := ⟨c3447M,
  GhostNGram.check_neverHalts c3447M c3447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3447t_closed)⟩
noncomputable def c3448M : Machine 4 := unpackMachine4 821587537
noncomputable def c3448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcccfefff43323ff83c1f0f43fc00c03f00307cfd
noncomputable def c3448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3448t⟩
theorem c3448t_closed : every (GhostNGram.checkLocal c3448M c3448S 1) c3448t.values = true := by
  decide +kernel
noncomputable def c3448 : VerifiedNonhalting4 := ⟨c3448M,
  GhostNGram.check_neverHalts c3448M c3448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3448t_closed)⟩
noncomputable def c3449M : Machine 4 := unpackMachine4 821587557
noncomputable def c3449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30cc8cfe3ffbc3df3f40c100c03fc0f07ffd
noncomputable def c3449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3449t⟩
theorem c3449t_closed : every (GhostNGram.checkLocal c3449M c3449S 1) c3449t.values = true := by
  decide +kernel
noncomputable def c3449 : VerifiedNonhalting4 := ⟨c3449M,
  GhostNGram.check_neverHalts c3449M c3449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3449t_closed)⟩
noncomputable def c3450M : Machine 4 := unpackMachine4 821587597
noncomputable def c3450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40c100c03f00ff03c1
noncomputable def c3450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fefff433233f8ffe
noncomputable def c3450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3450tl c3450tr
noncomputable def c3450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3450t⟩
theorem c3450tl_closed : every (GhostNGram.checkLocal c3450M c3450S 1) c3450tl.values = true := by
  decide +kernel
theorem c3450tr_closed : every (GhostNGram.checkLocal c3450M c3450S 1) c3450tr.values = true := by
  decide +kernel
theorem c3450t_closed : every (GhostNGram.checkLocal c3450M c3450S 1) c3450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3450tl c3450tr (by decide +kernel) c3450tl_closed c3450tr_closed
noncomputable def c3450 : VerifiedNonhalting4 := ⟨c3450M,
  GhostNGram.check_neverHalts c3450M c3450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3450t_closed)⟩
noncomputable def c3451M : Machine 4 := unpackMachine4 8511187217
noncomputable def c3451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30f3cffe0cc8cfe33cff3df3f40c100c0330f0f7ffd
noncomputable def c3451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3451t⟩
theorem c3451t_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451t.values = true := by
  decide +kernel
noncomputable def c3451 : VerifiedNonhalting4 := ⟨c3451M,
  GhostNGram.check_neverHalts c3451M c3451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3451t_closed)⟩
noncomputable def c3452M : Machine 4 := unpackMachine4 21311187217
noncomputable def c3452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30ffcffe0cc8cfe33cfc3df3f40c100c03f00f07ffd
noncomputable def c3452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3452t⟩
theorem c3452t_closed : every (GhostNGram.checkLocal c3452M c3452S 1) c3452t.values = true := by
  decide +kernel
noncomputable def c3452 : VerifiedNonhalting4 := ⟨c3452M,
  GhostNGram.check_neverHalts c3452M c3452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3452t_closed)⟩
noncomputable def c3453M : Machine 4 := unpackMachine4 2050395237
noncomputable def c3453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ccf33ccbf32f3cfc3d0cc80c100c300cc307332
noncomputable def c3453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3453t⟩
theorem c3453t_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453t.values = true := by
  decide +kernel
noncomputable def c3453 : VerifiedNonhalting4 := ⟨c3453M,
  GhostNGram.check_neverHalts c3453M c3453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3453t_closed)⟩
noncomputable def c3454M : Machine 4 := unpackMachine4 2050395337
noncomputable def c3454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3f3333c33203f4cfd33cfc3d03300c1c03003030c0330cc33f3d
noncomputable def c3454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3454t⟩
theorem c3454t_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454t.values = true := by
  decide +kernel
noncomputable def c3454 : VerifiedNonhalting4 := ⟨c3454M,
  GhostNGram.check_neverHalts c3454M c3454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3454t_closed)⟩
noncomputable def c3455M : Machine 4 := unpackMachine4 2050395437
noncomputable def c3455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33233f7cfd03f70c1f0f70fdc3f0c3c03f3c3000c0c30c0f00c1
noncomputable def c3455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf3fcc3f3cfcccf33ccbf32f3cfff3
noncomputable def c3455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3455tl c3455tr
noncomputable def c3455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3455t⟩
theorem c3455tl_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455tl.values = true := by
  decide +kernel
theorem c3455tr_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455tr.values = true := by
  decide +kernel
theorem c3455t_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3455tl c3455tr (by decide +kernel) c3455tl_closed c3455tr_closed
noncomputable def c3455 : VerifiedNonhalting4 := ⟨c3455M,
  GhostNGram.check_neverHalts c3455M c3455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3455t_closed)⟩
noncomputable def c3456M : Machine 4 := unpackMachine4 2050395537
noncomputable def c3456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf07c3d0ff33fc030703c03f03f000c0cf03fc30fc
noncomputable def c3456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3f33fccccffff4332f3f43fd3ff4cf3
noncomputable def c3456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3456tl c3456tr
noncomputable def c3456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3456t⟩
theorem c3456tl_closed : every (GhostNGram.checkLocal c3456M c3456S 1) c3456tl.values = true := by
  decide +kernel
theorem c3456tr_closed : every (GhostNGram.checkLocal c3456M c3456S 1) c3456tr.values = true := by
  decide +kernel
theorem c3456t_closed : every (GhostNGram.checkLocal c3456M c3456S 1) c3456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3456tl c3456tr (by decide +kernel) c3456tl_closed c3456tr_closed
noncomputable def c3456 : VerifiedNonhalting4 := ⟨c3456M,
  GhostNGram.check_neverHalts c3456M c3456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3456t_closed)⟩
noncomputable def c3457M : Machine 4 := unpackMachine4 2050395597
noncomputable def c3457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0cc8cf30304030c0f3c3d
noncomputable def c3457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3457t⟩
theorem c3457t_closed : every (GhostNGram.checkLocal c3457M c3457S 1) c3457t.values = true := by
  decide +kernel
noncomputable def c3457 : VerifiedNonhalting4 := ⟨c3457M,
  GhostNGram.check_neverHalts c3457M c3457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3457t_closed)⟩
noncomputable def c3458M : Machine 4 := unpackMachine4 3330395217
noncomputable def c3458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0cc8cf3c0f40300307c3d
noncomputable def c3458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3458t⟩
theorem c3458t_closed : every (GhostNGram.checkLocal c3458M c3458S 1) c3458t.values = true := by
  decide +kernel
noncomputable def c3458 : VerifiedNonhalting4 := ⟨c3458M,
  GhostNGram.check_neverHalts c3458M c3458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3458t_closed)⟩
noncomputable def c3459M : Machine 4 := unpackMachine4 4613595217
noncomputable def c3459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ccf3fccb00ef3cc332cccb0c100c00c1f0f4f32
noncomputable def c3459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3459t⟩
theorem c3459t_closed : every (GhostNGram.checkLocal c3459M c3459S 1) c3459t.values = true := by
  decide +kernel
noncomputable def c3459 : VerifiedNonhalting4 := ⟨c3459M,
  GhostNGram.check_neverHalts c3459M c3459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3459t_closed)⟩
noncomputable def c3460M : Machine 4 := unpackMachine4 4629595217
noncomputable def c3460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3f3333c0cec03b30e33cccfdfcf40fd030403030c0330f0f4332
noncomputable def c3460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3460t⟩
theorem c3460t_closed : every (GhostNGram.checkLocal c3460M c3460S 1) c3460t.values = true := by
  decide +kernel
noncomputable def c3460 : VerifiedNonhalting4 := ⟨c3460M,
  GhostNGram.check_neverHalts c3460M c3460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3460t_closed)⟩
noncomputable def c3461M : Machine 4 := unpackMachine4 4661595217
noncomputable def c3461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff40c10f043f000c0cf03fc3c3d
noncomputable def c3461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3f33fccccf0ffb3fec0f80fec3f8cf3
noncomputable def c3461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3461tl c3461tr
noncomputable def c3461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3461t⟩
theorem c3461tl_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461tl.values = true := by
  decide +kernel
theorem c3461tr_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461tr.values = true := by
  decide +kernel
theorem c3461t_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3461tl c3461tr (by decide +kernel) c3461tl_closed c3461tr_closed
noncomputable def c3461 : VerifiedNonhalting4 := ⟨c3461M,
  GhostNGram.check_neverHalts c3461M c3461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3461t_closed)⟩
noncomputable def c3462M : Machine 4 := unpackMachine4 5909595217
noncomputable def c3462tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x310a92db671c42acb6d9c400392dbe6101de0001634077ef9258d000ecb6f98710480002010000000c80407c0096dc0000000006000006f9218001f1b65b7000007243201
noncomputable def c3462tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfc92f0fcf885b7cacb01f000020bc07c6f9282f000e002f0fcf880000483000e000de4cf880004b2600012190e080005b7c91e3e216db2d58003f243793
noncomputable def c3462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c3462tl c3462tr
noncomputable def c3462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x16df196d92dbdb2c025b7c95b6c0009c90c0018000), (unpackWindows 4 3 5 0x1f07c400038000), c3462t⟩
theorem c3462tl_closed : every (GhostNGram.checkLocal c3462M c3462S 2) c3462tl.values = true := by
  decide +kernel
theorem c3462tr_closed : every (GhostNGram.checkLocal c3462M c3462S 2) c3462tr.values = true := by
  decide +kernel
theorem c3462t_closed : every (GhostNGram.checkLocal c3462M c3462S 2) c3462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c3462tl c3462tr (by decide +kernel) c3462tl_closed c3462tr_closed
noncomputable def c3462 : VerifiedNonhalting4 := ⟨c3462M,
  GhostNGram.check_neverHalts c3462M c3462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3462t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
