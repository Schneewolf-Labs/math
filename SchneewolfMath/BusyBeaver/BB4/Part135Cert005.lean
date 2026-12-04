import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c996M : Machine 4 := unpackMachine4 18475395217
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc323f343cdcf37fcd33340c1c304cf000c3c30f3c3ccd
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff03f300fc0330ff03e30fbf32ccc8f3200fbc3e
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 18625795217
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f34ccdf3343cdf3c00c100c3c3033c30c1
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03f30fc0fffcc8c330ccb3323ccbc33
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 18699395217
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdff343cd03370cdcf37c010304cf000c0c30f3c30c1
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff0cc03f30fcc0ef038f320ccb332fcc8c33
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 18731395217
noncomputable def c999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdff343cd3337ccdcf37c010304cf000c3c30f3c30c1
noncomputable def c999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff0cf03f30fcc3ef0f8f320ccb332fcc8c33
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c999t⟩
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tl.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tr.values = true := by
  decide +kernel
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 18753795217
noncomputable def c1000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f34ccdf3343cdf3c00c100c3c3033c30c1
noncomputable def c1000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffc33c0fcc3f3ccbf32f0c8332ccc8c33
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1000t⟩
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tl.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tr.values = true := by
  decide +kernel
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 18945795237
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340c1c30700c00c0cf0f3c0ccc
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fcf323f34332cccbc33
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 18945795337
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cdff300c1f333f0c3330fcc0c30c0cf030ff000c0cf00030f0c
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfcc3ff0ffcf3f0cff33ffcff3f
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 18945795357
noncomputable def c1003tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2804b63a28b5812d8e85e9604b63a35a5812d8e8000e96c5f216bb8009c5c000000006000038003790051600270b34bb8009c5c
noncomputable def c1003tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28b58138d5dd6b496c74b400a0138d2d000096c65468bd25b1d2d000001be874000362fa1d051696c74b57ad25b1d2d
noncomputable def c1003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1003tll c1003tlr
noncomputable def c1003trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5e960026edd6bb8000ba7d2ee0002e9e8b58009bb7a2d6000120d77b8000483d69604e357400000643820000d8c8e08145800058f
noncomputable def c1003trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14d00096e3d6b404b571d6bd00096e3d2f40025b8e8bd012d5c70028000d6fc00a25b15bf051604b571d7ad012d5c7
noncomputable def c1003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3686558374839) c1003trl c1003trr
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1624975314269) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x25b1025a00240018000), (unpackWindows 11 3 5 0x1ad697ad517ad2eeb5dc00a6b4b5e960a2e8b58000), c1003t⟩
theorem c1003tll_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tll.values = true := by
  decide +kernel
theorem c1003tlr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tlr.values = true := by
  decide +kernel
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1003tll c1003tlr (by decide +kernel) c1003tll_closed c1003tlr_closed
theorem c1003trl_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003trl.values = true := by
  decide +kernel
theorem c1003trr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003trr.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3686558374839) c1003trl c1003trr (by decide +kernel) c1003trl_closed c1003trr_closed
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1624975314269) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 18945795397
noncomputable def c1004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3330ccbc330f07fcc03043cd0f30cccf330cf000c00f03fc0fcc
noncomputable def c1004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcff0cfcc3ff0fcff333cfcf3ffccf3f
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1004t⟩
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tl.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tr.values = true := by
  decide +kernel
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 18945795457
noncomputable def c1005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf370c1f0343cd33f3cfc00c0cf0f3c00c1
noncomputable def c1005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3330fc0ff3ccbf32ff34332cccb033
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1005t⟩
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tl.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tr.values = true := by
  decide +kernel
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 18945795537
noncomputable def c1006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffc3fc0cfc00c0cf00fc3cfc
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0ccbc3330fccff
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1006t⟩
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 18945795557
noncomputable def c1007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0ccbc3330fc0c100c0cf033f03cd
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1007t⟩
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  decide +kernel
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 18945795597
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3ffc330f34332f3f003033c0cfc0304c3f
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 19083395217
noncomputable def c1009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x320ccb3cdc3343cd3f340c1c304cf000c0c30f3c00cd
noncomputable def c1009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff0cc03f30ff0ce333b00e3cc800e0338c33
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1009t⟩
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tl.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tr.values = true := by
  decide +kernel
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 19115395217
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c83323f343cdcf37fcd33340c1c304cf000c3c30f3c3ccd
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc0fcc33f0ccc3f33f80fec3f8c3e3ccbf32f0fbcfe
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 19134595217
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3ffc3333fbcfe0f3403033c00c10cc8c3f
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 23041795237
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f340c1c3043cdc030ccc00c0cf0f3c3ccc
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcff2ffc80fffcc83f20ccb3323ccb3f2
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 23105795257
noncomputable def c1013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f370c1c0343cd3333ccc00c0cf0f3c00c1
noncomputable def c1013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcff2ffc8003fcc83f20ccb3323ccb3f2
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1013t⟩
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tl.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tr.values = true := by
  decide +kernel
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 23233795257
noncomputable def c1014tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc007c0c3333ccc33c3cf000c0c30f0c0c0c
noncomputable def c1014tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdf3343cdcf370cdc30700d0334ccd
noncomputable def c1014tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1014tll c1014tlr
noncomputable def c1014trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbf3203cb0f20ccb33200c8c32f0c8f32
noncomputable def c1014trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00ff03f03ffff20fcb3f23fc8003
noncomputable def c1014tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1014trl c1014trr
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1014t⟩
theorem c1014tll_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tll.values = true := by
  decide +kernel
theorem c1014tlr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tlr.values = true := by
  decide +kernel
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1014tll c1014tlr (by decide +kernel) c1014tll_closed c1014tlr_closed
theorem c1014trl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014trl.values = true := by
  decide +kernel
theorem c1014trr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014trr.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1014trl c1014trr (by decide +kernel) c1014trl_closed c1014trr_closed
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 23489795257
noncomputable def c1015tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x7c0c3333ccc33c3cf000c0c30f0c0c0c
noncomputable def c1015tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cd03370cd03070c1c034ccd
noncomputable def c1015tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c1015tll c1015tlr
noncomputable def c1015trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8f32fcc80f2f0c833200cb03230cb332
noncomputable def c1015trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ff3fcbff2f3c83f2cfc8003
noncomputable def c1015tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1015trl c1015trr
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1015t⟩
theorem c1015tll_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tll.values = true := by
  decide +kernel
theorem c1015tlr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tlr.values = true := by
  decide +kernel
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c1015tll c1015tlr (by decide +kernel) c1015tll_closed c1015tlr_closed
theorem c1015trl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015trl.values = true := by
  decide +kernel
theorem c1015trr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015trr.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1015trl c1015trr (by decide +kernel) c1015trl_closed c1015trr_closed
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 23617795257
noncomputable def c1016tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf34f0cdfc334c00df000400c10c33430cc3c033f00c0c3c000303c0c3f0300c030c001
noncomputable def c1016tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff300ffc03f0c00f00033000c003ffc3c830f23c3c803323c0cbf032003c803f2
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c1016t⟩
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tl.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tr.values = true := by
  decide +kernel
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 23873795257
noncomputable def c1017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343cdcf34ccdc30700df3370013333cccf3c0030f0c0cf0f0300c1
noncomputable def c1017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03ffff2cfc8ff200cfcf2fcc8cf2ccc8c32f0c83323cc83f2
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1017t⟩
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  decide +kernel
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 23937795257
noncomputable def c1018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37fcdc0343cdcf37ccc0307cf000c0cf033330c1
noncomputable def c1018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff00ccc33f0cf3f23fcbf32ccc8f320fcbff2
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1018t⟩
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tl.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tr.values = true := by
  decide +kernel
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 24129795257
noncomputable def c1019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f370c1c0343cd3333ccc00c0cf0f3c00c1
noncomputable def c1019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcff2ffc8033fcc83f20ccb3323ccb3f2
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1019t⟩
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tl.values = true := by
  decide +kernel
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tr.values = true := by
  decide +kernel
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 24257795257
noncomputable def c1020tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x31004f3cf2574606c1e054000981f0f8150002607c0001c95d181b001cf2574606c0000000000c0000070000d31000054000380d073cf2574606c
noncomputable def c1020tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1cf80025f55c800005d16c7020000000cd558801e00097d5721cf8002577114f3e00095dc450000000d36076056000001c250078002577114000000310702
noncomputable def c1020tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 5909875001869) c1020tll c1020tlr
noncomputable def c1020trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x95d16d5c05600002572b8158000095cac00180000cd4f3cf3d745b3e09580a000009030001d745b3e0801cf5d16cf821cf3d745b3e09581c00000903
noncomputable def c1020trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xf8150095d1838158000095dcc00150095d1831e0540257460cf81c00025f5f1cf8095d16d5cf3e025745b571e07000097d7c056000025773
noncomputable def c1020tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2062212684631) c1020trl c1020trr
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 268143408174450) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x2572574400090000c0000), (unpackWindows 13 3 6 0x2056001580f3e01cf8001e03e054781500054f3cf1cf3c01cf0001c0000), c1020t⟩
theorem c1020tll_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tll.values = true := by
  decide +kernel
theorem c1020tlr_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tlr.values = true := by
  decide +kernel
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 5909875001869) c1020tll c1020tlr (by decide +kernel) c1020tll_closed c1020tlr_closed
theorem c1020trl_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020trl.values = true := by
  decide +kernel
theorem c1020trr_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020trr.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2062212684631) c1020trl c1020trr (by decide +kernel) c1020trl_closed c1020trr_closed
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 268143408174450) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 23048195277
noncomputable def c1021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff373cd3f370cdc3040cd0f340013333cccf3c003030c0cf030300c1
noncomputable def c1021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff00fc0ffffcb3f23fcb00ec3cbf3203cb332c0c83323cc83f2
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1021t⟩
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tl.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tr.values = true := by
  decide +kernel
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 23064195277
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30400cd000043001cc004300ccc0333030000c030300c3c030cc
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00fc00ff00038c00e000fc00f2303c8c03200f34003200cc803f2
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 23080195277
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37fcdc3043cdcf37ccc3007cf000c0cf033300c1
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffff200fb03e0fcb3f2ccc8f32fcc8ff2
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 23105795297
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcd0ccb3cdc3043cd3f34cccf333cf000c0cf0f0300c1
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffffcb003c0fc3f2cfc8cf23ccbf32f3c8ff2
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 23233795297
noncomputable def c1025tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf333c0c3333cf000c0c3033c0c0c
noncomputable def c1025tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8fcdff343cdc3040cdc3373cd
noncomputable def c1025tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1025tll c1025tlr
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03ff0033fcbff200fc3f233cbcf203cb3323ccbf32c3cb3f2
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1025t⟩
theorem c1025tll_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tll.values = true := by
  decide +kernel
theorem c1025tlr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tlr.values = true := by
  decide +kernel
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1025tll c1025tlr (by decide +kernel) c1025tll_closed c1025tlr_closed
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 23425795297
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334ccc03040cd33c0c0c00c0c30f0c3c0c
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff00300ff03f33cbcf20f3433203c83f2
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 23873795297
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcdcf34fcdf3370c133343cdf333c0c3330cf000c3c30f3c00c1
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc0ccff2ffcb03f0fc8cf2f3c8f320ccb332fccb3f2
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 23937795297
noncomputable def c1028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb3323f343cdcf37fcd0304cccf333cf000c0cf0f0330c1
noncomputable def c1028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ffc33c0ccc33c0ff3f23fcbcf2fcc8cf20fcbff2
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1028t⟩
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tl.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tr.values = true := by
  decide +kernel
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 24065795297
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff340c10f34fcdf030ccc00c0cf0f3c3ccc
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cf03f03fcff233cbcf20fcbff2
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 23105795457
noncomputable def c1030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f370c1f0343cd33f3cfc00c0cf0f3c00c1
noncomputable def c1030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcff2ffcb003fcc83f20ccb3323ccb3f2
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1030t⟩
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tl.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tr.values = true := by
  decide +kernel
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 23297795457
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37fcdf0343cdcf37cfc0307cf000c0cf033f30c1
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffff2000f0030fcb3f2ccc8f32fcc8ff2
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 23937795457
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37fcdf0343cdcf37cfc0307cf000c0cf033f30c1
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc0ccc33f0cf3f23fcbf32ccc8f320fcbff2
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 24065795457
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340c1f034cfc00c0cf0f3c3cfc
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fcff2ff343320fcbff2
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 23048195477
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdc0040c13337c3c00c3c3033c0cfc
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0fcbc0ec0fccf230cbc320ccbcf2
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 23080195477
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e03fc3320fc8c3ef0040c100c0cf033f03cd
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 23086595497
noncomputable def c1036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3f233fbc3f03043cd00c0cf033f0332
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1036t⟩
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  decide +kernel
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 23092995497
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd0cc8ffc03043c13fc0cfc00c0cf00fc03fc
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff33f83fe3ff8cff
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 23096195497
noncomputable def c1038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3f233fbc3f03043cd00c0cf033f0332
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1038t⟩
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  decide +kernel
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 23099395497
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10f34cfc00c0cf03fc0ffc
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0fffc3f33f83fe3ff80ff
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 23102595497
noncomputable def c1040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0fffc3f33f8ffe03fc33203043cd33f003033c0ff03ff03f2
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1040t⟩
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  decide +kernel
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 24385795457
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf370c130343cd03f30fc00c0cf0f3c00c1
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffcf0cfc303ff0030ccb3323cc83c3
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 24385795497
noncomputable def c1042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0cc83c330fc0c100c0cf003f03cd
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1042t⟩
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  decide +kernel
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 24520195217
noncomputable def c1043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3400d033400100c0c3033c00c1
noncomputable def c1043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c300fc0030cc800e03380c3
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1043t⟩
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tl.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tr.values = true := by
  decide +kernel
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 24523395217
noncomputable def c1044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff030c00e03383c300c80cd0f34cf000c0c300304332
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1044t⟩
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  decide +kernel
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 24526595217
noncomputable def c1045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0f0c03f000c00e03380c300c80cd0f34cf000c0c300304332
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1045t⟩
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  decide +kernel
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 24552195217
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3323f340320f340cdc3373cdc304c010304cf000c0c30f3c0c0d
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3f0c3c3cf0c03f030f0fec00f03e3cc803e03fb0c3
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 24555395217
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33230cbc323f343cdcf37fcd33340c1c304cf000c3c30f3c3ccd
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0fc0ff3f0c3c3cf0ffc3330c0fec3fb03e3ccbf3230fbcc3
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 24558595217
noncomputable def c1048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f83c330fc3cd00c0cf00304332
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1048t⟩
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  decide +kernel
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 25025795237
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f340c1c3043cdc030ccc00c0cf0f3c3ccc
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcff3ffcc0fffcc83f30ccb3323ccb3f3
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 25099395217
noncomputable def c1050tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03070c13037cf000c0c3033c0c01
noncomputable def c1050tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8fcdff343cdc334ccdf3373cd
noncomputable def c1050tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1050tll c1050tlr
noncomputable def c1050trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0cc0f3c3cc00eccc8f32fccb00e
noncomputable def c1050trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03ffff30fcf3f33fcc03f
noncomputable def c1050tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1050trl c1050trr
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1050t⟩
theorem c1050tll_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tll.values = true := by
  decide +kernel
theorem c1050tlr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tlr.values = true := by
  decide +kernel
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1050tll c1050tlr (by decide +kernel) c1050tll_closed c1050tlr_closed
theorem c1050trl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050trl.values = true := by
  decide +kernel
theorem c1050trr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050trr.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1050trl c1050trr (by decide +kernel) c1050trl_closed c1050trr_closed
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 25108995217
noncomputable def c1051t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff00fccc03ff00cc0332f003830f30c33400c13c03430f0000c0f030cc00403cd
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c1051t⟩
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051t.values = true := by
  decide +kernel
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 25131395217
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc323f37fcd0f34ccdf3373cdc304c010304cf000c3c30f3c3c0d
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0fc0ff3fcc3f3cfcfff333cf03ec0cff32ccc8f3200fbcf3
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 25140995217
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cd0cf34f3cdfc33430cd3c33403cd3c037300100304f0f0000c030f0fc3c3f00d
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303ffc0fff00fff3f3300fc00ff0cfcff0f300fcc30f3f00fbc0333c3ccf3f3
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 25160195217
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cbfcd30cb3cdf3343cd3f3700d03070c1f3c0030f0c0cf0c004ccd
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03fcff30fcf3f3ffcccf3f338033f03b3323ccbf32333bcf3
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 25163395217
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33200cb0323f343cdcf37fcd03340c1c304cf000c0c30f3c30cd
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff00fc0ff3fcc3f3cfcfff303ccccef33b00e3ccbf32303b0f3
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 25166595217
noncomputable def c1056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333230c83323f343cdcf37fcd33340c1c304cf000c3c30f3c3ccd
noncomputable def c1056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffffcf3f33fcf03ff3cf03333ccccefccbc0ef3383f3
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1056t⟩
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tl.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tr.values = true := by
  decide +kernel
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 25176195217
noncomputable def c1057tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0370c10037cf000c3c3033c00c1
noncomputable def c1057tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cb3cd3f34ccd0c3730d3c343cd
noncomputable def c1057tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1057tll c1057tlr
noncomputable def c1057trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcce00cfc0eccc8f323038cce
noncomputable def c1057trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03ff3f3c3cccf30fccff3
noncomputable def c1057tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1057trl c1057trr
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1057t⟩
theorem c1057tll_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tll.values = true := by
  decide +kernel
theorem c1057tlr_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tlr.values = true := by
  decide +kernel
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1057tll c1057tlr (by decide +kernel) c1057tll_closed c1057tlr_closed
theorem c1057trl_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057trl.values = true := by
  decide +kernel
theorem c1057trr_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057trr.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1057trl c1057trr (by decide +kernel) c1057trl_closed c1057trr_closed
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 25192195217
noncomputable def c1058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccbfcd30cb3cdf3343cd3f37c0d03070c1f3c0030f0c0cf0f004ccd
noncomputable def c1058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03fcff30fcf3f3ffcccf3f3fb033f0f8f32fcc8c3e33fbcf3
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1058t⟩
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tl.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tr.values = true := by
  decide +kernel
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 25195395217
noncomputable def c1059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3f3c0fccf3f0f8cfef3cfc32f3343cd0304030f0c0cf03334332
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1059t⟩
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  decide +kernel
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 25198595217
noncomputable def c1060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fcffe0cc8cfe030403033c0ff00f343f3
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1060t⟩
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  decide +kernel
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 25473795237
noncomputable def c1061tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf33c0cc0cf33000c000c030f0cc3c0c0cc
noncomputable def c1061tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc8c3cdf0f3403cdfcf3000c1c030703cd
noncomputable def c1061tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c1061tll c1061tlr
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03ffc3f3003ff03f3fffc803f330fcf3ff2f3fc83ff2c3fc8c332f0cc80ff233fc8fff2
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1061t⟩
theorem c1061tll_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tll.values = true := by
  decide +kernel
theorem c1061tlr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tlr.values = true := by
  decide +kernel
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c1061tll c1061tlr (by decide +kernel) c1061tll_closed c1061tlr_closed
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 25473795497
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10f34cfc00c0cf03fc0ffc
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fcfc3f03ffcff
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 1473835237
noncomputable def c1063tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f000fc303f00cfc330f0000c300300c3c0f0f0
noncomputable def c1063tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30030000cc00333ff003fc30ff00ffc0fff0
noncomputable def c1063tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c1063tlll c1063tllr
noncomputable def c1063tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3303cc30f3330ccc0330c0cc0c33003cc
noncomputable def c1063tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3030400c1c03043fcc03f330fcc33f333fcc
noncomputable def c1063tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c1063tlrl c1063tlrr
noncomputable def c1063tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c1063tll c1063tlr
noncomputable def c1063trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fcd0cf3733cd03f3703cdc3f04cfc100f34c3cd
noncomputable def c1063trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc83332ccccb03320ff373fcd00cc8c332
noncomputable def c1063trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1063trll c1063trlr
noncomputable def c1063trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc8c3f203fc803f233cc83f32cfccb03f2
noncomputable def c1063trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c3c0f0fc3c3c3f0303c0f0f0333c0f3f03
noncomputable def c1063trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1063trrl c1063trrr
noncomputable def c1063tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200498) c1063trl c1063trr
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c1063t⟩
theorem c1063tlll_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tlll.values = true := by
  decide +kernel
theorem c1063tllr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tllr.values = true := by
  decide +kernel
theorem c1063tll_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c1063tlll c1063tllr (by decide +kernel) c1063tlll_closed c1063tllr_closed
theorem c1063tlrl_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tlrl.values = true := by
  decide +kernel
theorem c1063tlrr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tlrr.values = true := by
  decide +kernel
theorem c1063tlr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c1063tlrl c1063tlrr (by decide +kernel) c1063tlrl_closed c1063tlrr_closed
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c1063tll c1063tlr (by decide +kernel) c1063tll_closed c1063tlr_closed
theorem c1063trll_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063trll.values = true := by
  decide +kernel
theorem c1063trlr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063trlr.values = true := by
  decide +kernel
theorem c1063trl_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1063trll c1063trlr (by decide +kernel) c1063trll_closed c1063trlr_closed
theorem c1063trrl_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063trrl.values = true := by
  decide +kernel
theorem c1063trrr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063trrr.values = true := by
  decide +kernel
theorem c1063trr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1063trrl c1063trrr (by decide +kernel) c1063trrl_closed c1063trrr_closed
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200498) c1063trl c1063trr (by decide +kernel) c1063trl_closed c1063trr_closed
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 2753835237
noncomputable def c1064tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33300cc30330c00c00033000c003303ff00cfc333f0cc3c00030c00c030f03c3c33ff0
noncomputable def c1064tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303c13030403c1003043fcccff3300c1c3f3333cc03f30c3cc00f3303cc0cf30cfcc
noncomputable def c1064tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c1064tll c1064tlr
noncomputable def c1064trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf320cccb3332c0cc8cfcd00cc8c33203f3433cdccf3703cdc3f0403cd30f370fcd
noncomputable def c1064trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0f03c3f0f0f0fc0f0f0333c0f3f0333fc80ff2c3fcb03f233cc803f230fc80f03
noncomputable def c1064tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200498) c1064trl c1064trr
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c1064t⟩
theorem c1064tll_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tll.values = true := by
  decide +kernel
theorem c1064tlr_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tlr.values = true := by
  decide +kernel
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c1064tll c1064tlr (by decide +kernel) c1064tll_closed c1064tlr_closed
theorem c1064trl_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064trl.values = true := by
  decide +kernel
theorem c1064trr_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064trr.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200498) c1064trl c1064trr (by decide +kernel) c1064trl_closed c1064trr_closed
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 4033835237
noncomputable def c1065t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f00fc80f0300cc803cd0cf34333200304c00c0c33030f0000c300303c3c0c0c1
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1065t⟩
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065t.values = true := by
  decide +kernel
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 7873835237
noncomputable def c1066tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x52d920144d51a5959000000032019a9438d3760089800354402274b655126a56e34dd844de000e2c0003d2d989000011a5b281135000050c000000006026a50000180000e000e241137c69b8b0
noncomputable def c1066tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x46e34b4f000198d100c0040e34b4f00116cc6748089d36c7aa001001c67480000e3440300016c90e08089d371a3d00000190e09135469b62900016cc68751350003629022601c68f4089806c7aa
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 465437) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x234dd2d98d2db8d071a5371b66201c40018000), (unpackWindows 4 3 5 0x22689a80040000), c1066t⟩
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tl.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tr.values = true := by
  decide +kernel
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 465437) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 11713835237
noncomputable def c1067tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33300cc30330c00c00033000c003303ff00cfc333f0cc3c00030c00c030f03c3c33ff0
noncomputable def c1067tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303cd3030403cd003043fcccff3300c1c3f3333cc03f30c3cc00f3303cc0cf30cfcc
noncomputable def c1067tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c1067tll c1067tlr
noncomputable def c1067trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc803f2c0fcb0f32cccc80f3233cc8c33200ccb0332c3f3433cdccf340fcd33f343332
noncomputable def c1067trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0f03c3f0f0f0fc0f0f0333c0f3f03cf00ccc030f00c0c03c3fc8cff2c300c0f03
noncomputable def c1067tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1067trl c1067trr
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 5 3 2 0x330ccc00), c1067t⟩
theorem c1067tll_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tll.values = true := by
  decide +kernel
theorem c1067tlr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tlr.values = true := by
  decide +kernel
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c1067tll c1067tlr (by decide +kernel) c1067tll_closed c1067tlr_closed
theorem c1067trl_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067trl.values = true := by
  decide +kernel
theorem c1067trr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067trr.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1067trl c1067trr (by decide +kernel) c1067trl_closed c1067trr_closed
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 14273835237
noncomputable def c1068tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33300ccc00333ff000030c00cccfc0f0f00cfc030f0000c30030cc3c03ff0
noncomputable def c1068tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fcc00304cfcc03f330fcc0ff30c3cc0cf3003cc0c33330ccc0f3333cc
noncomputable def c1068tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49356) c1068tll c1068tlr
noncomputable def c1068trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccb3332c0cc8cfcd00cc8c33203f3433cdccf3703cd3030403cd30f370fcd
noncomputable def c1068trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f3f33cff3f0333c0c3f0303cfccff203c0c0ff2c0fc8c3f2c3fcb0f03
noncomputable def c1068tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1068trl c1068trr
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c1068t⟩
theorem c1068tll_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tll.values = true := by
  decide +kernel
theorem c1068tlr_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tlr.values = true := by
  decide +kernel
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49356) c1068tll c1068tlr (by decide +kernel) c1068tll_closed c1068tlr_closed
theorem c1068trl_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068trl.values = true := by
  decide +kernel
theorem c1068trr_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068trr.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1068trl c1068trr (by decide +kernel) c1068trl_closed c1068trr_closed
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 16833835237
noncomputable def c1069tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cdf030403cd00304f0ccfc330c0c1f0033f0f03003030f0000c300303c3c030cc
noncomputable def c1069tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcffff3f03cfff3f203c0c3f3f0cfcbf33200fc83332fcf3403323ccc8f3f2
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1069t⟩
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tl.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tr.values = true := by
  decide +kernel
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 21953835237
noncomputable def c1070tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1c6c74003c6d98e80000000c8051550e36e64aab801c6762aae46719d8455538db99008a8003544455e38ce2c1157ce338b0000e000e2400000000180aa940000601155000050c455e000e2c008ac6d9544
noncomputable def c1070tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1138db35c0006636403001038db35c0045b31ada022b19b1ea80040071ada000038d900c0005b3a382455538cd9c40000064382022b19c6cf400046d9d214554000d8a408a8071b3d455438cd9c408a806c7aa
noncomputable def c1070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 95623965) c1070tl c1070tr
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x236cce361c6d38cc719db318ce201c40018000), (unpackWindows 4 3 5 0x22a8aa80040000), c1070t⟩
theorem c1070tl_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tl.values = true := by
  decide +kernel
theorem c1070tr_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tr.values = true := by
  decide +kernel
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 95623965) c1070tl c1070tr (by decide +kernel) c1070tl_closed c1070tr_closed
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 1473835257
noncomputable def c1071tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f3c03f03fc00f000c0c30f0c0cf0
noncomputable def c1071tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0f073c1c0340c13330fccc0070c1
noncomputable def c1071tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c1071tll c1071tlr
noncomputable def c1071trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3230c8332ccc8fcd33343cdcf37032
noncomputable def c1071trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330fcc0cf030c3cc03c3c83f2cfc8303
noncomputable def c1071tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1071trl c1071trr
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1071t⟩
theorem c1071tll_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tll.values = true := by
  decide +kernel
theorem c1071tlr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tlr.values = true := by
  decide +kernel
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c1071tll c1071tlr (by decide +kernel) c1071tll_closed c1071tlr_closed
theorem c1071trl_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071trl.values = true := by
  decide +kernel
theorem c1071trr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071trr.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1071trl c1071trr (by decide +kernel) c1071trl_closed c1071trr_closed
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 7873835257
noncomputable def c1072tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc030f0cccc0f330cfcc03c30cf0c0f030000c33030030c0fc30
noncomputable def c1072tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300c0f0333ff03ffc0300c3f3c333f03c3c03cf0cf3c0f3f0
noncomputable def c1072tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c1072tlll c1072tllr
noncomputable def c1072tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff333fcccf33033ccccf3030cccc3303f0c0cc33330ccfc303ccc
noncomputable def c1072tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0d30c34c3c133f04c00d00304c0c133004c30133c04ccc1
noncomputable def c1072tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49153) c1072tlrl c1072tlrr
noncomputable def c1072tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211980) c1072tll c1072tlr
noncomputable def c1072trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf34cfcd00f34c3cd0cf34cccd0f33430cd00334c0cdcc3373ccd
noncomputable def c1072trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3332ccccb3c3200cc8c332cc0c8cc32cff34c0320c0c83c32
noncomputable def c1072trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1072trll c1072trlr
noncomputable def c1072trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f300330fc80ff233fc80cf2333c800f20fccb3f32303c803f2
noncomputable def c1072trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f33c3f3f0300c3cc30fccc0c0f03cf00c03030cc0c3f03
noncomputable def c1072trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c1072trrl c1072trrr
noncomputable def c1072tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c1072trl c1072trr
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1072t⟩
theorem c1072tlll_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tlll.values = true := by
  decide +kernel
theorem c1072tllr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tllr.values = true := by
  decide +kernel
theorem c1072tll_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c1072tlll c1072tllr (by decide +kernel) c1072tlll_closed c1072tllr_closed
theorem c1072tlrl_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tlrl.values = true := by
  decide +kernel
theorem c1072tlrr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tlrr.values = true := by
  decide +kernel
theorem c1072tlr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49153) c1072tlrl c1072tlrr (by decide +kernel) c1072tlrl_closed c1072tlrr_closed
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211980) c1072tll c1072tlr (by decide +kernel) c1072tll_closed c1072tlr_closed
theorem c1072trll_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072trll.values = true := by
  decide +kernel
theorem c1072trlr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072trlr.values = true := by
  decide +kernel
theorem c1072trl_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1072trll c1072trlr (by decide +kernel) c1072trll_closed c1072trlr_closed
theorem c1072trrl_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072trrl.values = true := by
  decide +kernel
theorem c1072trrr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072trrr.values = true := by
  decide +kernel
theorem c1072trr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c1072trrl c1072trrr (by decide +kernel) c1072trrl_closed c1072trrr_closed
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c1072trl c1072trr (by decide +kernel) c1072trl_closed c1072trr_closed
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 10433835257
noncomputable def c1073tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1073tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3373c1c03730dcc040c13330fccc0070c1
noncomputable def c1073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1073tll c1073tlr
noncomputable def c1073trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c320ccb3323f3403233343cdcf37032
noncomputable def c1073trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330fcc0cf030c3cc03c3c83f2cfc8303
noncomputable def c1073tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1073trl c1073trr
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1073t⟩
theorem c1073tll_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tll.values = true := by
  decide +kernel
theorem c1073tlr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tlr.values = true := by
  decide +kernel
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1073tll c1073tlr (by decide +kernel) c1073tll_closed c1073tlr_closed
theorem c1073trl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073trl.values = true := by
  decide +kernel
theorem c1073trr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073trr.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1073trl c1073trr (by decide +kernel) c1073trl_closed c1073trr_closed
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 20673835257
noncomputable def c1074tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf03c3c00cf00f3c030f0000c330303c0c330f0
noncomputable def c1074tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0c3ffc3300cccc303ff00cfc333f03cfc33ff0
noncomputable def c1074tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c1074tlll c1074tllr
noncomputable def c1074tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10ff333fcc3000433cccc3303ccccf33333cc
noncomputable def c1074tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd30c34cf0d30334cfc13330403c130f04c00d
noncomputable def c1074tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49345) c1074tlrl c1074tlrr
noncomputable def c1074tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c1074tll c1074tlr
noncomputable def c1074trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcd03f34cfcd0ff3433cd3333403cd30f3733cd
noncomputable def c1074trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f32cccc80f3233cc8c3320c0cb303200cc83332
noncomputable def c1074trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1074trll c1074trlr
noncomputable def c1074trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0333fc83003cc00cc3f2303c8ccf200fc80ff2
noncomputable def c1074trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f00cfcc33f03cfc3f030cc0f330303c0f3f03
noncomputable def c1074trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211971) c1074trrl c1074trrr
noncomputable def c1074tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c1074trl c1074trr
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1074t⟩
theorem c1074tlll_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tlll.values = true := by
  decide +kernel
theorem c1074tllr_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tllr.values = true := by
  decide +kernel
theorem c1074tll_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c1074tlll c1074tllr (by decide +kernel) c1074tlll_closed c1074tllr_closed
theorem c1074tlrl_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tlrl.values = true := by
  decide +kernel
theorem c1074tlrr_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tlrr.values = true := by
  decide +kernel
theorem c1074tlr_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49345) c1074tlrl c1074tlrr (by decide +kernel) c1074tlrl_closed c1074tlrr_closed
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c1074tll c1074tlr (by decide +kernel) c1074tll_closed c1074tlr_closed
theorem c1074trll_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074trll.values = true := by
  decide +kernel
theorem c1074trlr_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074trlr.values = true := by
  decide +kernel
theorem c1074trl_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1074trll c1074trlr (by decide +kernel) c1074trll_closed c1074trlr_closed
theorem c1074trrl_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074trrl.values = true := by
  decide +kernel
theorem c1074trrr_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074trrr.values = true := by
  decide +kernel
theorem c1074trr_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211971) c1074trrl c1074trrr (by decide +kernel) c1074trrl_closed c1074trrr_closed
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c1074trl c1074trr (by decide +kernel) c1074trl_closed c1074trr_closed
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 200235277
noncomputable def c1075tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30337000100307300c000c330300c3c030cc
noncomputable def c1075tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c3303ccc0c03f2300c80332303c8c00e
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1075t⟩
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tl.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tr.values = true := by
  decide +kernel
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 203435277
noncomputable def c1076tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cc0c033300c0c33030f0000c03030cc0c330f0
noncomputable def c1076tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032c0f34c3cdc00c8c0cdc030400cdc033403cd
noncomputable def c1076tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1076tll c1076tlr
noncomputable def c1076trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00e00fcb03f230fcb00f2c0cc8c332003c8c0f2
noncomputable def c1076trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f03c3c0ccf030fc0f3303c0c0cc3030cc0c0f03
noncomputable def c1076tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 771) c1076trl c1076trr
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1076t⟩
theorem c1076tll_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tll.values = true := by
  decide +kernel
theorem c1076tlr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tlr.values = true := by
  decide +kernel
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1076tll c1076tlr (by decide +kernel) c1076tll_closed c1076tlr_closed
theorem c1076trl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trl.values = true := by
  decide +kernel
theorem c1076trr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trr.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 771) c1076trl c1076trr (by decide +kernel) c1076trl_closed c1076trr_closed
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 206635277
noncomputable def c1077tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x307300c0c33330cc0c3c330f0000c03030cc0c0300c
noncomputable def c1077tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33230f340032300c803cd0033700cd3033703cd
noncomputable def c1077tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c1077tll c1077tlr
noncomputable def c1077trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30003c0fc8c3f230038c0f230cc800f2c03c803f2
noncomputable def c1077trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f03c3c0ccf030fc0f3303c0c0cc3030cc0c0f03
noncomputable def c1077tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 771) c1077trl c1077trr
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1077t⟩
theorem c1077tll_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tll.values = true := by
  decide +kernel
theorem c1077tlr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tlr.values = true := by
  decide +kernel
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c1077tll c1077tlr (by decide +kernel) c1077tll_closed c1077tlr_closed
theorem c1077trl_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077trl.values = true := by
  decide +kernel
theorem c1077trr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077trr.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 771) c1077trl c1077trr (by decide +kernel) c1077trl_closed c1077trr_closed
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 213035277
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033430cc0030400cd0c3c0300c000c03030cc0c3300c
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c03030cc0f3303303c803f2300c80332003c8c00e
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 216235277
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcd30337300100004300100304300ccc0333030000c030300c3c030cc
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc0c0f033003803030cc0cc0f200fc80332000c8c032003c8000e
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 222635277
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03200304c0cd00f37300c000c330300c3c030cc
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c3303ccc0c3003303c803f23003b3003
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 229035277
noncomputable def c1081t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0c3303ccc0c03f200cc8c0f2300f803cd00304c0cdcc0300030cc0c030f00c330c032
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1081t⟩
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081t.values = true := by
  decide +kernel
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 232235277
noncomputable def c1082t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c033200fc8c03ecc00400c1000c030f00c33003cd
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1082t⟩
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082t.values = true := by
  decide +kernel
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 238635277
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3400c130337300c000c330300c3c030cc
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c3303ccc0cc03e00cc8c0f200fcb3003
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 245035277
noncomputable def c1084t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0300cc803f2300f800c1000c030f00c33003cd
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1084t⟩
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084t.values = true := by
  decide +kernel
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 248235277
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0c033e30cf803f200f340332300f80cc10030430c10c33000300c3c03cf00f3303cc1
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 2 3 2 0xc0), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 251435277
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cd300c800c130337c0cdcc030f00c000c330300c3c030cc
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30303c0cc03e0cc0f33030c3cb30f200cc8c0f2f03c803f2
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 254635277
noncomputable def c1087t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30c03f2300f80f030030403cd000c030f00c3300332
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1087t⟩
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 2) c1087t.values = true := by
  decide +kernel
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 1473835297
noncomputable def c1088tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c0330ff0ffc000c33c3cf000c0c3003c03f0
noncomputable def c1088tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf340cdc3343cdc3043c10f30fcc03073c1
noncomputable def c1088tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1088tll c1088tlr
noncomputable def c1088trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c3f2cfc80033cc80f200c8332cccb0f2
noncomputable def c1088trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfc03c30fcc0cf03003f30f
noncomputable def c1088tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1088trl c1088trr
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1088t⟩
theorem c1088tll_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tll.values = true := by
  decide +kernel
theorem c1088tlr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tlr.values = true := by
  decide +kernel
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1088tll c1088tlr (by decide +kernel) c1088tll_closed c1088tlr_closed
theorem c1088trl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088trl.values = true := by
  decide +kernel
theorem c1088trr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088trr.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1088trl c1088trr (by decide +kernel) c1088trl_closed c1088trr_closed
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
