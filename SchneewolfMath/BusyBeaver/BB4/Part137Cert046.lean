import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c3823M : Machine 4 := unpackMachine4 15486915217
noncomputable def c3823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0f8cf2f3cb0033cc8332cccb0c100c00c1f037f32
noncomputable def c3823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3823t⟩
theorem c3823t_closed : every (GhostNGram.checkLocal c3823M c3823S 1) c3823t.values = true := by
  decide +kernel
noncomputable def c3823 : VerifiedNonhalting4 := ⟨c3823M,
  GhostNGram.check_neverHalts c3823M c3823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3823t_closed)⟩
noncomputable def c3824M : Machine 4 := unpackMachine4 16446915217
noncomputable def c3824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff37c0d0f373cd03070c100c0cf0f3c0c0d
noncomputable def c3824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff03303ff0ff33cbcf2ccc8f32fccbc3e
noncomputable def c3824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3824tl c3824tr
noncomputable def c3824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3824t⟩
theorem c3824tl_closed : every (GhostNGram.checkLocal c3824M c3824S 1) c3824tl.values = true := by
  decide +kernel
theorem c3824tr_closed : every (GhostNGram.checkLocal c3824M c3824S 1) c3824tr.values = true := by
  decide +kernel
theorem c3824t_closed : every (GhostNGram.checkLocal c3824M c3824S 1) c3824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3824tl c3824tr (by decide +kernel) c3824tl_closed c3824tr_closed
noncomputable def c3824 : VerifiedNonhalting4 := ⟨c3824M,
  GhostNGram.check_neverHalts c3824M c3824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3824t_closed)⟩
noncomputable def c3825M : Machine 4 := unpackMachine4 15422931337
noncomputable def c3825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cc8cf2f0f80c100c000c3033c0d
noncomputable def c3825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3825t⟩
theorem c3825t_closed : every (GhostNGram.checkLocal c3825M c3825S 1) c3825t.values = true := by
  decide +kernel
noncomputable def c3825 : VerifiedNonhalting4 := ⟨c3825M,
  GhostNGram.check_neverHalts c3825M c3825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3825t_closed)⟩
noncomputable def c3826M : Machine 4 := unpackMachine4 15422931357
noncomputable def c3826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cc8cf2f0f800d00c0c0c0307c0d
noncomputable def c3826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3826t⟩
theorem c3826t_closed : every (GhostNGram.checkLocal c3826M c3826S 1) c3826t.values = true := by
  decide +kernel
noncomputable def c3826 : VerifiedNonhalting4 := ⟨c3826M,
  GhostNGram.check_neverHalts c3826M c3826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3826t_closed)⟩
noncomputable def c3827M : Machine 4 := unpackMachine4 15422931437
noncomputable def c3827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf037f0d3cf0c3c0cf00c13fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c3827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcfef0fbf3efff833233c8fcdf3343cdff34ff2
noncomputable def c3827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3827tl c3827tr
noncomputable def c3827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3827t⟩
theorem c3827tl_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827tl.values = true := by
  decide +kernel
theorem c3827tr_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827tr.values = true := by
  decide +kernel
theorem c3827t_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3827tl c3827tr (by decide +kernel) c3827tl_closed c3827tr_closed
noncomputable def c3827 : VerifiedNonhalting4 := ⟨c3827M,
  GhostNGram.check_neverHalts c3827M c3827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3827t_closed)⟩
noncomputable def c3828M : Machine 4 := unpackMachine4 15422931537
noncomputable def c3828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3343c1f037f0d3cf00fc00c03f030f00c1
noncomputable def c3828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff3fbffe33ffc3e0cc8cf23fcbf3e
noncomputable def c3828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3828tl c3828tr
noncomputable def c3828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3828t⟩
theorem c3828tl_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828tl.values = true := by
  decide +kernel
theorem c3828tr_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828tr.values = true := by
  decide +kernel
theorem c3828t_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3828tl c3828tr (by decide +kernel) c3828tl_closed c3828tr_closed
noncomputable def c3828 : VerifiedNonhalting4 := ⟨c3828M,
  GhostNGram.check_neverHalts c3828M c3828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3828t_closed)⟩
noncomputable def c3829M : Machine 4 := unpackMachine4 15422931557
noncomputable def c3829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf8cff0cc8cf2f0fbc0dfc34c3c00c033003040cd
noncomputable def c3829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3829t⟩
theorem c3829t_closed : every (GhostNGram.checkLocal c3829M c3829S 1) c3829t.values = true := by
  decide +kernel
noncomputable def c3829 : VerifiedNonhalting4 := ⟨c3829M,
  GhostNGram.check_neverHalts c3829M c3829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3829t_closed)⟩
noncomputable def c3830M : Machine 4 := unpackMachine4 15422939217
noncomputable def c3830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff33cbc320ccbc3e00c8c0df0340c100c00010034c32
noncomputable def c3830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3830t⟩
theorem c3830t_closed : every (GhostNGram.checkLocal c3830M c3830S 1) c3830t.values = true := by
  decide +kernel
noncomputable def c3830 : VerifiedNonhalting4 := ⟨c3830M,
  GhostNGram.check_neverHalts c3830M c3830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3830t_closed)⟩
noncomputable def c3831M : Machine 4 := unpackMachine4 15806947217
noncomputable def c3831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fc0c303ffc3e00f8c3efcf83323c37f0d30340300cc00c1f034cf2
noncomputable def c3831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3831t⟩
theorem c3831t_closed : every (GhostNGram.checkLocal c3831M c3831S 1) c3831t.values = true := by
  decide +kernel
noncomputable def c3831 : VerifiedNonhalting4 := ⟨c3831M,
  GhostNGram.check_neverHalts c3831M c3831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3831t_closed)⟩
noncomputable def c3832M : Machine 4 := unpackMachine4 16446947217
noncomputable def c3832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8cf2fc37ccdff34c0df0340c100c03f00f04f0d
noncomputable def c3832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffe03cc0ff3cfbf3e00f8c3ef0fbcfe
noncomputable def c3832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3832tl c3832tr
noncomputable def c3832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3832t⟩
theorem c3832tl_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832tl.values = true := by
  decide +kernel
theorem c3832tr_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832tr.values = true := by
  decide +kernel
theorem c3832t_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3832tl c3832tr (by decide +kernel) c3832tl_closed c3832tr_closed
noncomputable def c3832 : VerifiedNonhalting4 := ⟨c3832M,
  GhostNGram.check_neverHalts c3832M c3832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3832t_closed)⟩
noncomputable def c3833M : Machine 4 := unpackMachine4 15806955217
noncomputable def c3833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0dfc340c13037c0df004f0100c03303007f01
noncomputable def c3833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc03f30fc0fff0fbf3e33c803e30f80c3
noncomputable def c3833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3833tl c3833tr
noncomputable def c3833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3833t⟩
theorem c3833tl_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833tl.values = true := by
  decide +kernel
theorem c3833tr_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833tr.values = true := by
  decide +kernel
theorem c3833t_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3833tl c3833tr (by decide +kernel) c3833tl_closed c3833tr_closed
noncomputable def c3833 : VerifiedNonhalting4 := ⟨c3833M,
  GhostNGram.check_neverHalts c3833M c3833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3833t_closed)⟩
noncomputable def c3834M : Machine 4 := unpackMachine4 16446955217
noncomputable def c3834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff37f0df337c0dff04c0d3c37cc1fc040c1f0040300fc0c013c043c1
noncomputable def c3834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0ff33fcc3f03cc03f3cffcfe3cfbf3e30f8cf23fc803ef0fbffe
noncomputable def c3834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3834tl c3834tr
noncomputable def c3834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3834t⟩
theorem c3834tl_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834tl.values = true := by
  decide +kernel
theorem c3834tr_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834tr.values = true := by
  decide +kernel
theorem c3834t_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3834tl c3834tr (by decide +kernel) c3834tl_closed c3834tr_closed
noncomputable def c3834 : VerifiedNonhalting4 := ⟨c3834M,
  GhostNGram.check_neverHalts c3834M c3834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3834t_closed)⟩
noncomputable def c3835M : Machine 4 := unpackMachine4 15422971237
noncomputable def c3835tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc333c00cfc030f0ccfc0c0f0f0000c30030f00c3f0f0
noncomputable def c3835tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd0ccf4f33dfccf4f03df0304f0c1fc307f03d
noncomputable def c3835tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c3835tll c3835tlr
noncomputable def c3835trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f830f2fc3c8f03e00cc8f3320cff4f3fdfcff7f332
noncomputable def c3835trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcff033fc3cff3f3fcf0ff3ccfbf33e0c3fff0ff
noncomputable def c3835tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c3835trl c3835trr
noncomputable def c3835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c3835tl c3835tr
noncomputable def c3835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c3835t⟩
theorem c3835tll_closed : every (GhostNGram.checkLocal c3835M c3835S 2) c3835tll.values = true := by
  decide +kernel
theorem c3835tlr_closed : every (GhostNGram.checkLocal c3835M c3835S 2) c3835tlr.values = true := by
  decide +kernel
theorem c3835tl_closed : every (GhostNGram.checkLocal c3835M c3835S 2) c3835tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c3835tll c3835tlr (by decide +kernel) c3835tll_closed c3835tlr_closed
theorem c3835trl_closed : every (GhostNGram.checkLocal c3835M c3835S 2) c3835trl.values = true := by
  decide +kernel
theorem c3835trr_closed : every (GhostNGram.checkLocal c3835M c3835S 2) c3835trr.values = true := by
  decide +kernel
theorem c3835tr_closed : every (GhostNGram.checkLocal c3835M c3835S 2) c3835tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c3835trl c3835trr (by decide +kernel) c3835trl_closed c3835trr_closed
theorem c3835t_closed : every (GhostNGram.checkLocal c3835M c3835S 2) c3835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c3835tl c3835tr (by decide +kernel) c3835tl_closed c3835tr_closed
noncomputable def c3835 : VerifiedNonhalting4 := ⟨c3835M,
  GhostNGram.check_neverHalts c3835M c3835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3835t_closed)⟩
noncomputable def c3836M : Machine 4 := unpackMachine4 15422971277
noncomputable def c3836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cfdf3f703203070c100c3c30f033c3d
noncomputable def c3836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff3cbc3e33fff320ccb3323cc8cf2
noncomputable def c3836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3836tl c3836tr
noncomputable def c3836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3836t⟩
theorem c3836tl_closed : every (GhostNGram.checkLocal c3836M c3836S 1) c3836tl.values = true := by
  decide +kernel
theorem c3836tr_closed : every (GhostNGram.checkLocal c3836M c3836S 1) c3836tr.values = true := by
  decide +kernel
theorem c3836t_closed : every (GhostNGram.checkLocal c3836M c3836S 1) c3836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3836tl c3836tr (by decide +kernel) c3836tl_closed c3836tr_closed
noncomputable def c3836 : VerifiedNonhalting4 := ⟨c3836M,
  GhostNGram.check_neverHalts c3836M c3836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3836t_closed)⟩
noncomputable def c3837M : Machine 4 := unpackMachine4 15422971337
noncomputable def c3837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff33cbcfd0ccbc3ef0f7c0c030400c00c3c303030cfd
noncomputable def c3837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3837t⟩
theorem c3837t_closed : every (GhostNGram.checkLocal c3837M c3837S 1) c3837t.values = true := by
  decide +kernel
noncomputable def c3837 : VerifiedNonhalting4 := ⟨c3837M,
  GhostNGram.check_neverHalts c3837M c3837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3837t_closed)⟩
noncomputable def c3838M : Machine 4 := unpackMachine4 15422971377
noncomputable def c3838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30f833233cbc3e33f4c3df0f7c0c00c3c300307cfd
noncomputable def c3838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3838t⟩
theorem c3838t_closed : every (GhostNGram.checkLocal c3838M c3838S 1) c3838t.values = true := by
  decide +kernel
noncomputable def c3838 : VerifiedNonhalting4 := ⟨c3838M,
  GhostNGram.check_neverHalts c3838M c3838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3838t_closed)⟩
noncomputable def c3839M : Machine 4 := unpackMachine4 15422971397
noncomputable def c3839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f7c0100c3c30f0300c1
noncomputable def c3839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f33c8c3ef0fbc3f
noncomputable def c3839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3839tl c3839tr
noncomputable def c3839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3839t⟩
theorem c3839tl_closed : every (GhostNGram.checkLocal c3839M c3839S 1) c3839tl.values = true := by
  decide +kernel
theorem c3839tr_closed : every (GhostNGram.checkLocal c3839M c3839S 1) c3839tr.values = true := by
  decide +kernel
theorem c3839t_closed : every (GhostNGram.checkLocal c3839M c3839S 1) c3839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3839tl c3839tr (by decide +kernel) c3839tl_closed c3839tr_closed
noncomputable def c3839 : VerifiedNonhalting4 := ⟨c3839M,
  GhostNGram.check_neverHalts c3839M c3839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3839t_closed)⟩
noncomputable def c3840M : Machine 4 := unpackMachine4 15422971457
noncomputable def c3840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3e0cc8cf2f0f8cfd30f7c3df004030f0c3c3c0307cfd
noncomputable def c3840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3840t⟩
theorem c3840t_closed : every (GhostNGram.checkLocal c3840M c3840S 1) c3840t.values = true := by
  decide +kernel
noncomputable def c3840 : VerifiedNonhalting4 := ⟨c3840M,
  GhostNGram.check_neverHalts c3840M c3840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3840t_closed)⟩
noncomputable def c3841M : Machine 4 := unpackMachine4 15422971537
noncomputable def c3841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf07c3d3ff3ffc0304cfcf3f03f000c3c30f0f03fc
noncomputable def c3841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff8cfff3fcff2f0f8332f3f7ffd33cbcfe
noncomputable def c3841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3841tl c3841tr
noncomputable def c3841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3841t⟩
theorem c3841tl_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841tl.values = true := by
  decide +kernel
theorem c3841tr_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841tr.values = true := by
  decide +kernel
theorem c3841t_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3841tl c3841tr (by decide +kernel) c3841tl_closed c3841tr_closed
noncomputable def c3841 : VerifiedNonhalting4 := ⟨c3841M,
  GhostNGram.check_neverHalts c3841M c3841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3841t_closed)⟩
noncomputable def c3842M : Machine 4 := unpackMachine4 15422971577
noncomputable def c3842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8cfdf3f40c100c3c30f0f3c3d
noncomputable def c3842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c3842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3842tl c3842tr
noncomputable def c3842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3842t⟩
theorem c3842tl_closed : every (GhostNGram.checkLocal c3842M c3842S 1) c3842tl.values = true := by
  decide +kernel
theorem c3842tr_closed : every (GhostNGram.checkLocal c3842M c3842S 1) c3842tr.values = true := by
  decide +kernel
theorem c3842t_closed : every (GhostNGram.checkLocal c3842M c3842S 1) c3842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3842tl c3842tr (by decide +kernel) c3842tl_closed c3842tr_closed
noncomputable def c3842 : VerifiedNonhalting4 := ⟨c3842M,
  GhostNGram.check_neverHalts c3842M c3842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3842t_closed)⟩
noncomputable def c3843M : Machine 4 := unpackMachine4 15422979217
noncomputable def c3843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30fbc3e03ffc3d0cc80c100c3c0130f4cf2
noncomputable def c3843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3843t⟩
theorem c3843t_closed : every (GhostNGram.checkLocal c3843M c3843S 1) c3843t.values = true := by
  decide +kernel
noncomputable def c3843 : VerifiedNonhalting4 := ⟨c3843M,
  GhostNGram.check_neverHalts c3843M c3843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3843t_closed)⟩
noncomputable def c3844M : Machine 4 := unpackMachine4 16126995217
noncomputable def c3844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40c100c3c30f004c3d
noncomputable def c3844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33ffc3333c8c3ef0fbc3f
noncomputable def c3844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3844tl c3844tr
noncomputable def c3844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3844t⟩
theorem c3844tl_closed : every (GhostNGram.checkLocal c3844M c3844S 1) c3844tl.values = true := by
  decide +kernel
theorem c3844tr_closed : every (GhostNGram.checkLocal c3844M c3844S 1) c3844tr.values = true := by
  decide +kernel
theorem c3844t_closed : every (GhostNGram.checkLocal c3844M c3844S 1) c3844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3844tl c3844tr (by decide +kernel) c3844tl_closed c3844tr_closed
noncomputable def c3844 : VerifiedNonhalting4 := ⟨c3844M,
  GhostNGram.check_neverHalts c3844M c3844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3844t_closed)⟩
noncomputable def c3845M : Machine 4 := unpackMachine4 15423011237
noncomputable def c3845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3e33fccf23ccbf32f3c8332c307c3df330030c030ccc0307332
noncomputable def c3845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3845t⟩
theorem c3845t_closed : every (GhostNGram.checkLocal c3845M c3845S 1) c3845t.values = true := by
  decide +kernel
noncomputable def c3845 : VerifiedNonhalting4 := ⟨c3845M,
  GhostNGram.check_neverHalts c3845M c3845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3845t_closed)⟩
noncomputable def c3846M : Machine 4 := unpackMachine4 15423011257
noncomputable def c3846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3dc3f40c10f0703d3fc0ccc00c0cf00fc0fcc
noncomputable def c3846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffc3ef3fbffe0cc8cf20ff73fdfff4ff2
noncomputable def c3846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3846tl c3846tr
noncomputable def c3846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3846t⟩
theorem c3846tl_closed : every (GhostNGram.checkLocal c3846M c3846S 1) c3846tl.values = true := by
  decide +kernel
theorem c3846tr_closed : every (GhostNGram.checkLocal c3846M c3846S 1) c3846tr.values = true := by
  decide +kernel
theorem c3846t_closed : every (GhostNGram.checkLocal c3846M c3846S 1) c3846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3846tl c3846tr (by decide +kernel) c3846tl_closed c3846tr_closed
noncomputable def c3846 : VerifiedNonhalting4 := ⟨c3846M,
  GhostNGram.check_neverHalts c3846M c3846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3846t_closed)⟩
noncomputable def c3847M : Machine 4 := unpackMachine4 15423011337
noncomputable def c3847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e33fc33233cbc3e0307c3d00c030c3333f3d
noncomputable def c3847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3847t⟩
theorem c3847t_closed : every (GhostNGram.checkLocal c3847M c3847S 1) c3847t.values = true := by
  decide +kernel
noncomputable def c3847 : VerifiedNonhalting4 := ⟨c3847M,
  GhostNGram.check_neverHalts c3847M c3847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3847t_closed)⟩
noncomputable def c3848M : Machine 4 := unpackMachine4 15423011357
noncomputable def c3848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d0cf7f3d3f300c100c00f033303c1
noncomputable def c3848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff3fbffe33ffc3e0cc8cf23fcbf3e
noncomputable def c3848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3848tl c3848tr
noncomputable def c3848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3848t⟩
theorem c3848tl_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848tl.values = true := by
  decide +kernel
theorem c3848tr_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848tr.values = true := by
  decide +kernel
theorem c3848t_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3848tl c3848tr (by decide +kernel) c3848tl_closed c3848tr_closed
noncomputable def c3848 : VerifiedNonhalting4 := ⟨c3848M,
  GhostNGram.check_neverHalts c3848M c3848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3848t_closed)⟩
noncomputable def c3849M : Machine 4 := unpackMachine4 15423011437
noncomputable def c3849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c3849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3e33fc332f0f4cfdf3f4cf2
noncomputable def c3849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3849tl c3849tr
noncomputable def c3849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3849t⟩
theorem c3849tl_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849tl.values = true := by
  decide +kernel
theorem c3849tr_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849tr.values = true := by
  decide +kernel
theorem c3849t_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3849tl c3849tr (by decide +kernel) c3849tl_closed c3849tr_closed
noncomputable def c3849 : VerifiedNonhalting4 := ⟨c3849M,
  GhostNGram.check_neverHalts c3849M c3849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3849t_closed)⟩
noncomputable def c3850M : Machine 4 := unpackMachine4 15423011497
noncomputable def c3850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40c130f7cfc00c00fc33f3c01
noncomputable def c3850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f33c8c3ef0fbc3f
noncomputable def c3850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3850tl c3850tr
noncomputable def c3850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3850t⟩
theorem c3850tl_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850tl.values = true := by
  decide +kernel
theorem c3850tr_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850tr.values = true := by
  decide +kernel
theorem c3850t_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3850tl c3850tr (by decide +kernel) c3850tl_closed c3850tr_closed
noncomputable def c3850 : VerifiedNonhalting4 := ⟨c3850M,
  GhostNGram.check_neverHalts c3850M c3850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3850t_closed)⟩
noncomputable def c3851M : Machine 4 := unpackMachine4 15423011537
noncomputable def c3851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03043c1f0f43fc00c03f033f0ffc
noncomputable def c3851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33ffc3e0cc8cf23fcbcfe
noncomputable def c3851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3851tl c3851tr
noncomputable def c3851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3851t⟩
theorem c3851tl_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851tl.values = true := by
  decide +kernel
theorem c3851tr_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851tr.values = true := by
  decide +kernel
theorem c3851t_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3851tl c3851tr (by decide +kernel) c3851tl_closed c3851tr_closed
noncomputable def c3851 : VerifiedNonhalting4 := ⟨c3851M,
  GhostNGram.check_neverHalts c3851M c3851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3851t_closed)⟩
noncomputable def c3852M : Machine 4 := unpackMachine4 15423011557
noncomputable def c3852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f07c3df3f4ffc00c03f033f00c1
noncomputable def c3852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33ffc3e0cc8cf23fcbcfe
noncomputable def c3852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3852tl c3852tr
noncomputable def c3852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3852t⟩
theorem c3852tl_closed : every (GhostNGram.checkLocal c3852M c3852S 1) c3852tl.values = true := by
  decide +kernel
theorem c3852tr_closed : every (GhostNGram.checkLocal c3852M c3852S 1) c3852tr.values = true := by
  decide +kernel
theorem c3852t_closed : every (GhostNGram.checkLocal c3852M c3852S 1) c3852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3852tl c3852tr (by decide +kernel) c3852tl_closed c3852tr_closed
noncomputable def c3852 : VerifiedNonhalting4 := ⟨c3852M,
  GhostNGram.check_neverHalts c3852M c3852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3852t_closed)⟩
noncomputable def c3853M : Machine 4 := unpackMachine4 15423019217
noncomputable def c3853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff7c3d00c00c10f04cfd
noncomputable def c3853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33ffc3e0cc8cf23fcbcfe
noncomputable def c3853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3853tl c3853tr
noncomputable def c3853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3853t⟩
theorem c3853tl_closed : every (GhostNGram.checkLocal c3853M c3853S 1) c3853tl.values = true := by
  decide +kernel
theorem c3853tr_closed : every (GhostNGram.checkLocal c3853M c3853S 1) c3853tr.values = true := by
  decide +kernel
theorem c3853t_closed : every (GhostNGram.checkLocal c3853M c3853S 1) c3853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3853tl c3853tr (by decide +kernel) c3853tl_closed c3853tr_closed
noncomputable def c3853 : VerifiedNonhalting4 := ⟨c3853M,
  GhostNGram.check_neverHalts c3853M c3853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3853t_closed)⟩
noncomputable def c3854M : Machine 4 := unpackMachine4 15807027217
noncomputable def c3854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33233cbcfd3ff7ffdf0f7f3d00c03300304cfd
noncomputable def c3854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3fffffe0f0ccfff3f83fef0fbf3e33f8ffe
noncomputable def c3854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3854tl c3854tr
noncomputable def c3854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3854t⟩
theorem c3854tl_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854tl.values = true := by
  decide +kernel
theorem c3854tr_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854tr.values = true := by
  decide +kernel
theorem c3854t_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3854tl c3854tr (by decide +kernel) c3854tl_closed c3854tr_closed
noncomputable def c3854 : VerifiedNonhalting4 := ⟨c3854M,
  GhostNGram.check_neverHalts c3854M c3854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3854t_closed)⟩
noncomputable def c3855M : Machine 4 := unpackMachine4 16447027217
noncomputable def c3855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33233cbcfd3ff7ffd0f07c3d00c03f00304cfd
noncomputable def c3855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff0ff8ffef0f8cfef3fbffe
noncomputable def c3855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3855tl c3855tr
noncomputable def c3855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3855t⟩
theorem c3855tl_closed : every (GhostNGram.checkLocal c3855M c3855S 1) c3855tl.values = true := by
  decide +kernel
theorem c3855tr_closed : every (GhostNGram.checkLocal c3855M c3855S 1) c3855tr.values = true := by
  decide +kernel
theorem c3855t_closed : every (GhostNGram.checkLocal c3855M c3855S 1) c3855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3855tl c3855tr (by decide +kernel) c3855tl_closed c3855tr_closed
noncomputable def c3855 : VerifiedNonhalting4 := ⟨c3855M,
  GhostNGram.check_neverHalts c3855M c3855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3855t_closed)⟩
noncomputable def c3856M : Machine 4 := unpackMachine4 18046883257
noncomputable def c3856tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00c8f0c1fc3070001000c3c030f003000c1
noncomputable def c3856tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf8333ecccf830f23c0cbf03200cc8f03e
noncomputable def c3856tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c3856tll c3856tlr
noncomputable def c3856tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3ff3cff3f3ffccffcc3fc0cff0f3fff33fcccfcf33f3c0fff0033c30ff0c30ccfc30ff
noncomputable def c3856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c3856tl c3856tr
noncomputable def c3856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c3856t⟩
theorem c3856tll_closed : every (GhostNGram.checkLocal c3856M c3856S 2) c3856tll.values = true := by
  decide +kernel
theorem c3856tlr_closed : every (GhostNGram.checkLocal c3856M c3856S 2) c3856tlr.values = true := by
  decide +kernel
theorem c3856tl_closed : every (GhostNGram.checkLocal c3856M c3856S 2) c3856tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c3856tll c3856tlr (by decide +kernel) c3856tll_closed c3856tlr_closed
theorem c3856tr_closed : every (GhostNGram.checkLocal c3856M c3856S 2) c3856tr.values = true := by
  decide +kernel
theorem c3856t_closed : every (GhostNGram.checkLocal c3856M c3856S 2) c3856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c3856tl c3856tr (by decide +kernel) c3856tl_closed c3856tr_closed
noncomputable def c3856 : VerifiedNonhalting4 := ⟨c3856M,
  GhostNGram.check_neverHalts c3856M c3856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3856t_closed)⟩
noncomputable def c3857M : Machine 4 := unpackMachine4 18046883457
noncomputable def c3857tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333e3ccfbc03e00cc830f23c0f800c13c307c03c000c3c030cc007f0c1
noncomputable def c3857tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3fffcff0c3fc0cff0f3fc333f3ccfff0c3fc00cf0c33c0fff33f
noncomputable def c3857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c3857tl c3857tr
noncomputable def c3857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c3857t⟩
theorem c3857tl_closed : every (GhostNGram.checkLocal c3857M c3857S 2) c3857tl.values = true := by
  decide +kernel
theorem c3857tr_closed : every (GhostNGram.checkLocal c3857M c3857S 2) c3857tr.values = true := by
  decide +kernel
theorem c3857t_closed : every (GhostNGram.checkLocal c3857M c3857S 2) c3857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c3857tl c3857tr (by decide +kernel) c3857tl_closed c3857tr_closed
noncomputable def c3857 : VerifiedNonhalting4 := ⟨c3857M,
  GhostNGram.check_neverHalts c3857M c3857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3857t_closed)⟩
noncomputable def c3858M : Machine 4 := unpackMachine4 18110883217
noncomputable def c3858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc03f0ffc320cc80c100c300130c8cf2
noncomputable def c3858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3858t⟩
theorem c3858t_closed : every (GhostNGram.checkLocal c3858M c3858S 1) c3858t.values = true := by
  decide +kernel
noncomputable def c3858 : VerifiedNonhalting4 := ⟨c3858M,
  GhostNGram.check_neverHalts c3858M c3858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3858t_closed)⟩
noncomputable def c3859M : Machine 4 := unpackMachine4 18366883237
noncomputable def c3859tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ccfc0c0cf03333000c30300cc30f0
noncomputable def c3859tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0cc8cf23fc8fc10304cc1f307fc1
noncomputable def c3859tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c3859tll c3859tlr
noncomputable def c3859trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3fc0c0c3f30fffe3cfbf3ef3fbc03
noncomputable def c3859trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0fff0fcf3ffcfccff
noncomputable def c3859tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c3859trl c3859trr
noncomputable def c3859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c3859tl c3859tr
noncomputable def c3859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3859t⟩
theorem c3859tll_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859tll.values = true := by
  decide +kernel
theorem c3859tlr_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859tlr.values = true := by
  decide +kernel
theorem c3859tl_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c3859tll c3859tlr (by decide +kernel) c3859tll_closed c3859tlr_closed
theorem c3859trl_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859trl.values = true := by
  decide +kernel
theorem c3859trr_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859trr.values = true := by
  decide +kernel
theorem c3859tr_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c3859trl c3859trr (by decide +kernel) c3859trl_closed c3859trr_closed
theorem c3859t_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c3859tl c3859tr (by decide +kernel) c3859tl_closed c3859tr_closed
noncomputable def c3859 : VerifiedNonhalting4 := ⟨c3859M,
  GhostNGram.check_neverHalts c3859M c3859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3859t_closed)⟩
noncomputable def c3860M : Machine 4 := unpackMachine4 18366883337
noncomputable def c3860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc03f0fc0c10cc8c0c00c000cf030cf2
noncomputable def c3860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3860t⟩
theorem c3860t_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860t.values = true := by
  decide +kernel
noncomputable def c3860 : VerifiedNonhalting4 := ⟨c3860M,
  GhostNGram.check_neverHalts c3860M c3860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3860t_closed)⟩
noncomputable def c3861M : Machine 4 := unpackMachine4 18366883377
noncomputable def c3861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e0cc8cf200f8f0cfc30c0c00c0330f0300c1
noncomputable def c3861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcf3ffcfc0fff30cc3ff00ff03030fc3f
noncomputable def c3861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3861tl c3861tr
noncomputable def c3861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3861t⟩
theorem c3861tl_closed : every (GhostNGram.checkLocal c3861M c3861S 1) c3861tl.values = true := by
  decide +kernel
theorem c3861tr_closed : every (GhostNGram.checkLocal c3861M c3861S 1) c3861tr.values = true := by
  decide +kernel
theorem c3861t_closed : every (GhostNGram.checkLocal c3861M c3861S 1) c3861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3861tl c3861tr (by decide +kernel) c3861tl_closed c3861tr_closed
noncomputable def c3861 : VerifiedNonhalting4 := ⟨c3861M,
  GhostNGram.check_neverHalts c3861M c3861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3861t_closed)⟩
noncomputable def c3862M : Machine 4 := unpackMachine4 18366883397
noncomputable def c3862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fc03f300fc0330ffc3e0cc8cf2f0300300030c0c0304003
noncomputable def c3862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3862t⟩
theorem c3862t_closed : every (GhostNGram.checkLocal c3862M c3862S 1) c3862t.values = true := by
  decide +kernel
noncomputable def c3862 : VerifiedNonhalting4 := ⟨c3862M,
  GhostNGram.check_neverHalts c3862M c3862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3862t_closed)⟩
noncomputable def c3863M : Machine 4 := unpackMachine4 18366883457
noncomputable def c3863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ffc3ef00fc3f33c80c10ccbc3c00c0c3cf004c3e
noncomputable def c3863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3863t⟩
theorem c3863t_closed : every (GhostNGram.checkLocal c3863M c3863S 1) c3863t.values = true := by
  decide +kernel
noncomputable def c3863 : VerifiedNonhalting4 := ⟨c3863M,
  GhostNGram.check_neverHalts c3863M c3863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3863t_closed)⟩
noncomputable def c3864M : Machine 4 := unpackMachine4 18366883537
noncomputable def c3864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3043c10ff0ffcfff00fc33f0c3c00c03f0f0f3cfc
noncomputable def c3864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfff3fbffe33c8ff2f0fbc03
noncomputable def c3864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3864tl c3864tr
noncomputable def c3864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3864t⟩
theorem c3864tl_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864tl.values = true := by
  decide +kernel
theorem c3864tr_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864tr.values = true := by
  decide +kernel
theorem c3864t_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3864tl c3864tr (by decide +kernel) c3864tl_closed c3864tr_closed
noncomputable def c3864 : VerifiedNonhalting4 := ⟨c3864M,
  GhostNGram.check_neverHalts c3864M c3864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3864t_closed)⟩
noncomputable def c3865M : Machine 4 := unpackMachine4 18366883577
noncomputable def c3865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f8cfef0f8cf23fcbf3e0304f3cfcf0c3c00c0330f0f0332
noncomputable def c3865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffc3c3ff0ff03fffbc03f30fc3f
noncomputable def c3865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3865tl c3865tr
noncomputable def c3865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3865t⟩
theorem c3865tl_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865tl.values = true := by
  decide +kernel
theorem c3865tr_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865tr.values = true := by
  decide +kernel
theorem c3865t_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3865tl c3865tr (by decide +kernel) c3865tl_closed c3865tr_closed
noncomputable def c3865 : VerifiedNonhalting4 := ⟨c3865M,
  GhostNGram.check_neverHalts c3865M c3865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3865t_closed)⟩
noncomputable def c3866M : Machine 4 := unpackMachine4 18366883597
noncomputable def c3866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff00cc3f03fc33233cbc3c00c0c3c0307c3e
noncomputable def c3866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3866t⟩
theorem c3866t_closed : every (GhostNGram.checkLocal c3866M c3866S 1) c3866t.values = true := by
  decide +kernel
noncomputable def c3866 : VerifiedNonhalting4 := ⟨c3866M,
  GhostNGram.check_neverHalts c3866M c3866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3866t_closed)⟩
noncomputable def c3867M : Machine 4 := unpackMachine4 18686899217
noncomputable def c3867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c8ccdf33403203070c100c3c30000700d
noncomputable def c3867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3ef0cfc3ffcc8cf20ccb3323ccbcf2
noncomputable def c3867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3867tl c3867tr
noncomputable def c3867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3867t⟩
theorem c3867tl_closed : every (GhostNGram.checkLocal c3867M c3867S 1) c3867tl.values = true := by
  decide +kernel
theorem c3867tr_closed : every (GhostNGram.checkLocal c3867M c3867S 1) c3867tr.values = true := by
  decide +kernel
theorem c3867t_closed : every (GhostNGram.checkLocal c3867M c3867S 1) c3867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3867tl c3867tr (by decide +kernel) c3867tl_closed c3867tr_closed
noncomputable def c3867 : VerifiedNonhalting4 := ⟨c3867M,
  GhostNGram.check_neverHalts c3867M c3867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3867t_closed)⟩
noncomputable def c3868M : Machine 4 := unpackMachine4 18686915217
noncomputable def c3868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32f334332cccb0c100c3c300304ccd
noncomputable def c3868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc0ffc3f33fcc3333cbcf2f0fbc33
noncomputable def c3868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3868tl c3868tr
noncomputable def c3868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3868t⟩
theorem c3868tl_closed : every (GhostNGram.checkLocal c3868M c3868S 1) c3868tl.values = true := by
  decide +kernel
theorem c3868tr_closed : every (GhostNGram.checkLocal c3868M c3868S 1) c3868tr.values = true := by
  decide +kernel
theorem c3868t_closed : every (GhostNGram.checkLocal c3868M c3868S 1) c3868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3868tl c3868tr (by decide +kernel) c3868tl_closed c3868tr_closed
noncomputable def c3868 : VerifiedNonhalting4 := ⟨c3868M,
  GhostNGram.check_neverHalts c3868M c3868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3868t_closed)⟩
noncomputable def c3869M : Machine 4 := unpackMachine4 18686939217
noncomputable def c3869tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3cea000ec94000421081d00016c6207400042102010000000060275480001800000000c8040006310201
noncomputable def c3869tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b5f88420f5ef7c21083d01db88420f4ed7c21083d000f08420d4003e21083501db08420f5af7c21083d
noncomputable def c3869tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2146007268133) c3869tlll c3869tllr
noncomputable def c3869tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x18810e08000006438200010810e080798076c556bde3b63135ef78ed8c4d7be601db155ef7db1883d3b5f6c620f5af7db1883d6bdf8c420f5ef7e21083d01db8c420f4ed7e31083d7bdf8c420f40038ed8c4d
noncomputable def c3869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1853246998589) c3869tll c3869tlr
noncomputable def c3869trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6bdf0841f08076c2107c23b5f0841f08003e2106927bde00016380038003692000f0841a48003e310692
noncomputable def c3869trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7bdf8c41f08ed7e3107c26bdf8c41f09ef7e2107c201db8841f08ed7e2107c26bdf8841f08076e3107c2
noncomputable def c3869trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128091350978) c3869trll c3869trlr
noncomputable def c3869trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7bde002e6fc003800b9b76bde002e6fc0798000aaf3cea000120df3a80004837be60002abdaf78ed87e27bde01d9f88ed78ed87e27bde000df68ed7db187c26bdf6c61f09ef7db187c26bde01d9f89ef78ed87e2
noncomputable def c3869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31905122242) c3869trl c3869trr
noncomputable def c3869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31809602958) c3869tl c3869tr
noncomputable def c3869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xb6303b6003b6310c42108400018000), (unpackWindows 10 3 5 0x1f3a9e757be603cdef7b5ef3b5e03b40038000), c3869t⟩
theorem c3869tlll_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869tlll.values = true := by
  decide +kernel
theorem c3869tllr_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869tllr.values = true := by
  decide +kernel
theorem c3869tll_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2146007268133) c3869tlll c3869tllr (by decide +kernel) c3869tlll_closed c3869tllr_closed
theorem c3869tlr_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869tlr.values = true := by
  decide +kernel
theorem c3869tl_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1853246998589) c3869tll c3869tlr (by decide +kernel) c3869tll_closed c3869tlr_closed
theorem c3869trll_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869trll.values = true := by
  decide +kernel
theorem c3869trlr_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869trlr.values = true := by
  decide +kernel
theorem c3869trl_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128091350978) c3869trll c3869trlr (by decide +kernel) c3869trll_closed c3869trlr_closed
theorem c3869trr_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869trr.values = true := by
  decide +kernel
theorem c3869tr_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31905122242) c3869trl c3869trr (by decide +kernel) c3869trl_closed c3869trr_closed
theorem c3869t_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31809602958) c3869tl c3869tr (by decide +kernel) c3869tl_closed c3869tr_closed
noncomputable def c3869 : VerifiedNonhalting4 := ⟨c3869M,
  GhostNGram.check_neverHalts c3869M c3869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3869t_closed)⟩
noncomputable def c3870M : Machine 4 := unpackMachine4 18686979217
noncomputable def c3870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8cfdf3f40c100c3c30f007c3d
noncomputable def c3870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f30fbc3ef0cfc3f
noncomputable def c3870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3870tl c3870tr
noncomputable def c3870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3870t⟩
theorem c3870tl_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870tl.values = true := by
  decide +kernel
theorem c3870tr_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870tr.values = true := by
  decide +kernel
theorem c3870t_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3870tl c3870tr (by decide +kernel) c3870tl_closed c3870tr_closed
noncomputable def c3870 : VerifiedNonhalting4 := ⟨c3870M,
  GhostNGram.check_neverHalts c3870M c3870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3870t_closed)⟩
noncomputable def c3871M : Machine 4 := unpackMachine4 18686987217
noncomputable def c3871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc33f0ffcfd0cc80c100c3c3033f4cf2
noncomputable def c3871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3871t⟩
theorem c3871t_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871t.values = true := by
  decide +kernel
noncomputable def c3871 : VerifiedNonhalting4 := ⟨c3871M,
  GhostNGram.check_neverHalts c3871M c3871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3871t_closed)⟩
noncomputable def c3872M : Machine 4 := unpackMachine4 18686995217
noncomputable def c3872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc33f0ffcfd0cc80c100c3c3033f4cf2
noncomputable def c3872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3872t⟩
theorem c3872t_closed : every (GhostNGram.checkLocal c3872M c3872S 1) c3872t.values = true := by
  decide +kernel
noncomputable def c3872 : VerifiedNonhalting4 := ⟨c3872M,
  GhostNGram.check_neverHalts c3872M c3872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3872t_closed)⟩
noncomputable def c3873M : Machine 4 := unpackMachine4 18687019217
noncomputable def c3873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc83fd3ff7ffd0f04cfd00c3c300307cfd
noncomputable def c3873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc333fcbc3ef3fbc3f
noncomputable def c3873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3873tl c3873tr
noncomputable def c3873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3873t⟩
theorem c3873tl_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873tl.values = true := by
  decide +kernel
theorem c3873tr_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873tr.values = true := by
  decide +kernel
theorem c3873t_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3873tl c3873tr (by decide +kernel) c3873tl_closed c3873tr_closed
noncomputable def c3873 : VerifiedNonhalting4 := ⟨c3873M,
  GhostNGram.check_neverHalts c3873M c3873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3873t_closed)⟩
noncomputable def c3874M : Machine 4 := unpackMachine4 18687027217
noncomputable def c3874tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcffbf0333c0f833fe3cffbf0fd00cc800c1000c3f0303c3f430f2
noncomputable def c3874tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3ffffc3fc33fffc0fc30ff3c3fcf3ff
noncomputable def c3874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c3874tl c3874tr
noncomputable def c3874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3874t⟩
theorem c3874tl_closed : every (GhostNGram.checkLocal c3874M c3874S 2) c3874tl.values = true := by
  decide +kernel
theorem c3874tr_closed : every (GhostNGram.checkLocal c3874M c3874S 2) c3874tr.values = true := by
  decide +kernel
theorem c3874t_closed : every (GhostNGram.checkLocal c3874M c3874S 2) c3874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c3874tl c3874tr (by decide +kernel) c3874tl_closed c3874tr_closed
noncomputable def c3874 : VerifiedNonhalting4 := ⟨c3874M,
  GhostNGram.check_neverHalts c3874M c3874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3874t_closed)⟩
noncomputable def c3875M : Machine 4 := unpackMachine4 18687035217
noncomputable def c3875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff33cbcfd0cc80c100c3c3033f7c3e
noncomputable def c3875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3875t⟩
theorem c3875t_closed : every (GhostNGram.checkLocal c3875M c3875S 1) c3875t.values = true := by
  decide +kernel
noncomputable def c3875 : VerifiedNonhalting4 := ⟨c3875M,
  GhostNGram.check_neverHalts c3875M c3875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3875t_closed)⟩
noncomputable def c3876M : Machine 4 := unpackMachine4 18750883217
noncomputable def c3876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff0ccc3f03fccf230f80c100c3c010ccbc3e
noncomputable def c3876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3876t⟩
theorem c3876t_closed : every (GhostNGram.checkLocal c3876M c3876S 1) c3876t.values = true := by
  decide +kernel
noncomputable def c3876 : VerifiedNonhalting4 := ⟨c3876M,
  GhostNGram.check_neverHalts c3876M c3876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3876t_closed)⟩
noncomputable def c3877M : Machine 4 := unpackMachine4 19006883237
noncomputable def c3877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb0c10ccbccc00c300c33300c1
noncomputable def c3877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc3efcc8cf2f3cbc33
noncomputable def c3877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3877tl c3877tr
noncomputable def c3877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3877t⟩
theorem c3877tl_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877tl.values = true := by
  decide +kernel
theorem c3877tr_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877tr.values = true := by
  decide +kernel
theorem c3877t_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3877tl c3877tr (by decide +kernel) c3877tl_closed c3877tr_closed
noncomputable def c3877 : VerifiedNonhalting4 := ⟨c3877M,
  GhostNGram.check_neverHalts c3877M c3877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3877t_closed)⟩
noncomputable def c3878M : Machine 4 := unpackMachine4 19006883277
noncomputable def c3878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfec0fbc3e33c83c10cc8ff2ff303cc3f30ccc00c03f0f3300c1
noncomputable def c3878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0fcff3ffcccfff3cfc3333cf3fef3f83fefff83f3
noncomputable def c3878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c3878tl c3878tr
noncomputable def c3878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3878t⟩
theorem c3878tl_closed : every (GhostNGram.checkLocal c3878M c3878S 1) c3878tl.values = true := by
  decide +kernel
theorem c3878tr_closed : every (GhostNGram.checkLocal c3878M c3878S 1) c3878tr.values = true := by
  decide +kernel
theorem c3878t_closed : every (GhostNGram.checkLocal c3878M c3878S 1) c3878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c3878tl c3878tr (by decide +kernel) c3878tl_closed c3878tr_closed
noncomputable def c3878 : VerifiedNonhalting4 := ⟨c3878M,
  GhostNGram.check_neverHalts c3878M c3878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3878t_closed)⟩
noncomputable def c3879M : Machine 4 := unpackMachine4 19006883337
noncomputable def c3879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc8cf2ff33ccc3f300c1fc3030c3c30c0c00c000cf030ccc
noncomputable def c3879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffc3ffcffcfff3cfc33fccfcfef0fbf3efffbff3
noncomputable def c3879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3879tl c3879tr
noncomputable def c3879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3879t⟩
theorem c3879tl_closed : every (GhostNGram.checkLocal c3879M c3879S 1) c3879tl.values = true := by
  decide +kernel
theorem c3879tr_closed : every (GhostNGram.checkLocal c3879M c3879S 1) c3879tr.values = true := by
  decide +kernel
theorem c3879t_closed : every (GhostNGram.checkLocal c3879M c3879S 1) c3879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3879tl c3879tr (by decide +kernel) c3879tl_closed c3879tr_closed
noncomputable def c3879 : VerifiedNonhalting4 := ⟨c3879M,
  GhostNGram.check_neverHalts c3879M c3879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3879t_closed)⟩
noncomputable def c3880M : Machine 4 := unpackMachine4 19006883377
noncomputable def c3880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3e0cf8f3e3fc833233cbc3e0304fccff30ccc00c03f0f3303c1
noncomputable def c3880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcfff03fcf3ffcfccff30ffcf3ffcff33fffbc3303cfc3f
noncomputable def c3880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3880tl c3880tr
noncomputable def c3880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3880t⟩
theorem c3880tl_closed : every (GhostNGram.checkLocal c3880M c3880S 1) c3880tl.values = true := by
  decide +kernel
theorem c3880tr_closed : every (GhostNGram.checkLocal c3880M c3880S 1) c3880tr.values = true := by
  decide +kernel
theorem c3880t_closed : every (GhostNGram.checkLocal c3880M c3880S 1) c3880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3880tl c3880tr (by decide +kernel) c3880tl_closed c3880tr_closed
noncomputable def c3880 : VerifiedNonhalting4 := ⟨c3880M,
  GhostNGram.check_neverHalts c3880M c3880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3880t_closed)⟩
noncomputable def c3881M : Machine 4 := unpackMachine4 19006883397
noncomputable def c3881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfef0fbf3e33c83c10cc8ff2ff303cc3f30ccc00c00f0f3300c1
noncomputable def c3881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccffffcfcf33fcff33f0cc33333cfc3f
noncomputable def c3881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c3881tl c3881tr
noncomputable def c3881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3881t⟩
theorem c3881tl_closed : every (GhostNGram.checkLocal c3881M c3881S 1) c3881tl.values = true := by
  decide +kernel
theorem c3881tr_closed : every (GhostNGram.checkLocal c3881M c3881S 1) c3881tr.values = true := by
  decide +kernel
theorem c3881t_closed : every (GhostNGram.checkLocal c3881M c3881S 1) c3881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c3881tl c3881tr (by decide +kernel) c3881tl_closed c3881tr_closed
noncomputable def c3881 : VerifiedNonhalting4 := ⟨c3881M,
  GhostNGram.check_neverHalts c3881M c3881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3881t_closed)⟩
noncomputable def c3882M : Machine 4 := unpackMachine4 19006883537
noncomputable def c3882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbffc03043c1f3f03fc00c03f033f0ffc
noncomputable def c3882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc333fcbc3ef3fbc3f
noncomputable def c3882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3882tl c3882tr
noncomputable def c3882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3882t⟩
theorem c3882tl_closed : every (GhostNGram.checkLocal c3882M c3882S 1) c3882tl.values = true := by
  decide +kernel
theorem c3882tr_closed : every (GhostNGram.checkLocal c3882M c3882S 1) c3882tr.values = true := by
  decide +kernel
theorem c3882t_closed : every (GhostNGram.checkLocal c3882M c3882S 1) c3882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3882tl c3882tr (by decide +kernel) c3882tl_closed c3882tr_closed
noncomputable def c3882 : VerifiedNonhalting4 := ⟨c3882M,
  GhostNGram.check_neverHalts c3882M c3882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3882t_closed)⟩
noncomputable def c3883M : Machine 4 := unpackMachine4 19006883577
noncomputable def c3883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef3f833233c8ff2f3f00c100c03f033f03c1
noncomputable def c3883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f3ffbffef0cccff
noncomputable def c3883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3883tl c3883tr
noncomputable def c3883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3883t⟩
theorem c3883tl_closed : every (GhostNGram.checkLocal c3883M c3883S 1) c3883tl.values = true := by
  decide +kernel
theorem c3883tr_closed : every (GhostNGram.checkLocal c3883M c3883S 1) c3883tr.values = true := by
  decide +kernel
theorem c3883t_closed : every (GhostNGram.checkLocal c3883M c3883S 1) c3883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3883tl c3883tr (by decide +kernel) c3883tl_closed c3883tr_closed
noncomputable def c3883 : VerifiedNonhalting4 := ⟨c3883M,
  GhostNGram.check_neverHalts c3883M c3883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3883t_closed)⟩
noncomputable def c3884M : Machine 4 := unpackMachine4 19006883597
noncomputable def c3884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0f833233cbcfc00c0cfc0307c33
noncomputable def c3884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3884t⟩
theorem c3884t_closed : every (GhostNGram.checkLocal c3884M c3884S 1) c3884t.values = true := by
  decide +kernel
noncomputable def c3884 : VerifiedNonhalting4 := ⟨c3884M,
  GhostNGram.check_neverHalts c3884M c3884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3884t_closed)⟩
noncomputable def c3885M : Machine 4 := unpackMachine4 20542883237
noncomputable def c3885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cc8cf2f0f83cc00c000c03300c1
noncomputable def c3885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3885t⟩
theorem c3885t_closed : every (GhostNGram.checkLocal c3885M c3885S 1) c3885t.values = true := by
  decide +kernel
noncomputable def c3885 : VerifiedNonhalting4 := ⟨c3885M,
  GhostNGram.check_neverHalts c3885M c3885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3885t_closed)⟩
noncomputable def c3886M : Machine 4 := unpackMachine4 20542891257
noncomputable def c3886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33403203070c10334fccff303cc00c000ccf30001
noncomputable def c3886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccf2f3cbc3eccc8f3230cbc320ccbf32
noncomputable def c3886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3886tl c3886tr
noncomputable def c3886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3886t⟩
theorem c3886tl_closed : every (GhostNGram.checkLocal c3886M c3886S 1) c3886tl.values = true := by
  decide +kernel
theorem c3886tr_closed : every (GhostNGram.checkLocal c3886M c3886S 1) c3886tr.values = true := by
  decide +kernel
theorem c3886t_closed : every (GhostNGram.checkLocal c3886M c3886S 1) c3886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3886tl c3886tr (by decide +kernel) c3886tl_closed c3886tr_closed
noncomputable def c3886 : VerifiedNonhalting4 := ⟨c3886M,
  GhostNGram.check_neverHalts c3886M c3886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3886t_closed)⟩
noncomputable def c3887M : Machine 4 := unpackMachine4 20542899257
noncomputable def c3887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334032c30400d0337fcc00073cc00c03cc3f300c1
noncomputable def c3887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccf2f3cbc3eccc8f3230cbc320ccbf32
noncomputable def c3887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3887tl c3887tr
noncomputable def c3887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3887t⟩
theorem c3887tl_closed : every (GhostNGram.checkLocal c3887M c3887S 1) c3887tl.values = true := by
  decide +kernel
theorem c3887tr_closed : every (GhostNGram.checkLocal c3887M c3887S 1) c3887tr.values = true := by
  decide +kernel
theorem c3887t_closed : every (GhostNGram.checkLocal c3887M c3887S 1) c3887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3887tl c3887tr (by decide +kernel) c3887tl_closed c3887tr_closed
noncomputable def c3887 : VerifiedNonhalting4 := ⟨c3887M,
  GhostNGram.check_neverHalts c3887M c3887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3887t_closed)⟩
noncomputable def c3888M : Machine 4 := unpackMachine4 20542915257
noncomputable def c3888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320f040cd0f343cc00c00f00fc00c1
noncomputable def c3888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0fffffe3fcbc3ef3f803f
noncomputable def c3888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3888tl c3888tr
noncomputable def c3888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3888t⟩
theorem c3888tl_closed : every (GhostNGram.checkLocal c3888M c3888S 1) c3888tl.values = true := by
  decide +kernel
theorem c3888tr_closed : every (GhostNGram.checkLocal c3888M c3888S 1) c3888tr.values = true := by
  decide +kernel
theorem c3888t_closed : every (GhostNGram.checkLocal c3888M c3888S 1) c3888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3888tl c3888tr (by decide +kernel) c3888tl_closed c3888tr_closed
noncomputable def c3888 : VerifiedNonhalting4 := ⟨c3888M,
  GhostNGram.check_neverHalts c3888M c3888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3888t_closed)⟩
noncomputable def c3889M : Machine 4 := unpackMachine4 20542931257
noncomputable def c3889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fccf2f0fbf3e03040cd00c03300f30332
noncomputable def c3889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3889t⟩
theorem c3889t_closed : every (GhostNGram.checkLocal c3889M c3889S 1) c3889t.values = true := by
  decide +kernel
noncomputable def c3889 : VerifiedNonhalting4 := ⟨c3889M,
  GhostNGram.check_neverHalts c3889M c3889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3889t_closed)⟩
noncomputable def c3890M : Machine 4 := unpackMachine4 20542947257
noncomputable def c3890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccf2f0f80cd00c03cc0304332
noncomputable def c3890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3890t⟩
theorem c3890t_closed : every (GhostNGram.checkLocal c3890M c3890S 1) c3890t.values = true := by
  decide +kernel
noncomputable def c3890 : VerifiedNonhalting4 := ⟨c3890M,
  GhostNGram.check_neverHalts c3890M c3890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3890t_closed)⟩
noncomputable def c3891M : Machine 4 := unpackMachine4 20542971257
noncomputable def c3891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f700103070c1cf30fcc00c0c0c0f33fcc
noncomputable def c3891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf2f0f8cff3ccbf32f0c8332ccc8cf2
noncomputable def c3891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3891tl c3891tr
noncomputable def c3891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3891t⟩
theorem c3891tl_closed : every (GhostNGram.checkLocal c3891M c3891S 1) c3891tl.values = true := by
  decide +kernel
theorem c3891tr_closed : every (GhostNGram.checkLocal c3891M c3891S 1) c3891tr.values = true := by
  decide +kernel
theorem c3891t_closed : every (GhostNGram.checkLocal c3891M c3891S 1) c3891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3891tl c3891tr (by decide +kernel) c3891tl_closed c3891tr_closed
noncomputable def c3891 : VerifiedNonhalting4 := ⟨c3891M,
  GhostNGram.check_neverHalts c3891M c3891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3891t_closed)⟩
noncomputable def c3892M : Machine 4 := unpackMachine4 20542979257
noncomputable def c3892tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x7e17c0000384406a100001f2d00001764d1005a85f000004010000000031004985f00000e110000045d935a0069539764d4801a84e5d93520000064b75a1c0000000000c00000000b75a1c01a54e5d9489006a13976527c
noncomputable def c3892tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x214a100039f5d85f84000e7d75526100039f5d5498400047d7617e100011f5d55284000e7d75285f00000e397e17c000038e406953976493501a84e5d97cb40695117649352617c000038e4001a5d935555
noncomputable def c3892tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7288852471597) c3892tll c3892tlr
noncomputable def c3892trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x70000d1120001d764d4448000064d1070200069764d56140000003107020074400002c39a85f00e5e16500068000b85d5a55200e5e1656a17c01178595a54900e5e1656a14803978594001a5d92e175
noncomputable def c3892trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1a85200e5d9876a17c0397661da54900e5d9870001d764b751c001a0045d987695480397661e14a10003977e85f84000e5df952610003977e00744e5d92cd806a10001177e55284000e5df800070002dd47
noncomputable def c3892tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1997452757814) c3892trl c3892trr
noncomputable def c3892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 463207932485989) c3892tl c3892tr
noncomputable def c3892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0xe5d91176403970045c000e5d935764b0002c00040000c0000), (unpackWindows 13 3 6 0x217e101a8614a15528552616a17c001a01a55a85269549a5490001c0000), c3892t⟩
theorem c3892tll_closed : every (GhostNGram.checkLocal c3892M c3892S 2) c3892tll.values = true := by
  decide +kernel
theorem c3892tlr_closed : every (GhostNGram.checkLocal c3892M c3892S 2) c3892tlr.values = true := by
  decide +kernel
theorem c3892tl_closed : every (GhostNGram.checkLocal c3892M c3892S 2) c3892tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7288852471597) c3892tll c3892tlr (by decide +kernel) c3892tll_closed c3892tlr_closed
theorem c3892trl_closed : every (GhostNGram.checkLocal c3892M c3892S 2) c3892trl.values = true := by
  decide +kernel
theorem c3892trr_closed : every (GhostNGram.checkLocal c3892M c3892S 2) c3892trr.values = true := by
  decide +kernel
theorem c3892tr_closed : every (GhostNGram.checkLocal c3892M c3892S 2) c3892tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1997452757814) c3892trl c3892trr (by decide +kernel) c3892trl_closed c3892trr_closed
theorem c3892t_closed : every (GhostNGram.checkLocal c3892M c3892S 2) c3892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 463207932485989) c3892tl c3892tr (by decide +kernel) c3892tl_closed c3892tr_closed
noncomputable def c3892 : VerifiedNonhalting4 := ⟨c3892M,
  GhostNGram.check_neverHalts c3892M c3892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3892t_closed)⟩
noncomputable def c3893M : Machine 4 := unpackMachine4 20542987257
noncomputable def c3893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc83fd0cc8cf203043c100c03f00f300fd
noncomputable def c3893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcffef0f8cfef3fbffe
noncomputable def c3893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3893tl c3893tr
noncomputable def c3893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3893t⟩
theorem c3893tl_closed : every (GhostNGram.checkLocal c3893M c3893S 1) c3893tl.values = true := by
  decide +kernel
theorem c3893tr_closed : every (GhostNGram.checkLocal c3893M c3893S 1) c3893tr.values = true := by
  decide +kernel
theorem c3893t_closed : every (GhostNGram.checkLocal c3893M c3893S 1) c3893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3893tl c3893tr (by decide +kernel) c3893tl_closed c3893tr_closed
noncomputable def c3893 : VerifiedNonhalting4 := ⟨c3893M,
  GhostNGram.check_neverHalts c3893M c3893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3893t_closed)⟩
noncomputable def c3894M : Machine 4 := unpackMachine4 20543011257
noncomputable def c3894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffffff8cfff0f8cf23fcbcfe0ff43c103f43cc00c03f00304332
noncomputable def c3894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3894t⟩
theorem c3894t_closed : every (GhostNGram.checkLocal c3894M c3894S 1) c3894t.values = true := by
  decide +kernel
noncomputable def c3894 : VerifiedNonhalting4 := ⟨c3894M,
  GhostNGram.check_neverHalts c3894M c3894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3894t_closed)⟩
noncomputable def c3895M : Machine 4 := unpackMachine4 20543019257
noncomputable def c3895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3f8ff2f0fbffe0cc80fd0ff40c100c03cc0f04cf2
noncomputable def c3895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3895t⟩
theorem c3895t_closed : every (GhostNGram.checkLocal c3895M c3895S 1) c3895t.values = true := by
  decide +kernel
noncomputable def c3895 : VerifiedNonhalting4 := ⟨c3895M,
  GhostNGram.check_neverHalts c3895M c3895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3895t_closed)⟩
noncomputable def c3896M : Machine 4 := unpackMachine4 20543027257
noncomputable def c3896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203f43fd0cc80c100c03f00f303c1
noncomputable def c3896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffff8cff0fffcfe3fcbc3e33f8ffe
noncomputable def c3896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3896tl c3896tr
noncomputable def c3896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3896t⟩
theorem c3896tl_closed : every (GhostNGram.checkLocal c3896M c3896S 1) c3896tl.values = true := by
  decide +kernel
theorem c3896tr_closed : every (GhostNGram.checkLocal c3896M c3896S 1) c3896tr.values = true := by
  decide +kernel
theorem c3896t_closed : every (GhostNGram.checkLocal c3896M c3896S 1) c3896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3896tl c3896tr (by decide +kernel) c3896tl_closed c3896tr_closed
noncomputable def c3896 : VerifiedNonhalting4 := ⟨c3896M,
  GhostNGram.check_neverHalts c3896M c3896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3896t_closed)⟩
noncomputable def c3897M : Machine 4 := unpackMachine4 20606883277
noncomputable def c3897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3332f0c833200c80c1c304c323f303cccf300cc00c000cc333fcc
noncomputable def c3897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffff0ccffcf0f0c30f0cfc3c3fbc3e03fbcf2fcc8cf200f80c3
noncomputable def c3897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3897tl c3897tr
noncomputable def c3897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3897t⟩
theorem c3897tl_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897tl.values = true := by
  decide +kernel
theorem c3897tr_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897tr.values = true := by
  decide +kernel
theorem c3897t_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3897tl c3897tr (by decide +kernel) c3897tl_closed c3897tr_closed
noncomputable def c3897 : VerifiedNonhalting4 := ⟨c3897M,
  GhostNGram.check_neverHalts c3897M c3897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3897t_closed)⟩
noncomputable def c3898M : Machine 4 := unpackMachine4 20734883277
noncomputable def c3898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0f80fe0f0c33200c03cc0304cf2
noncomputable def c3898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3898t⟩
theorem c3898t_closed : every (GhostNGram.checkLocal c3898M c3898S 1) c3898t.values = true := by
  decide +kernel
noncomputable def c3898 : VerifiedNonhalting4 := ⟨c3898M,
  GhostNGram.check_neverHalts c3898M c3898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3898t_closed)⟩
noncomputable def c3899M : Machine 4 := unpackMachine4 20798883277
noncomputable def c3899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0cc8cf23fc80c100c03f00f303c1
noncomputable def c3899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3c3f3f83fefff80ff
noncomputable def c3899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3899tl c3899tr
noncomputable def c3899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3899t⟩
theorem c3899tl_closed : every (GhostNGram.checkLocal c3899M c3899S 1) c3899tl.values = true := by
  decide +kernel
theorem c3899tr_closed : every (GhostNGram.checkLocal c3899M c3899S 1) c3899tr.values = true := by
  decide +kernel
theorem c3899t_closed : every (GhostNGram.checkLocal c3899M c3899S 1) c3899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3899tl c3899tr (by decide +kernel) c3899tl_closed c3899tr_closed
noncomputable def c3899 : VerifiedNonhalting4 := ⟨c3899M,
  GhostNGram.check_neverHalts c3899M c3899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3899t_closed)⟩
noncomputable def c3900M : Machine 4 := unpackMachine4 20926883277
noncomputable def c3900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3c333fc3fe03fbcfefffbc3e33c8ff203040300cc03cc0ccbf3e
noncomputable def c3900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3900t⟩
theorem c3900t_closed : every (GhostNGram.checkLocal c3900M c3900S 1) c3900t.values = true := by
  decide +kernel
noncomputable def c3900 : VerifiedNonhalting4 := ⟨c3900M,
  GhostNGram.check_neverHalts c3900M c3900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3900t_closed)⟩
noncomputable def c3901M : Machine 4 := unpackMachine4 21054883277
noncomputable def c3901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbcfe0ff83c3f0f8cf23fc80c100c03cc0cc80fe
noncomputable def c3901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3901t⟩
theorem c3901t_closed : every (GhostNGram.checkLocal c3901M c3901S 1) c3901t.values = true := by
  decide +kernel
noncomputable def c3901 : VerifiedNonhalting4 := ⟨c3901M,
  GhostNGram.check_neverHalts c3901M c3901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3901t_closed)⟩
noncomputable def c3902M : Machine 4 := unpackMachine4 21118883277
noncomputable def c3902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf8ff2f0f833200c03cc0304cf2
noncomputable def c3902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3c333fc003f3f83fefff8303
noncomputable def c3902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3902tl c3902tr
noncomputable def c3902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3902t⟩
theorem c3902tl_closed : every (GhostNGram.checkLocal c3902M c3902S 1) c3902tl.values = true := by
  decide +kernel
theorem c3902tr_closed : every (GhostNGram.checkLocal c3902M c3902S 1) c3902tr.values = true := by
  decide +kernel
theorem c3902t_closed : every (GhostNGram.checkLocal c3902M c3902S 1) c3902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3902tl c3902tr (by decide +kernel) c3902tl_closed c3902tr_closed
noncomputable def c3902 : VerifiedNonhalting4 := ⟨c3902M,
  GhostNGram.check_neverHalts c3902M c3902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3902t_closed)⟩
noncomputable def c3903M : Machine 4 := unpackMachine4 21246883277
noncomputable def c3903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3332f0c8332c0c80c1c304c323f303cccf30ccc00c3c0cf333fcc
noncomputable def c3903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffffcccffcfcfcf30fccff3c3fbc3e03fbcf2fcc8cf2c0f8cf3
noncomputable def c3903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3903tl c3903tr
noncomputable def c3903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3903t⟩
theorem c3903tl_closed : every (GhostNGram.checkLocal c3903M c3903S 1) c3903tl.values = true := by
  decide +kernel
theorem c3903tr_closed : every (GhostNGram.checkLocal c3903M c3903S 1) c3903tr.values = true := by
  decide +kernel
theorem c3903t_closed : every (GhostNGram.checkLocal c3903M c3903S 1) c3903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3903tl c3903tr (by decide +kernel) c3903tl_closed c3903tr_closed
noncomputable def c3903 : VerifiedNonhalting4 := ⟨c3903M,
  GhostNGram.check_neverHalts c3903M c3903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3903t_closed)⟩
noncomputable def c3904M : Machine 4 := unpackMachine4 21374883277
noncomputable def c3904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0cc8cf23fc80c100c03f00f303c1
noncomputable def c3904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0ffcffe33fbcfe0ffbffe
noncomputable def c3904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3904tl c3904tr
noncomputable def c3904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3904t⟩
theorem c3904tl_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904tl.values = true := by
  decide +kernel
theorem c3904tr_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904tr.values = true := by
  decide +kernel
theorem c3904t_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3904tl c3904tr (by decide +kernel) c3904tl_closed c3904tr_closed
noncomputable def c3904 : VerifiedNonhalting4 := ⟨c3904M,
  GhostNGram.check_neverHalts c3904M c3904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3904t_closed)⟩
noncomputable def c3905M : Machine 4 := unpackMachine4 21438883277
noncomputable def c3905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0f80fe0fcc33200c03cc0304cf2
noncomputable def c3905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3905t⟩
theorem c3905t_closed : every (GhostNGram.checkLocal c3905M c3905S 1) c3905t.values = true := by
  decide +kernel
noncomputable def c3905 : VerifiedNonhalting4 := ⟨c3905M,
  GhostNGram.check_neverHalts c3905M c3905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3905t_closed)⟩
noncomputable def c3906M : Machine 4 := unpackMachine4 21566883277
noncomputable def c3906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3f333fc3fe03fbcfefff8ff20cc8cf203040300fc03cc0f07c3e
noncomputable def c3906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3906t⟩
theorem c3906t_closed : every (GhostNGram.checkLocal c3906M c3906S 1) c3906t.values = true := by
  decide +kernel
noncomputable def c3906 : VerifiedNonhalting4 := ⟨c3906M,
  GhostNGram.check_neverHalts c3906M c3906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3906t_closed)⟩
noncomputable def c3907M : Machine 4 := unpackMachine4 21630883277
noncomputable def c3907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff0ff80fef3fbffe3fc833233c80c100c03cc0f07c3e
noncomputable def c3907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3907t⟩
theorem c3907t_closed : every (GhostNGram.checkLocal c3907M c3907S 1) c3907t.values = true := by
  decide +kernel
noncomputable def c3907 : VerifiedNonhalting4 := ⟨c3907M,
  GhostNGram.check_neverHalts c3907M c3907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3907t_closed)⟩
noncomputable def c3908M : Machine 4 := unpackMachine4 21694883277
noncomputable def c3908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8cf20fc8ff203043c100c03f00f30332
noncomputable def c3908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0ffcffe33fbcfe0ffbffe
noncomputable def c3908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3908tl c3908tr
noncomputable def c3908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3908t⟩
theorem c3908tl_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908tl.values = true := by
  decide +kernel
theorem c3908tr_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908tr.values = true := by
  decide +kernel
theorem c3908t_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3908tl c3908tr (by decide +kernel) c3908tl_closed c3908tr_closed
noncomputable def c3908 : VerifiedNonhalting4 := ⟨c3908M,
  GhostNGram.check_neverHalts c3908M c3908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3908t_closed)⟩
noncomputable def c3909M : Machine 4 := unpackMachine4 21758883277
noncomputable def c3909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbcfe0ff83f3f0f8cf23fc80c100c03cc0cc80fe
noncomputable def c3909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3909t⟩
theorem c3909t_closed : every (GhostNGram.checkLocal c3909M c3909S 1) c3909t.values = true := by
  decide +kernel
noncomputable def c3909 : VerifiedNonhalting4 := ⟨c3909M,
  GhostNGram.check_neverHalts c3909M c3909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3909t_closed)⟩
noncomputable def c3910M : Machine 4 := unpackMachine4 20542883297
noncomputable def c3910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fffffbc3ef3f80ff33c83c10cc83cc00c03f00304ff2
noncomputable def c3910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3910t⟩
theorem c3910t_closed : every (GhostNGram.checkLocal c3910M c3910S 1) c3910t.values = true := by
  decide +kernel
noncomputable def c3910 : VerifiedNonhalting4 := ⟨c3910M,
  GhostNGram.check_neverHalts c3910M c3910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3910t_closed)⟩
noncomputable def c3911M : Machine 4 := unpackMachine4 20542883337
noncomputable def c3911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcfef0fbf3efff833233c83cc00c03300304ff2
noncomputable def c3911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3911t⟩
theorem c3911t_closed : every (GhostNGram.checkLocal c3911M c3911S 1) c3911t.values = true := by
  decide +kernel
noncomputable def c3911 : VerifiedNonhalting4 := ⟨c3911M,
  GhostNGram.check_neverHalts c3911M c3911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3911t_closed)⟩
noncomputable def c3912M : Machine 4 := unpackMachine4 20542891357
noncomputable def c3912tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f203cc83f32030c80fc103c34033203c040fcc0ff300ff0000c003f000f3000c1
noncomputable def c3912tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3cffc3fff0c3fcfffeffff833ff3cff8f0fefc3f8fff23cfc83ff23c0fbf3fe
noncomputable def c3912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c3912tl c3912tr
noncomputable def c3912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c3912t⟩
theorem c3912tl_closed : every (GhostNGram.checkLocal c3912M c3912S 2) c3912tl.values = true := by
  decide +kernel
theorem c3912tr_closed : every (GhostNGram.checkLocal c3912M c3912S 2) c3912tr.values = true := by
  decide +kernel
theorem c3912t_closed : every (GhostNGram.checkLocal c3912M c3912S 2) c3912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c3912tl c3912tr (by decide +kernel) c3912tl_closed c3912tr_closed
noncomputable def c3912 : VerifiedNonhalting4 := ⟨c3912M,
  GhostNGram.check_neverHalts c3912M c3912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3912t_closed)⟩
noncomputable def c3913M : Machine 4 := unpackMachine4 20542899357
noncomputable def c3913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3200c8c323c373c10c37f0dc3043010304fcc00c03ccff303c1
noncomputable def c3913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffcfefffbcfff0f8ff2ffc8cf23ccbf32f3cbf3e
noncomputable def c3913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3913tl c3913tr
noncomputable def c3913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3913t⟩
theorem c3913tl_closed : every (GhostNGram.checkLocal c3913M c3913S 1) c3913tl.values = true := by
  decide +kernel
theorem c3913tr_closed : every (GhostNGram.checkLocal c3913M c3913S 1) c3913tr.values = true := by
  decide +kernel
theorem c3913t_closed : every (GhostNGram.checkLocal c3913M c3913S 1) c3913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3913tl c3913tr (by decide +kernel) c3913tl_closed c3913tr_closed
noncomputable def c3913 : VerifiedNonhalting4 := ⟨c3913M,
  GhostNGram.check_neverHalts c3913M c3913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3913t_closed)⟩
noncomputable def c3914M : Machine 4 := unpackMachine4 20542907357
noncomputable def c3914tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0d03c0400c103f040fcc000c00ff000f303fcc
noncomputable def c3914tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc833f23cfc830f200cc80f320fcc803f2
noncomputable def c3914tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c3914tll c3914tlr
noncomputable def c3914trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffe0cff8f3fefcff8f0fe3ffc8f03e0c3fbf0fe
noncomputable def c3914trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffc0fff0fffc33ffffff830ff00ffcf3ff
noncomputable def c3914tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65534) c3914trl c3914trr
noncomputable def c3914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c3914tl c3914tr
noncomputable def c3914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c3914t⟩
theorem c3914tll_closed : every (GhostNGram.checkLocal c3914M c3914S 2) c3914tll.values = true := by
  decide +kernel
theorem c3914tlr_closed : every (GhostNGram.checkLocal c3914M c3914S 2) c3914tlr.values = true := by
  decide +kernel
theorem c3914tl_closed : every (GhostNGram.checkLocal c3914M c3914S 2) c3914tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c3914tll c3914tlr (by decide +kernel) c3914tll_closed c3914tlr_closed
theorem c3914trl_closed : every (GhostNGram.checkLocal c3914M c3914S 2) c3914trl.values = true := by
  decide +kernel
theorem c3914trr_closed : every (GhostNGram.checkLocal c3914M c3914S 2) c3914trr.values = true := by
  decide +kernel
theorem c3914tr_closed : every (GhostNGram.checkLocal c3914M c3914S 2) c3914tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65534) c3914trl c3914trr (by decide +kernel) c3914trl_closed c3914trr_closed
theorem c3914t_closed : every (GhostNGram.checkLocal c3914M c3914S 2) c3914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c3914tl c3914tr (by decide +kernel) c3914tl_closed c3914tr_closed
noncomputable def c3914 : VerifiedNonhalting4 := ⟨c3914M,
  GhostNGram.check_neverHalts c3914M c3914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3914t_closed)⟩
noncomputable def c3915M : Machine 4 := unpackMachine4 20542931357
noncomputable def c3915tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x4fccff33c0c00c000c30303cc
noncomputable def c3915tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8f0dfc37c0d030400d303430d
noncomputable def c3915tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c3915tll c3915tlr
noncomputable def c3915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffffefcfbcfe33ffff2f3c8ff2fccbc320cc8f3233cbc3e
noncomputable def c3915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3915tl c3915tr
noncomputable def c3915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3915t⟩
theorem c3915tll_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915tll.values = true := by
  decide +kernel
theorem c3915tlr_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915tlr.values = true := by
  decide +kernel
theorem c3915tl_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c3915tll c3915tlr (by decide +kernel) c3915tll_closed c3915tlr_closed
theorem c3915tr_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915tr.values = true := by
  decide +kernel
theorem c3915t_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3915tl c3915tr (by decide +kernel) c3915tl_closed c3915tr_closed
noncomputable def c3915 : VerifiedNonhalting4 := ⟨c3915M,
  GhostNGram.check_neverHalts c3915M c3915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3915t_closed)⟩
noncomputable def c3916M : Machine 4 := unpackMachine4 20542939357
noncomputable def c3916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc32fc340320c34c0df034f0d03040010c04fcc00c03ccff3000d
noncomputable def c3916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffffbf3ef3f8cffffcbcf23fcbf320cc8f3233cbc3e
noncomputable def c3916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3916tl c3916tr
noncomputable def c3916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3916t⟩
theorem c3916tl_closed : every (GhostNGram.checkLocal c3916M c3916S 1) c3916tl.values = true := by
  decide +kernel
theorem c3916tr_closed : every (GhostNGram.checkLocal c3916M c3916S 1) c3916tr.values = true := by
  decide +kernel
theorem c3916t_closed : every (GhostNGram.checkLocal c3916M c3916S 1) c3916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3916tl c3916tr (by decide +kernel) c3916tl_closed c3916tr_closed
noncomputable def c3916 : VerifiedNonhalting4 := ⟨c3916M,
  GhostNGram.check_neverHalts c3916M c3916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3916t_closed)⟩
noncomputable def c3917M : Machine 4 := unpackMachine4 20542947357
noncomputable def c3917tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3203c340c3200cc80f01000c003cc0ff3000c1
noncomputable def c3917tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffffffff830ff3cffff0fe3cfc8fff23c0fbf3fe
noncomputable def c3917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c3917tl c3917tr
noncomputable def c3917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c3917t⟩
theorem c3917tl_closed : every (GhostNGram.checkLocal c3917M c3917S 2) c3917tl.values = true := by
  decide +kernel
theorem c3917tr_closed : every (GhostNGram.checkLocal c3917M c3917S 2) c3917tr.values = true := by
  decide +kernel
theorem c3917t_closed : every (GhostNGram.checkLocal c3917M c3917S 2) c3917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c3917tl c3917tr (by decide +kernel) c3917tl_closed c3917tr_closed
noncomputable def c3917 : VerifiedNonhalting4 := ⟨c3917M,
  GhostNGram.check_neverHalts c3917M c3917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3917t_closed)⟩
noncomputable def c3918M : Machine 4 := unpackMachine4 20542971357
noncomputable def c3918tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3333ccc0f30ff000c0cf0f3c3ff0
noncomputable def c3918tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4f3d0c040c10cf7f3d
noncomputable def c3918tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3918tll c3918tlr
noncomputable def c3918trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf2f3c8f3230cbc320ccbf32
noncomputable def c3918trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffffef0fbf3ef3f8cff
noncomputable def c3918tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3918trl c3918trr
noncomputable def c3918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3918tl c3918tr
noncomputable def c3918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3918t⟩
theorem c3918tll_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918tll.values = true := by
  decide +kernel
theorem c3918tlr_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918tlr.values = true := by
  decide +kernel
theorem c3918tl_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3918tll c3918tlr (by decide +kernel) c3918tll_closed c3918tlr_closed
theorem c3918trl_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918trl.values = true := by
  decide +kernel
theorem c3918trr_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918trr.values = true := by
  decide +kernel
theorem c3918tr_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3918trl c3918trr (by decide +kernel) c3918trl_closed c3918trr_closed
theorem c3918t_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3918tl c3918tr (by decide +kernel) c3918tl_closed c3918tr_closed
noncomputable def c3918 : VerifiedNonhalting4 := ⟨c3918M,
  GhostNGram.check_neverHalts c3918M c3918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3918t_closed)⟩
noncomputable def c3919M : Machine 4 := unpackMachine4 20542987357
noncomputable def c3919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c320cc80323cf7f3d30c83010304fcc00c03ccff3033d
noncomputable def c3919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff3fbffef3ffff2f0fbcf2fcc8cf23fcbf3e
noncomputable def c3919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3919tl c3919tr
noncomputable def c3919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3919t⟩
theorem c3919tl_closed : every (GhostNGram.checkLocal c3919M c3919S 1) c3919tl.values = true := by
  decide +kernel
theorem c3919tr_closed : every (GhostNGram.checkLocal c3919M c3919S 1) c3919tr.values = true := by
  decide +kernel
theorem c3919t_closed : every (GhostNGram.checkLocal c3919M c3919S 1) c3919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3919tl c3919tr (by decide +kernel) c3919tl_closed c3919tr_closed
noncomputable def c3919 : VerifiedNonhalting4 := ⟨c3919M,
  GhostNGram.check_neverHalts c3919M c3919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3919t_closed)⟩
noncomputable def c3920M : Machine 4 := unpackMachine4 20543011357
noncomputable def c3920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cbf3d00c833d03043c13cf7fcc0f30fcc333003003c00ccf330301
noncomputable def c3920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffffbf3ef3f8cffffcbcf23fcbf320cc8f3233cbc3e
noncomputable def c3920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3920tl c3920tr
noncomputable def c3920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3920t⟩
theorem c3920tl_closed : every (GhostNGram.checkLocal c3920M c3920S 1) c3920tl.values = true := by
  decide +kernel
theorem c3920tr_closed : every (GhostNGram.checkLocal c3920M c3920S 1) c3920tr.values = true := by
  decide +kernel
theorem c3920t_closed : every (GhostNGram.checkLocal c3920M c3920S 1) c3920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3920tl c3920tr (by decide +kernel) c3920tl_closed c3920tr_closed
noncomputable def c3920 : VerifiedNonhalting4 := ⟨c3920M,
  GhostNGram.check_neverHalts c3920M c3920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3920t_closed)⟩
noncomputable def c3921M : Machine 4 := unpackMachine4 20543019357
noncomputable def c3921tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf40c10f07fcc00c03cc3f30301
noncomputable def c3921tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ffdfff7cfdfcf40fd33f43fd
noncomputable def c3921tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3921tll c3921tlr
noncomputable def c3921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffffefcfbcfe33ffff2f3c8ff2fccbc320cc8f3233cbc3e
noncomputable def c3921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3921tl c3921tr
noncomputable def c3921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3921t⟩
theorem c3921tll_closed : every (GhostNGram.checkLocal c3921M c3921S 1) c3921tll.values = true := by
  decide +kernel
theorem c3921tlr_closed : every (GhostNGram.checkLocal c3921M c3921S 1) c3921tlr.values = true := by
  decide +kernel
theorem c3921tl_closed : every (GhostNGram.checkLocal c3921M c3921S 1) c3921tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3921tll c3921tlr (by decide +kernel) c3921tll_closed c3921tlr_closed
theorem c3921tr_closed : every (GhostNGram.checkLocal c3921M c3921S 1) c3921tr.values = true := by
  decide +kernel
theorem c3921t_closed : every (GhostNGram.checkLocal c3921M c3921S 1) c3921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3921tl c3921tr (by decide +kernel) c3921tl_closed c3921tr_closed
noncomputable def c3921 : VerifiedNonhalting4 := ⟨c3921M,
  GhostNGram.check_neverHalts c3921M c3921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3921t_closed)⟩
noncomputable def c3922M : Machine 4 := unpackMachine4 20543027357
noncomputable def c3922tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3d03c0400c103f040fcc000c003f000f303fcc
noncomputable def c3922tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff20f3c833f23cfc830f200cc80f320fcc80cf2
noncomputable def c3922tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c3922tll c3922tlr
noncomputable def c3922trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3fe3f3fbfcfe3cff8f0fe3c0f83f3e3fcfbf0fe
noncomputable def c3922trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcf3ff0fffc3cffffff830ff033fc33ff
noncomputable def c3922tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65534) c3922trl c3922trr
noncomputable def c3922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c3922tl c3922tr
noncomputable def c3922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3922t⟩
theorem c3922tll_closed : every (GhostNGram.checkLocal c3922M c3922S 2) c3922tll.values = true := by
  decide +kernel
theorem c3922tlr_closed : every (GhostNGram.checkLocal c3922M c3922S 2) c3922tlr.values = true := by
  decide +kernel
theorem c3922tl_closed : every (GhostNGram.checkLocal c3922M c3922S 2) c3922tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c3922tll c3922tlr (by decide +kernel) c3922tll_closed c3922tlr_closed
theorem c3922trl_closed : every (GhostNGram.checkLocal c3922M c3922S 2) c3922trl.values = true := by
  decide +kernel
theorem c3922trr_closed : every (GhostNGram.checkLocal c3922M c3922S 2) c3922trr.values = true := by
  decide +kernel
theorem c3922tr_closed : every (GhostNGram.checkLocal c3922M c3922S 2) c3922tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65534) c3922trl c3922trr (by decide +kernel) c3922trl_closed c3922trr_closed
theorem c3922t_closed : every (GhostNGram.checkLocal c3922M c3922S 2) c3922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c3922tl c3922tr (by decide +kernel) c3922tl_closed c3922tr_closed
noncomputable def c3922 : VerifiedNonhalting4 := ⟨c3922M,
  GhostNGram.check_neverHalts c3922M c3922S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3922t_closed)⟩
noncomputable def c3923M : Machine 4 := unpackMachine4 20542883377
noncomputable def c3923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffc3ef3fbffe0cc8cf200c03cc0304ff2
noncomputable def c3923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3923t⟩
theorem c3923t_closed : every (GhostNGram.checkLocal c3923M c3923S 1) c3923t.values = true := by
  decide +kernel
noncomputable def c3923 : VerifiedNonhalting4 := ⟨c3923M,
  GhostNGram.check_neverHalts c3923M c3923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3923t_closed)⟩
noncomputable def c3924M : Machine 4 := unpackMachine4 20606883397
noncomputable def c3924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0c0ccfff3f8ff2f0fbffe0cc80c10f043f000c00f00f30cf2
noncomputable def c3924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3924t⟩
theorem c3924t_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924t.values = true := by
  decide +kernel
noncomputable def c3924 : VerifiedNonhalting4 := ⟨c3924M,
  GhostNGram.check_neverHalts c3924M c3924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3924t_closed)⟩
noncomputable def c3925M : Machine 4 := unpackMachine4 20670883397
noncomputable def c3925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffef0fbcfe0c0c33233c80c100c03cc0f04ff2
noncomputable def c3925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3925t⟩
theorem c3925t_closed : every (GhostNGram.checkLocal c3925M c3925S 1) c3925t.values = true := by
  decide +kernel
noncomputable def c3925 : VerifiedNonhalting4 := ⟨c3925M,
  GhostNGram.check_neverHalts c3925M c3925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3925t_closed)⟩
noncomputable def c3926M : Machine 4 := unpackMachine4 20734883397
noncomputable def c3926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc80f233c83f203043c100c03f00f30332
noncomputable def c3926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff3ffbffef0f8cfef3f8303
noncomputable def c3926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3926tl c3926tr
noncomputable def c3926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3926t⟩
theorem c3926tl_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926tl.values = true := by
  decide +kernel
theorem c3926tr_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926tr.values = true := by
  decide +kernel
theorem c3926t_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3926tl c3926tr (by decide +kernel) c3926tl_closed c3926tr_closed
noncomputable def c3926 : VerifiedNonhalting4 := ⟨c3926M,
  GhostNGram.check_neverHalts c3926M c3926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3926t_closed)⟩
noncomputable def c3927M : Machine 4 := unpackMachine4 20798883397
noncomputable def c3927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f833233c8ff20f300c100c00f00fc03c1
noncomputable def c3927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc3c3fff8303030c03f
noncomputable def c3927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3927tl c3927tr
noncomputable def c3927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3927t⟩
theorem c3927tl_closed : every (GhostNGram.checkLocal c3927M c3927S 1) c3927tl.values = true := by
  decide +kernel
theorem c3927tr_closed : every (GhostNGram.checkLocal c3927M c3927S 1) c3927tr.values = true := by
  decide +kernel
theorem c3927t_closed : every (GhostNGram.checkLocal c3927M c3927S 1) c3927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3927tl c3927tr (by decide +kernel) c3927tl_closed c3927tr_closed
noncomputable def c3927 : VerifiedNonhalting4 := ⟨c3927M,
  GhostNGram.check_neverHalts c3927M c3927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3927t_closed)⟩
noncomputable def c3928M : Machine 4 := unpackMachine4 20926883397
noncomputable def c3928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffefcfbcfe0c0ccf23fc80c100c03cc0ccbc3e
noncomputable def c3928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3928t⟩
theorem c3928t_closed : every (GhostNGram.checkLocal c3928M c3928S 1) c3928t.values = true := by
  decide +kernel
noncomputable def c3928 : VerifiedNonhalting4 := ⟨c3928M,
  GhostNGram.check_neverHalts c3928M c3928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3928t_closed)⟩
noncomputable def c3929M : Machine 4 := unpackMachine4 20990883397
noncomputable def c3929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccbc320cc803203043c130cbfcc0f30fcc333003003c00ccf330001
noncomputable def c3929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3f0cfcf3f33ffffefcfbcfeffc8cf2f3c8ff2f0f8303
noncomputable def c3929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3929tl c3929tr
noncomputable def c3929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3929t⟩
theorem c3929tl_closed : every (GhostNGram.checkLocal c3929M c3929S 1) c3929tl.values = true := by
  decide +kernel
theorem c3929tr_closed : every (GhostNGram.checkLocal c3929M c3929S 1) c3929tr.values = true := by
  decide +kernel
theorem c3929t_closed : every (GhostNGram.checkLocal c3929M c3929S 1) c3929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3929tl c3929tr (by decide +kernel) c3929tl_closed c3929tr_closed
noncomputable def c3929 : VerifiedNonhalting4 := ⟨c3929M,
  GhostNGram.check_neverHalts c3929M c3929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3929t_closed)⟩
noncomputable def c3930M : Machine 4 := unpackMachine4 21054883397
noncomputable def c3930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc83323cc8c320f04032f0cbfcc0f30fcc333003003c00ccf3300c1
noncomputable def c3930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccfffffbf3ef3fbff2f3c8ff2f0f8303
noncomputable def c3930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3930tl c3930tr
noncomputable def c3930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3930t⟩
theorem c3930tl_closed : every (GhostNGram.checkLocal c3930M c3930S 1) c3930tl.values = true := by
  decide +kernel
theorem c3930tr_closed : every (GhostNGram.checkLocal c3930M c3930S 1) c3930tr.values = true := by
  decide +kernel
theorem c3930t_closed : every (GhostNGram.checkLocal c3930M c3930S 1) c3930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3930tl c3930tr (by decide +kernel) c3930tl_closed c3930tr_closed
noncomputable def c3930 : VerifiedNonhalting4 := ⟨c3930M,
  GhostNGram.check_neverHalts c3930M c3930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3930t_closed)⟩
noncomputable def c3931M : Machine 4 := unpackMachine4 21118883397
noncomputable def c3931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff000fcfefff8303f0f8cf23fc80c100c03cc0ccbf3e
noncomputable def c3931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3931t⟩
theorem c3931t_closed : every (GhostNGram.checkLocal c3931M c3931S 1) c3931t.values = true := by
  decide +kernel
noncomputable def c3931 : VerifiedNonhalting4 := ⟨c3931M,
  GhostNGram.check_neverHalts c3931M c3931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3931t_closed)⟩
noncomputable def c3932M : Machine 4 := unpackMachine4 21374883397
noncomputable def c3932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3fbffe0ccccf23fc80c100c03cc0ccbc3e
noncomputable def c3932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3932t⟩
theorem c3932t_closed : every (GhostNGram.checkLocal c3932M c3932S 1) c3932t.values = true := by
  decide +kernel
noncomputable def c3932 : VerifiedNonhalting4 := ⟨c3932M,
  GhostNGram.check_neverHalts c3932M c3932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3932t_closed)⟩
noncomputable def c3933M : Machine 4 := unpackMachine4 21438883397
noncomputable def c3933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbf3e0cc8cf23fc8fcc0304ccc00c00f00f303c1
noncomputable def c3933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff3fcfc3ffff833333cc33f
noncomputable def c3933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3933tl c3933tr
noncomputable def c3933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3933t⟩
theorem c3933tl_closed : every (GhostNGram.checkLocal c3933M c3933S 1) c3933tl.values = true := by
  decide +kernel
theorem c3933tr_closed : every (GhostNGram.checkLocal c3933M c3933S 1) c3933tr.values = true := by
  decide +kernel
theorem c3933t_closed : every (GhostNGram.checkLocal c3933M c3933S 1) c3933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3933tl c3933tr (by decide +kernel) c3933tl_closed c3933tr_closed
noncomputable def c3933 : VerifiedNonhalting4 := ⟨c3933M,
  GhostNGram.check_neverHalts c3933M c3933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3933t_closed)⟩
noncomputable def c3934M : Machine 4 := unpackMachine4 21566883397
noncomputable def c3934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0ccccfff3fbc3efcfbffe33c83c10cc83cc00c00f00304ff2
noncomputable def c3934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3934t⟩
theorem c3934t_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934t.values = true := by
  decide +kernel
noncomputable def c3934 : VerifiedNonhalting4 := ⟨c3934M,
  GhostNGram.check_neverHalts c3934M c3934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3934t_closed)⟩
noncomputable def c3935M : Machine 4 := unpackMachine4 21630883397
noncomputable def c3935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffefcfbcfe0ccccf23fc80c100c03cc0ccbc3e
noncomputable def c3935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3935t⟩
theorem c3935t_closed : every (GhostNGram.checkLocal c3935M c3935S 1) c3935t.values = true := by
  decide +kernel
noncomputable def c3935 : VerifiedNonhalting4 := ⟨c3935M,
  GhostNGram.check_neverHalts c3935M c3935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3935t_closed)⟩
noncomputable def c3936M : Machine 4 := unpackMachine4 21694883397
noncomputable def c3936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20cc80f233c80c100c03f00f303c1
noncomputable def c3936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0ccc0ff33ffcfef0f8f3efcfbffe
noncomputable def c3936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3936tl c3936tr
noncomputable def c3936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3936t⟩
theorem c3936tl_closed : every (GhostNGram.checkLocal c3936M c3936S 1) c3936tl.values = true := by
  decide +kernel
theorem c3936tr_closed : every (GhostNGram.checkLocal c3936M c3936S 1) c3936tr.values = true := by
  decide +kernel
theorem c3936t_closed : every (GhostNGram.checkLocal c3936M c3936S 1) c3936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3936tl c3936tr (by decide +kernel) c3936tl_closed c3936tr_closed
noncomputable def c3936 : VerifiedNonhalting4 := ⟨c3936M,
  GhostNGram.check_neverHalts c3936M c3936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3936t_closed)⟩
noncomputable def c3937M : Machine 4 := unpackMachine4 21758883397
noncomputable def c3937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff0ccfcfefff80f3f0f8cf23fc80c100c03cc0ccbf3e
noncomputable def c3937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3937t⟩
theorem c3937t_closed : every (GhostNGram.checkLocal c3937M c3937S 1) c3937t.values = true := by
  decide +kernel
noncomputable def c3937 : VerifiedNonhalting4 := ⟨c3937M,
  GhostNGram.check_neverHalts c3937M c3937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3937t_closed)⟩
noncomputable def c3938M : Machine 4 := unpackMachine4 20542891437
noncomputable def c3938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03073fcf3f03fc3ff303cf0f3c3000c0c3000f0cfc
noncomputable def c3938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcf2fcc8cf2f0f8332ccc8ccd03370cdf334f32
noncomputable def c3938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c3938tl c3938tr
noncomputable def c3938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3938t⟩
theorem c3938tl_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938tl.values = true := by
  decide +kernel
theorem c3938tr_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938tr.values = true := by
  decide +kernel
theorem c3938t_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c3938tl c3938tr (by decide +kernel) c3938tl_closed c3938tr_closed
noncomputable def c3938 : VerifiedNonhalting4 := ⟨c3938M,
  GhostNGram.check_neverHalts c3938M c3938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3938t_closed)⟩
noncomputable def c3939M : Machine 4 := unpackMachine4 20542899437
noncomputable def c3939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc034ccd0307ffc00070c1cff3cfc0ff3c3c00c3c3033f0ffc
noncomputable def c3939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcf2fcc8cf2f0f8332ccc8c3200cb032f0c8f32
noncomputable def c3939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3939tl c3939tr
noncomputable def c3939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3939t⟩
theorem c3939tl_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939tl.values = true := by
  decide +kernel
theorem c3939tr_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939tr.values = true := by
  decide +kernel
theorem c3939t_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3939tl c3939tr (by decide +kernel) c3939tl_closed c3939tr_closed
noncomputable def c3939 : VerifiedNonhalting4 := ⟨c3939M,
  GhostNGram.check_neverHalts c3939M c3939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3939t_closed)⟩
noncomputable def c3940M : Machine 4 := unpackMachine4 20542915437
noncomputable def c3940tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f0ff0ffc3cf000c3c3033c03f0
noncomputable def c3940tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3343c13337ffcf3f03fc3ff00c1
noncomputable def c3940tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c3940tll c3940tlr
noncomputable def c3940trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffbc3ef3f8cf23f37fcd0cc8ff2
noncomputable def c3940trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c3940tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c3940trl c3940trr
noncomputable def c3940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3940tl c3940tr
noncomputable def c3940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3940t⟩
theorem c3940tll_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940tll.values = true := by
  decide +kernel
theorem c3940tlr_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940tlr.values = true := by
  decide +kernel
theorem c3940tl_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c3940tll c3940tlr (by decide +kernel) c3940tll_closed c3940tlr_closed
theorem c3940trl_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940trl.values = true := by
  decide +kernel
theorem c3940trr_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940trr.values = true := by
  decide +kernel
theorem c3940tr_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c3940trl c3940trr (by decide +kernel) c3940trl_closed c3940trr_closed
theorem c3940t_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3940tl c3940tr (by decide +kernel) c3940tl_closed c3940tr_closed
noncomputable def c3940 : VerifiedNonhalting4 := ⟨c3940M,
  GhostNGram.check_neverHalts c3940M c3940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3940t_closed)⟩
noncomputable def c3941M : Machine 4 := unpackMachine4 20542931437
noncomputable def c3941tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c3941tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc0cf0f3cfcf3cfc
noncomputable def c3941tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c3941tll c3941tlr
noncomputable def c3941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffffefcfbcfe33fcff20cc8cf23f34ccdf3343cdff37c3e
noncomputable def c3941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3941tl c3941tr
noncomputable def c3941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3941t⟩
theorem c3941tll_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941tll.values = true := by
  decide +kernel
theorem c3941tlr_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941tlr.values = true := by
  decide +kernel
theorem c3941tl_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c3941tll c3941tlr (by decide +kernel) c3941tll_closed c3941tlr_closed
theorem c3941tr_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941tr.values = true := by
  decide +kernel
theorem c3941t_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3941tl c3941tr (by decide +kernel) c3941tl_closed c3941tr_closed
noncomputable def c3941 : VerifiedNonhalting4 := ⟨c3941M,
  GhostNGram.check_neverHalts c3941M c3941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3941t_closed)⟩
noncomputable def c3942M : Machine 4 := unpackMachine4 20542939437
noncomputable def c3942tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3f3c33f3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c3942tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333430d3c37f0d0034c0dfff00010307c0d
noncomputable def c3942tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3942tll c3942tlr
noncomputable def c3942trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8f32fcc8cf230cbc323f37fcd00c8332
noncomputable def c3942trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffcfeffcbc3efcfbffe
noncomputable def c3942tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3942trl c3942trr
noncomputable def c3942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3942tl c3942tr
noncomputable def c3942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3942t⟩
theorem c3942tll_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942tll.values = true := by
  decide +kernel
theorem c3942tlr_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942tlr.values = true := by
  decide +kernel
theorem c3942tl_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3942tll c3942tlr (by decide +kernel) c3942tll_closed c3942tlr_closed
theorem c3942trl_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942trl.values = true := by
  decide +kernel
theorem c3942trr_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942trr.values = true := by
  decide +kernel
theorem c3942tr_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3942trl c3942trr (by decide +kernel) c3942trl_closed c3942trr_closed
theorem c3942t_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3942tl c3942tr (by decide +kernel) c3942tl_closed c3942tr_closed
noncomputable def c3942 : VerifiedNonhalting4 := ⟨c3942M,
  GhostNGram.check_neverHalts c3942M c3942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3942t_closed)⟩
noncomputable def c3943M : Machine 4 := unpackMachine4 20542947437
noncomputable def c3943tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcf030fcfccf3f03c3ccf0ff3cfffc003f0fcfc3f0f0000c3f030ff3c0f03c
noncomputable def c3943tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3040fc13fff00ffc0fff3fffc3cff003fc0cff0fcfcfc3f03cfcff3f3f3fc
noncomputable def c3943tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c3943tll c3943tlr
noncomputable def c3943trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf8f33e0ffc83cf20cfc8f03e03ccbffcd00ccbf3cdfc334f3cd3ff3430f2
noncomputable def c3943trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc3fff3f3fc0cff0f3fffcff3fff8fcfe3cffbff3e0fcf8ff3e3c3f830ff
noncomputable def c3943tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c3943trl c3943trr
noncomputable def c3943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c3943tl c3943tr
noncomputable def c3943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c3943t⟩
theorem c3943tll_closed : every (GhostNGram.checkLocal c3943M c3943S 2) c3943tll.values = true := by
  decide +kernel
theorem c3943tlr_closed : every (GhostNGram.checkLocal c3943M c3943S 2) c3943tlr.values = true := by
  decide +kernel
theorem c3943tl_closed : every (GhostNGram.checkLocal c3943M c3943S 2) c3943tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c3943tll c3943tlr (by decide +kernel) c3943tll_closed c3943tlr_closed
theorem c3943trl_closed : every (GhostNGram.checkLocal c3943M c3943S 2) c3943trl.values = true := by
  decide +kernel
theorem c3943trr_closed : every (GhostNGram.checkLocal c3943M c3943S 2) c3943trr.values = true := by
  decide +kernel
theorem c3943tr_closed : every (GhostNGram.checkLocal c3943M c3943S 2) c3943tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c3943trl c3943trr (by decide +kernel) c3943trl_closed c3943trr_closed
theorem c3943t_closed : every (GhostNGram.checkLocal c3943M c3943S 2) c3943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c3943tl c3943tr (by decide +kernel) c3943tl_closed c3943tr_closed
noncomputable def c3943 : VerifiedNonhalting4 := ⟨c3943M,
  GhostNGram.check_neverHalts c3943M c3943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3943t_closed)⟩
noncomputable def c3944M : Machine 4 := unpackMachine4 20542955437
noncomputable def c3944tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c3944tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf07ffc03043fc03f0cfcf3f0ffc
noncomputable def c3944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c3944tll c3944tlr
noncomputable def c3944trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf8ff2f0f8332f334fcdff34cf2
noncomputable def c3944trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ffff833f3cfccff
noncomputable def c3944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3944trl c3944trr
noncomputable def c3944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3944tl c3944tr
noncomputable def c3944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3944t⟩
theorem c3944tll_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944tll.values = true := by
  decide +kernel
theorem c3944tlr_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944tlr.values = true := by
  decide +kernel
theorem c3944tl_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c3944tll c3944tlr (by decide +kernel) c3944tll_closed c3944tlr_closed
theorem c3944trl_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944trl.values = true := by
  decide +kernel
theorem c3944trr_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944trr.values = true := by
  decide +kernel
theorem c3944tr_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3944trl c3944trr (by decide +kernel) c3944trl_closed c3944trr_closed
theorem c3944t_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3944tl c3944tr (by decide +kernel) c3944tl_closed c3944tr_closed
noncomputable def c3944 : VerifiedNonhalting4 := ⟨c3944M,
  GhostNGram.check_neverHalts c3944M c3944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3944t_closed)⟩
noncomputable def c3945M : Machine 4 := unpackMachine4 20542971437
noncomputable def c3945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3e33fc33233f7cfd33cbffc0ff0ffc33f0030f0c3c3cf3f00c1
noncomputable def c3945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3945t⟩
theorem c3945t_closed : every (GhostNGram.checkLocal c3945M c3945S 1) c3945t.values = true := by
  decide +kernel
noncomputable def c3945 : VerifiedNonhalting4 := ⟨c3945M,
  GhostNGram.check_neverHalts c3945M c3945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3945t_closed)⟩
noncomputable def c3946M : Machine 4 := unpackMachine4 20542979437
noncomputable def c3946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c1f0f7c013ff3ffc0304cfcf3f03f000c3c30f0f03fc
noncomputable def c3946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfffff80fff3fcc3ef0f8cf2f3f43323fcbcfe
noncomputable def c3946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3946tl c3946tr
noncomputable def c3946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3946t⟩
theorem c3946tl_closed : every (GhostNGram.checkLocal c3946M c3946S 1) c3946tl.values = true := by
  decide +kernel
theorem c3946tr_closed : every (GhostNGram.checkLocal c3946M c3946S 1) c3946tr.values = true := by
  decide +kernel
theorem c3946t_closed : every (GhostNGram.checkLocal c3946M c3946S 1) c3946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3946tl c3946tr (by decide +kernel) c3946tl_closed c3946tr_closed
noncomputable def c3946 : VerifiedNonhalting4 := ⟨c3946M,
  GhostNGram.check_neverHalts c3946M c3946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3946t_closed)⟩
noncomputable def c3947M : Machine 4 := unpackMachine4 20542987437
noncomputable def c3947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3e33fc33233f7cfd33cbffc0ff0ffc33f0030f0c3c3cf3f00c1
noncomputable def c3947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3947t⟩
theorem c3947t_closed : every (GhostNGram.checkLocal c3947M c3947S 1) c3947t.values = true := by
  decide +kernel
noncomputable def c3947 : VerifiedNonhalting4 := ⟨c3947M,
  GhostNGram.check_neverHalts c3947M c3947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3947t_closed)⟩
noncomputable def c3948M : Machine 4 := unpackMachine4 20542995437
noncomputable def c3948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c3948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fccf233f7cfd0ccbc3e
noncomputable def c3948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3948tl c3948tr
noncomputable def c3948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3948t⟩
theorem c3948tl_closed : every (GhostNGram.checkLocal c3948M c3948S 1) c3948tl.values = true := by
  decide +kernel
theorem c3948tr_closed : every (GhostNGram.checkLocal c3948M c3948S 1) c3948tr.values = true := by
  decide +kernel
theorem c3948t_closed : every (GhostNGram.checkLocal c3948M c3948S 1) c3948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3948tl c3948tr (by decide +kernel) c3948tl_closed c3948tr_closed
noncomputable def c3948 : VerifiedNonhalting4 := ⟨c3948M,
  GhostNGram.check_neverHalts c3948M c3948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3948t_closed)⟩
noncomputable def c3949M : Machine 4 := unpackMachine4 20543011437
noncomputable def c3949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3e33fc33233f7cfd33cbffc0ff0ffc33f0030f0c3c3cf3f00c1
noncomputable def c3949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3949t⟩
theorem c3949t_closed : every (GhostNGram.checkLocal c3949M c3949S 1) c3949t.values = true := by
  decide +kernel
noncomputable def c3949 : VerifiedNonhalting4 := ⟨c3949M,
  GhostNGram.check_neverHalts c3949M c3949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3949t_closed)⟩
noncomputable def c3950M : Machine 4 := unpackMachine4 20543019437
noncomputable def c3950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfff00c10f07cfc0ff3c3c00c3c3033f0ffc
noncomputable def c3950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff8cfff3fcff2f0f83323ff7ffd33cbcfe
noncomputable def c3950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3950tl c3950tr
noncomputable def c3950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3950t⟩
theorem c3950tl_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950tl.values = true := by
  decide +kernel
theorem c3950tr_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950tr.values = true := by
  decide +kernel
theorem c3950t_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3950tl c3950tr (by decide +kernel) c3950tl_closed c3950tr_closed
noncomputable def c3950 : VerifiedNonhalting4 := ⟨c3950M,
  GhostNGram.check_neverHalts c3950M c3950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3950t_closed)⟩
noncomputable def c3951M : Machine 4 := unpackMachine4 20543027437
noncomputable def c3951tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc0c3f0f0fcfc3f0f03c000c3f03003fc3f03c
noncomputable def c3951tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f07fffc003043ffc3cff3f3fc03ff0fffc
noncomputable def c3951tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c3951tll c3951tlr
noncomputable def c3951trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fe0ffc8f03e3c3f830f2fc3f4033203cc833f2
noncomputable def c3951trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffc33fffcff8fffe0c3fc0fff
noncomputable def c3951tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c3951trl c3951trr
noncomputable def c3951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c3951tl c3951tr
noncomputable def c3951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3951t⟩
theorem c3951tll_closed : every (GhostNGram.checkLocal c3951M c3951S 2) c3951tll.values = true := by
  decide +kernel
theorem c3951tlr_closed : every (GhostNGram.checkLocal c3951M c3951S 2) c3951tlr.values = true := by
  decide +kernel
theorem c3951tl_closed : every (GhostNGram.checkLocal c3951M c3951S 2) c3951tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c3951tll c3951tlr (by decide +kernel) c3951tll_closed c3951tlr_closed
theorem c3951trl_closed : every (GhostNGram.checkLocal c3951M c3951S 2) c3951trl.values = true := by
  decide +kernel
theorem c3951trr_closed : every (GhostNGram.checkLocal c3951M c3951S 2) c3951trr.values = true := by
  decide +kernel
theorem c3951tr_closed : every (GhostNGram.checkLocal c3951M c3951S 2) c3951tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c3951trl c3951trr (by decide +kernel) c3951trl_closed c3951trr_closed
theorem c3951t_closed : every (GhostNGram.checkLocal c3951M c3951S 2) c3951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c3951tl c3951tr (by decide +kernel) c3951tl_closed c3951tr_closed
noncomputable def c3951 : VerifiedNonhalting4 := ⟨c3951M,
  GhostNGram.check_neverHalts c3951M c3951S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3951t_closed)⟩
noncomputable def c3952M : Machine 4 := unpackMachine4 20543035437
noncomputable def c3952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf04cfd3ff3ffc0304cfcf3f03f000c3c30f0f03fc
noncomputable def c3952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0fbcfe0cc8cf23fcbffe
noncomputable def c3952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3952tl c3952tr
noncomputable def c3952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3952t⟩
theorem c3952tl_closed : every (GhostNGram.checkLocal c3952M c3952S 1) c3952tl.values = true := by
  decide +kernel
theorem c3952tr_closed : every (GhostNGram.checkLocal c3952M c3952S 1) c3952tr.values = true := by
  decide +kernel
theorem c3952t_closed : every (GhostNGram.checkLocal c3952M c3952S 1) c3952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3952tl c3952tr (by decide +kernel) c3952tl_closed c3952tr_closed
noncomputable def c3952 : VerifiedNonhalting4 := ⟨c3952M,
  GhostNGram.check_neverHalts c3952M c3952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3952t_closed)⟩
noncomputable def c3953M : Machine 4 := unpackMachine4 20542899457
noncomputable def c3953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334032c30700d3337ffc00073fc00c03fc3ff00c1
noncomputable def c3953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccf2f3cbc3eccc8f3230cbc320ccbf32
noncomputable def c3953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3953tl c3953tr
noncomputable def c3953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3953t⟩
theorem c3953tl_closed : every (GhostNGram.checkLocal c3953M c3953S 1) c3953tl.values = true := by
  decide +kernel
theorem c3953tr_closed : every (GhostNGram.checkLocal c3953M c3953S 1) c3953tr.values = true := by
  decide +kernel
theorem c3953t_closed : every (GhostNGram.checkLocal c3953M c3953S 1) c3953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3953tl c3953tr (by decide +kernel) c3953tl_closed c3953tr_closed
noncomputable def c3953 : VerifiedNonhalting4 := ⟨c3953M,
  GhostNGram.check_neverHalts c3953M c3953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3953t_closed)⟩
noncomputable def c3954M : Machine 4 := unpackMachine4 20542915457
noncomputable def c3954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd0cc83c133343cd3fc03fc00c0cf00fc00c1
noncomputable def c3954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ff3fff0ff33fc3fffffb03f3fcbc3ef3f80ff
noncomputable def c3954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3954tl c3954tr
noncomputable def c3954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3954t⟩
theorem c3954tl_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954tl.values = true := by
  decide +kernel
theorem c3954tr_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954tr.values = true := by
  decide +kernel
theorem c3954t_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3954tl c3954tr (by decide +kernel) c3954tl_closed c3954tr_closed
noncomputable def c3954 : VerifiedNonhalting4 := ⟨c3954M,
  GhostNGram.check_neverHalts c3954M c3954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3954t_closed)⟩
noncomputable def c3955M : Machine 4 := unpackMachine4 20542939457
noncomputable def c3955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0d333430d3037c0d3c340010304ffc00c03fcfff000d
noncomputable def c3955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3cbc3efcf8f32fccbc3200c8c320cc8cf2
noncomputable def c3955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3955tl c3955tr
noncomputable def c3955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3955t⟩
theorem c3955tl_closed : every (GhostNGram.checkLocal c3955M c3955S 1) c3955tl.values = true := by
  decide +kernel
theorem c3955tr_closed : every (GhostNGram.checkLocal c3955M c3955S 1) c3955tr.values = true := by
  decide +kernel
theorem c3955t_closed : every (GhostNGram.checkLocal c3955M c3955S 1) c3955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3955tl c3955tr (by decide +kernel) c3955tl_closed c3955tr_closed
noncomputable def c3955 : VerifiedNonhalting4 := ⟨c3955M,
  GhostNGram.check_neverHalts c3955M c3955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3955t_closed)⟩
noncomputable def c3956M : Machine 4 := unpackMachine4 20542955457
noncomputable def c3956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8ccd3f340c100c00f00ff03c1
noncomputable def c3956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc33f33ffcfe3fcbc3efcfbffe
noncomputable def c3956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3956tl c3956tr
noncomputable def c3956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3956t⟩
theorem c3956tl_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956tl.values = true := by
  decide +kernel
theorem c3956tr_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956tr.values = true := by
  decide +kernel
theorem c3956t_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3956tl c3956tr (by decide +kernel) c3956tl_closed c3956tr_closed
noncomputable def c3956 : VerifiedNonhalting4 := ⟨c3956M,
  GhostNGram.check_neverHalts c3956M c3956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3956t_closed)⟩
noncomputable def c3957M : Machine 4 := unpackMachine4 20542971457
noncomputable def c3957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd0f07c010307c3d3ff3cfc0ff03f000c3c30f0f3ffc
noncomputable def c3957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfffff80fff3fcc3ef0f8cf2fff43323fcbcfe
noncomputable def c3957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3957tl c3957tr
noncomputable def c3957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3957t⟩
theorem c3957tl_closed : every (GhostNGram.checkLocal c3957M c3957S 1) c3957tl.values = true := by
  decide +kernel
theorem c3957tr_closed : every (GhostNGram.checkLocal c3957M c3957S 1) c3957tr.values = true := by
  decide +kernel
theorem c3957t_closed : every (GhostNGram.checkLocal c3957M c3957S 1) c3957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3957tl c3957tr (by decide +kernel) c3957tl_closed c3957tr_closed
noncomputable def c3957 : VerifiedNonhalting4 := ⟨c3957M,
  GhostNGram.check_neverHalts c3957M c3957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3957t_closed)⟩
noncomputable def c3958M : Machine 4 := unpackMachine4 20542979457
noncomputable def c3958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4ffd0f07c3d33f7ffcf0043fc00c03f03ff00c1
noncomputable def c3958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff03fccfff3ffc3ef3f8ff20cc8cf230fbffe
noncomputable def c3958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3958tl c3958tr
noncomputable def c3958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3958t⟩
theorem c3958tl_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958tl.values = true := by
  decide +kernel
theorem c3958tr_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958tr.values = true := by
  decide +kernel
theorem c3958t_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3958tl c3958tr (by decide +kernel) c3958tl_closed c3958tr_closed
noncomputable def c3958 : VerifiedNonhalting4 := ⟨c3958M,
  GhostNGram.check_neverHalts c3958M c3958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3958t_closed)⟩
noncomputable def c3959M : Machine 4 := unpackMachine4 20542987457
noncomputable def c3959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccf2f0f8cfd00c03fc0304332
noncomputable def c3959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3959t⟩
theorem c3959t_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959t.values = true := by
  decide +kernel
noncomputable def c3959 : VerifiedNonhalting4 := ⟨c3959M,
  GhostNGram.check_neverHalts c3959M c3959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3959t_closed)⟩
noncomputable def c3960M : Machine 4 := unpackMachine4 20543011457
noncomputable def c3960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccf2f0f8cfd00c03fc0304332
noncomputable def c3960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3960t⟩
theorem c3960t_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960t.values = true := by
  decide +kernel
noncomputable def c3960 : VerifiedNonhalting4 := ⟨c3960M,
  GhostNGram.check_neverHalts c3960M c3960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3960t_closed)⟩
noncomputable def c3961M : Machine 4 := unpackMachine4 20543019457
noncomputable def c3961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffffff8cfff0f8cf23fcbcfe3ff4cfd0ff40c100c03fc0f04332
noncomputable def c3961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3961t⟩
theorem c3961t_closed : every (GhostNGram.checkLocal c3961M c3961S 1) c3961t.values = true := by
  decide +kernel
noncomputable def c3961 : VerifiedNonhalting4 := ⟨c3961M,
  GhostNGram.check_neverHalts c3961M c3961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3961t_closed)⟩
noncomputable def c3962M : Machine 4 := unpackMachine4 20543035457
noncomputable def c3962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffcfe3fcbc3efff833233f4ffd03040300fc03fc0f04cf2
noncomputable def c3962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3962t⟩
theorem c3962t_closed : every (GhostNGram.checkLocal c3962M c3962S 1) c3962t.values = true := by
  decide +kernel
noncomputable def c3962 : VerifiedNonhalting4 := ⟨c3962M,
  GhostNGram.check_neverHalts c3962M c3962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3962t_closed)⟩
noncomputable def c3963M : Machine 4 := unpackMachine4 20542883477
noncomputable def c3963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcffe33fbcfefff8ff20cc8cf203040300fc03fc0f07c3e
noncomputable def c3963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3963t⟩
theorem c3963t_closed : every (GhostNGram.checkLocal c3963M c3963S 1) c3963t.values = true := by
  decide +kernel
noncomputable def c3963 : VerifiedNonhalting4 := ⟨c3963M,
  GhostNGram.check_neverHalts c3963M c3963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3963t_closed)⟩
noncomputable def c3964M : Machine 4 := unpackMachine4 20542883497
noncomputable def c3964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff33cbc3e03040300ff0332
noncomputable def c3964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3964t⟩
theorem c3964t_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964t.values = true := by
  decide +kernel
noncomputable def c3964 : VerifiedNonhalting4 := ⟨c3964M,
  GhostNGram.check_neverHalts c3964M c3964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3964t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
