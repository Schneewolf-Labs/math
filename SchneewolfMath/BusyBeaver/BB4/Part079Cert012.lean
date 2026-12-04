import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c829M : Machine 4 := unpackMachine4 5832783207
noncomputable def c829tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc4cf1f3c43f1c0c40f10000c0000c70f1
noncomputable def c829tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c80f2c3c8cf2c3f43fd00f703d03f73fd
noncomputable def c829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c829tll c829tlr
noncomputable def c829trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffce00cf0330f3b3cecfc8ff2ffc8fce
noncomputable def c829trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccf303fc0f033fccf
noncomputable def c829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c829trl c829trr
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c829t⟩
theorem c829tll_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tll.values = true := by
  decide +kernel
theorem c829tlr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tlr.values = true := by
  decide +kernel
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c829tll c829tlr (by decide +kernel) c829tll_closed c829tlr_closed
theorem c829trl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829trl.values = true := by
  decide +kernel
theorem c829trr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829trr.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c829trl c829trr (by decide +kernel) c829trl_closed c829trr_closed
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 5835983207
noncomputable def c830tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc403dcfc7cf10fc4ff1c3c703103c7c000000c0000c4cf1
noncomputable def c830tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3cbffdcff4ffd00c8cfdf3f40fd30f7c3dc3f43fd
noncomputable def c830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c830tll c830tlr
noncomputable def c830trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce00cf3cec3383ce3f3bff2003b3f2f3c83f23fc80ce
noncomputable def c830trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3fc0f033f00f30cc00f303f0cf
noncomputable def c830tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c830trl c830trr
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c830t⟩
theorem c830tll_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tll.values = true := by
  decide +kernel
theorem c830tlr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tlr.values = true := by
  decide +kernel
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c830tll c830tlr (by decide +kernel) c830tll_closed c830tlr_closed
theorem c830trl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830trl.values = true := by
  decide +kernel
theorem c830trr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830trr.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c830trl c830trr (by decide +kernel) c830trl_closed c830trr_closed
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 5839183207
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcbcf20fcb0f2c0f40f233cbcf1c3c4cf1c0c4000300003103c403d
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccff03f00f303c0cfc0cffce00cf3ceffc83ce3f3800f
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 5845583207
noncomputable def c832tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c40031030c430f103c033f00000033000cf00333c0
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f330cccf330c03c03ce330f4cf3d003c8c033
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c832t⟩
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 2) c832tl.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 2) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 2) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 5864783207
noncomputable def c833tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc4cf1f3c43f1c0c40f10000c0000c70f1
noncomputable def c833tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233c8ffdfff40f2f3f43fd00f703d33f73fd
noncomputable def c833tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c833tll c833tlr
noncomputable def c833trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033003cffefff8033ffc83fe0fcb3f23fcb3fe
noncomputable def c833trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccf303fc0f033fccf
noncomputable def c833tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c833trl c833trr
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c833t⟩
theorem c833tll_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tll.values = true := by
  decide +kernel
theorem c833tlr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tlr.values = true := by
  decide +kernel
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c833tll c833tlr (by decide +kernel) c833tll_closed c833tlr_closed
theorem c833trl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833trl.values = true := by
  decide +kernel
theorem c833trr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833trr.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c833trl c833trr (by decide +kernel) c833trl_closed c833trr_closed
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 5867983207
noncomputable def c834tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc403dcfc7cf10fc4ff1c3c703103c7c000000c0000c4cf1
noncomputable def c834tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3cbffdcff4ffdf0c8cfdf3f40fd30f7c3dc3f43fd
noncomputable def c834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c834tll c834tlr
noncomputable def c834trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe00cf3fef3f83fe3ffbff2f0fb3f2f3c83f23fc8cfe
noncomputable def c834trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3fc0f033f00ff0cc00f303f0cf
noncomputable def c834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c834trl c834trr
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c834t⟩
theorem c834tll_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tll.values = true := by
  decide +kernel
theorem c834tlr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tlr.values = true := by
  decide +kernel
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c834tll c834tlr (by decide +kernel) c834tll_closed c834tlr_closed
theorem c834trl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834trl.values = true := by
  decide +kernel
theorem c834trr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834trr.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c834trl c834trr (by decide +kernel) c834trl_closed c834trr_closed
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 5871183207
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf203c803dc0f70f233c40f1c3c40310000c00c0c7cf1
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303f033c03fc0ffffb3fe3ffbff2cfc8ff20ff8033
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 5880783207
noncomputable def c836tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc4cf1f3c43f1c0c40f10000c0000c70f1
noncomputable def c836tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c80f2c3c8cf2cff4ffd00f703d0ff7ffd
noncomputable def c836tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c836tll c836tlr
noncomputable def c836trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffe00cf0330ffb3fecfc8ff2ffc8ffe
noncomputable def c836trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccf303fc0f033fccf
noncomputable def c836tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c836trl c836trr
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c836t⟩
theorem c836tll_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tll.values = true := by
  decide +kernel
theorem c836tlr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tlr.values = true := by
  decide +kernel
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c836tll c836tlr (by decide +kernel) c836tll_closed c836tlr_closed
theorem c836trl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836trl.values = true := by
  decide +kernel
theorem c836trr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836trr.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c836trl c836trr (by decide +kernel) c836trl_closed c836trr_closed
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 5883983207
noncomputable def c837tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc3c4cf1f3c70310000c0000c40f1
noncomputable def c837tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcbcf203cb0f233c83f2
noncomputable def c837tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c837tll c837tlr
noncomputable def c837trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00fc03c033cff8ffefffb033
noncomputable def c837trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c837tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c837trl c837trr
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c837t⟩
theorem c837tll_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tll.values = true := by
  decide +kernel
theorem c837tlr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tlr.values = true := by
  decide +kernel
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c837tll c837tlr (by decide +kernel) c837tll_closed c837tlr_closed
theorem c837trl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837trl.values = true := by
  decide +kernel
theorem c837trr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837trr.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c837trl c837trr (by decide +kernel) c837trl_closed c837trr_closed
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 5826391207
noncomputable def c838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcf2c3c8cf2c0cc03dc0f40310000c00c0c40f2
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c838t⟩
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  decide +kernel
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 5826399327
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f30c03cc03d003c8c0330c030f00c000033000000300031
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 2) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 5826399527
noncomputable def c840tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ff333fccf3f330fc033f003fc0fcf03fc03c0f003c000003300003f0030fc
noncomputable def c840tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c3f0f30fcc30f3033cccff3033c80f3d003c80f31cfff00031300f4c033
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c840t⟩
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tl.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tr.values = true := by
  decide +kernel
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 2) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 5893447327
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cc300f003c800ce3033800310c0c4000c00000c000c00333031
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 2) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 5893447547
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f203cb0f233c8c3103c4031000003cc0c70f1
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f303fc0fc3380333fcbff2033b033
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 5896695207
noncomputable def c843t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cc300f003c800ce3033b303100034003100000c0000c0c7000d
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c843t⟩
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 2) c843t.values = true := by
  decide +kernel
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 5909455207
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f1cf3c73331030c73c31cfcc43f00000c4330000000030003c033031
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0f03cc333300cccc3333cccccce30f3800f2cffc40c0d30338cfce
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 2) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 5909463207
noncomputable def c845tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc4c031cc0c4f300000003300ccc000031
noncomputable def c845tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c83c0dcf034cc0d30cc7300d03037cc0d
noncomputable def c845tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197425) c845tll c845tlr
noncomputable def c845trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033b3cf23033bccf2cc3c80cf2333c83cf2
noncomputable def c845trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc3c330fccc3c300ff00ccc0f3f03ccf00f
noncomputable def c845tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c845trl c845trr
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c845t⟩
theorem c845tll_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tll.values = true := by
  decide +kernel
theorem c845tlr_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tlr.values = true := by
  decide +kernel
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197425) c845tll c845tlr (by decide +kernel) c845tll_closed c845tlr_closed
theorem c845trl_closed : every (GhostNGram.checkLocal c845M c845S 2) c845trl.values = true := by
  decide +kernel
theorem c845trr_closed : every (GhostNGram.checkLocal c845M c845S 2) c845trr.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c845trl c845trr (by decide +kernel) c845trl_closed c845trr_closed
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 2) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 5909479207
noncomputable def c846tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0c73031030c43f0000000330003c000031
noncomputable def c846tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc433f1ccfc43cf1cfcc430f1cc3c73cf1
noncomputable def c846tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c846tll c846tlr
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03ccf330c03cc333330cc033303ccccfce30f380fce333380c0d003c8c0ce00f38c033
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c846t⟩
theorem c846tll_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tll.values = true := by
  decide +kernel
theorem c846tlr_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tlr.values = true := by
  decide +kernel
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c846tll c846tlr (by decide +kernel) c846tll_closed c846tlr_closed
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 2) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 5909495207
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc73ff1cfcc730f1cf3c73031cf0c43f00000003300000c73331
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03ccc3330ccccf3330f38cfce003c8c0ce33338c033
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 2) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 5909503207
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc73ff1cfcc730f1cf3c73031cf0c43f00000003300000c73331
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03ccc3330ccccf3330f38cfce003c8c0ce33338c033
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 2) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 5909519207
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f1cc3c73cf1cccc43c31cf0c73f31cc0c400310c0c433000000003000fc000c31
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c3c0f30cccc033330cccf3333f38ccce30f3800ce0303400f2303380033
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 2) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 5909535207
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f003c8c0ce300cf3031000003300000c40c3d
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 2) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 5909543207
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c73cf10fcc43331cccc73f31030c40031cc0c433000000003000fc033c31
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c3c0f30cccc033330cccf3330f380cce3333800f2cffc40c3d30338cfce
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 2) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 5909583207
noncomputable def c852tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x14b3ca04ea4800028100000008a040006602281000f99d2ca00751674b30000000004000005b30100000e02d2ca00754e74b30
noncomputable def c852tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14c4db339d1531259ce7454c4ce739d1531399ce7454c480059d100013a59e74003ce96ca93a934b667054c480b39d1
noncomputable def c852tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23685021) c852tll c852tlr
noncomputable def c852trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d4000122cea64e73a263a9999ce8980755b33a2601d40016898ea600b3a2600010114e0800059e538200014b66078ea61673a26
noncomputable def c852trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xea666744db3a9802d136cea616744db3a9939d136c075169663f000e000945c003e602517000f4b3d45c0754e9663f
noncomputable def c852tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31502566539) c852trl c852trr
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x296cce962d2d99d273a167401696ccf339ce732ce602ced9852cf000b98080010000), (unpackWindows 4 3 5 0x3a9803a80038000), c852t⟩
theorem c852tll_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tll.values = true := by
  decide +kernel
theorem c852tlr_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tlr.values = true := by
  decide +kernel
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23685021) c852tll c852tlr (by decide +kernel) c852tll_closed c852tlr_closed
theorem c852trl_closed : every (GhostNGram.checkLocal c852M c852S 2) c852trl.values = true := by
  decide +kernel
theorem c852trr_closed : every (GhostNGram.checkLocal c852M c852S 2) c852trr.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31502566539) c852trl c852trr (by decide +kernel) c852trl_closed c852trr_closed
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 2) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 5909591207
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc73ff1cfcc730f1cf3c73031cf0c43f00000003300000c73331
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03ccc3330ccccf3330f38cfce003c8c0ce33338c033
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 2) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 5909599207
noncomputable def c854tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c43331cc0c40c310f0c43f00000c4330000000030003c003031
noncomputable def c854tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff10c0f433f1ccfc43ff1cc3c43cf10fcc73f310c3c73cf1
noncomputable def c854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c854tll c854tlr
noncomputable def c854trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc03330f380fce33f380cce3333800ce0f0f400f23033803ce
noncomputable def c854trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f0033c000f0c03c0c0f03ccccf33330cc033330ccc00f3
noncomputable def c854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c854trl c854trr
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c854t⟩
theorem c854tll_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tll.values = true := by
  decide +kernel
theorem c854tlr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tlr.values = true := by
  decide +kernel
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c854tll c854tlr (by decide +kernel) c854tll_closed c854tlr_closed
theorem c854trl_closed : every (GhostNGram.checkLocal c854M c854S 2) c854trl.values = true := by
  decide +kernel
theorem c854trr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854trr.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c854trl c854trr (by decide +kernel) c854trl_closed c854trr_closed
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 2) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 5912655207
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33331cc037303100cc4333133300003100000c000303003031
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0cc3cc033303ccccf3303380cce003c80cf200338ccce
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 2) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 5912735207
noncomputable def c856tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303dcc0f403310ccc733313f300003100000f0003c3033031
noncomputable def c856tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0cc3cc033303ccccf3303380ccecccf400f2033c8ccce
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c856t⟩
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tl.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tr.values = true := by
  decide +kernel
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 2) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 5915855207
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x13b40e080003ed081e00000114e0807ada739d901eafb4e7640005a1038201ea27da704f9a80005153e6a0009ea4ec4800028100000000403355000010000000008a0407ace739d9
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf69dab0c07c8005adb000efb42b0c076000048b000e000985c003ce76ac3000efb4ed58003ce73b56000f69ced5800380b6cb2000169da0780760005b2601f2013ed5800389f6866
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82274334) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169da73b09f67da769ce739bed0009e00140010000), (unpackWindows 5 3 5 0xf93e6a03b00038000), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 2) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82274334) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 5915935207
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbc3d0ccb332c0c4c310003c0000c4c3d
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf3f3ccc0f033b0cec3c8cf2f3cb033
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 5941463207
noncomputable def c859tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x214058409000005011d03400001404d58e000005013564c015b710134180056dc40000000000080000070056dc400004c015b7101340900000501
noncomputable def c859tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x134000056c9800140056cb7135650015b2dc40000002147020134056dc7d8564d015b71f610000056dc5074000015b7144d40d5856dc5136140d0001566d
noncomputable def c859tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 285142878785045) c859tll c859tlr
noncomputable def c859trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x7400000342d035615b2d352593400000240d0610000009030004db71f8508d5936dc7e1424184000056c9801d000015b3640d5800054ce8000015b2d352
noncomputable def c859trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x164e115b7107f59340000561bd38500056cd730138456dc41fcd5930056d02f4d0600000405c0007000090170004c015b40bc04d00001586f
noncomputable def c859tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 234827336912919) c859trl c859trr
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 392319492774694) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x56dc0056c0005000080000), (unpackWindows 14 3 6 0x5938404e14d06103563564c00134e14106105934004d000742140d0001c0000), c859t⟩
theorem c859tll_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tll.values = true := by
  decide +kernel
theorem c859tlr_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tlr.values = true := by
  decide +kernel
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 285142878785045) c859tll c859tlr (by decide +kernel) c859tll_closed c859tlr_closed
theorem c859trl_closed : every (GhostNGram.checkLocal c859M c859S 2) c859trl.values = true := by
  decide +kernel
theorem c859trr_closed : every (GhostNGram.checkLocal c859M c859S 2) c859trr.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 234827336912919) c859trl c859trr (by decide +kernel) c859trl_closed c859trr_closed
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 2) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 392319492774694) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 5941471207
noncomputable def c860tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x1e740d16188f49a0b9d03458623d26878b70d00000f49a279d07a18a56525878b71e862959496001d03458623d2681e741e862959496000000218a56525800741e8629594960058b70000586240000000000000080000001c0005862407962dc0001618900b9d07a18a565258
noncomputable def c860tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0xb9d07801618962d9e741e00586258b401d07801618962d0000008a5652140400000001618961d1e741e00586258b5e2dc2400000050100740d0000001404b71e2c0005862701d078b00016189c2741e2c0005862702dc4090000001404000000000008501
noncomputable def c860tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2854441335960883816) c860tlll c860tllr
noncomputable def c860tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x58b00586295c507962c01618a5712e740d1618a5699401d034586295a651e740d1618a5699679d034586295a652e79d08623d278d5e2e742188f49e351e79d08623d278d4000742188f49e3541e2dc0003d278d5c78b70000f49e350079d08623d278d679e742188f49e35
noncomputable def c860tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0xb70d68000000f1658b710000005849800000000021470271e2dc8a565255e5e2dc34000015a850000009594851c08b9e7422959495799e79d08a565255e5e2e7422959495790001d08a565255e401e7422959495791e79d08a565255e5078b72295949579
noncomputable def c860tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2051779682387928433) c860tlrl c860tlrr
noncomputable def c860tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2174613548030268973) c860tll c860tlr
noncomputable def c860trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x1e79e79594959d08b9e79e5652567420079e79594959d09078b9e56525674271e2e79594959d09e2e79e5652567420000079594959d08b71e5858629592e0001d000000584d8741e5858629592e71e2dc000005849800005858629592e9d07961618a564b800079e565256742
noncomputable def c860trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0xb71e58000584b8a1d035a0058623e58741e58000584b8a2dc78b9594959dc8000058000584b8a9d07960001612e2a79d07858623cb4a1d078b9594959dc879d07858623cb4a78b71e00000f2d2801d07858623cb4a2e741e16188f2d2a741e2e565256772
noncomputable def c860trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2854853239950894914) c860trll c860trlr
noncomputable def c860trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x78b9d0862959352c79e74218a564d4b0001d0862959352c741e2c016189c3f9d078b00586270fc01e74218a564d4b0000078a5652405de58b70000001017000007000002405c000740000000d0b58b710000000240dc78b700000009030162dc000000405cb71e2c000001c3f
noncomputable def c860trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x1c7962c000015c8741e2dc000161362c00162c000015c872e79e78a5652415e79e79e29594905741e58b000005721c01e79e29594905778b9e78a5652415d078b9e2959490579e79d0862959352c00079e29594905771e2e78a5652415c79e79e295949057
noncomputable def c860trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 837234268141145419) c860trrl c860trrr
noncomputable def c860tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2828496411603537814) c860trl c860trr
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1186899712440099110) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 6 0x1618a50058620001618629598a565216188f00000f000005000002000000), (unpackWindows 41 4 6 0x9e79e72e79e71e79e778b9e70079e771e2e741e2e70001e778b71e9e741e2e741e1e741e00741e71e2dc41e2dc7962dc0162dc2dc7969d07961d07960000169e79d02e79d01e79d078b9d00079d058b7100001d078b70d9e740d2e740d1e740d00740d2dc78b9d078b1d078b71e58b41e58b00058b000007000000), c860t⟩
theorem c860tlll_closed : every (GhostNGram.checkLocal c860M c860S 3) c860tlll.values = true := by
  decide +kernel
theorem c860tllr_closed : every (GhostNGram.checkLocal c860M c860S 3) c860tllr.values = true := by
  decide +kernel
theorem c860tll_closed : every (GhostNGram.checkLocal c860M c860S 3) c860tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2854441335960883816) c860tlll c860tllr (by decide +kernel) c860tlll_closed c860tllr_closed
theorem c860tlrl_closed : every (GhostNGram.checkLocal c860M c860S 3) c860tlrl.values = true := by
  decide +kernel
theorem c860tlrr_closed : every (GhostNGram.checkLocal c860M c860S 3) c860tlrr.values = true := by
  decide +kernel
theorem c860tlr_closed : every (GhostNGram.checkLocal c860M c860S 3) c860tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2051779682387928433) c860tlrl c860tlrr (by decide +kernel) c860tlrl_closed c860tlrr_closed
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 3) c860tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2174613548030268973) c860tll c860tlr (by decide +kernel) c860tll_closed c860tlr_closed
theorem c860trll_closed : every (GhostNGram.checkLocal c860M c860S 3) c860trll.values = true := by
  decide +kernel
theorem c860trlr_closed : every (GhostNGram.checkLocal c860M c860S 3) c860trlr.values = true := by
  decide +kernel
theorem c860trl_closed : every (GhostNGram.checkLocal c860M c860S 3) c860trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2854853239950894914) c860trll c860trlr (by decide +kernel) c860trll_closed c860trlr_closed
theorem c860trrl_closed : every (GhostNGram.checkLocal c860M c860S 3) c860trrl.values = true := by
  decide +kernel
theorem c860trrr_closed : every (GhostNGram.checkLocal c860M c860S 3) c860trrr.values = true := by
  decide +kernel
theorem c860trr_closed : every (GhostNGram.checkLocal c860M c860S 3) c860trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 837234268141145419) c860trrl c860trrr (by decide +kernel) c860trrl_closed c860trrr_closed
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 3) c860tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2828496411603537814) c860trl c860trr (by decide +kernel) c860trl_closed c860trr_closed
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 3) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1186899712440099110) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 5941479207
noncomputable def c861tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xec5800028100000008a064ba6237c30000188ddd228c4800028192e802df0c0003e237c300000000040000380b7c3062e802df0c18ba6237c30
noncomputable def c861tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1258005a5d3b177c469768c5c6f88d104971be23468c58005a5da3165be234412596f88d100005be247400046f891d3b165be2344ec5c6f88d1
noncomputable def c861tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74375809) c861tll c861tlr
noncomputable def c861trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x76000058b62e8000185d7465f11bae00257c46eb974600004835d180016e980760005bae04977c46974000004538200017714e080765f11bae
noncomputable def c861trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x174662375e3002588dd78e4ba46f86475d1802dd78c00900b75e362e85be191e4ba16f8647000e000985c003c6ee61701d988dd6ed8ba46f8647
noncomputable def c861tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2523830158871) c861trl c861trr
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2801894759005) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46f82df188dc05bdf118ddc00140010000), (unpackWindows 10 3 5 0x24ba31740024ba30076024ba316762c0038000), c861t⟩
theorem c861tll_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tll.values = true := by
  decide +kernel
theorem c861tlr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tlr.values = true := by
  decide +kernel
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74375809) c861tll c861tlr (by decide +kernel) c861tll_closed c861tlr_closed
theorem c861trl_closed : every (GhostNGram.checkLocal c861M c861S 2) c861trl.values = true := by
  decide +kernel
theorem c861trr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861trr.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2523830158871) c861trl c861trr (by decide +kernel) c861trl_closed c861trr_closed
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 2) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2801894759005) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 5941495207
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc73c31cfcc733f10ff000031000000c000cf033031
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f330cccf330c03ccffe003c8c0fe333f8c033
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 2) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 5941503207
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc73c31cfcc733f1000c730310000033c00ff000c31
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f330cccf330c03ccffe003c8c0fe333f8c033
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 2) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
