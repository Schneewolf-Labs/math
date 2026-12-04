import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1108M : Machine 4 := unpackMachine4 712213297
noncomputable def c1108tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3030ccc030030cfccc333303ccc0300cf0cc3033030cc0f030000c3303000cc03330
noncomputable def c1108tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf1333c7ccf1033c4c0f1f03c70cf1003c7f30c300c7330cf0c30330c3cc3300f1
noncomputable def c1108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c1108tll c1108tlr
noncomputable def c1108trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330323f337fccd0f334cccdf33373ccd0333430cdcc334c0cd3f3c7fcf1f03370ccd
noncomputable def c1108trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333cfccf3033ccc0f3f03cf0cf3003cff30e300cf330ecc038330e3cc3b00f3
noncomputable def c1108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1108trl c1108trr
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1108t⟩
theorem c1108tll_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tll.values = true := by
  decide +kernel
theorem c1108tlr_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tlr.values = true := by
  decide +kernel
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c1108tll c1108tlr (by decide +kernel) c1108tll_closed c1108tlr_closed
theorem c1108trl_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108trl.values = true := by
  decide +kernel
theorem c1108trr_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108trr.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1108trl c1108trr (by decide +kernel) c1108trl_closed c1108trr_closed
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 776213297
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4f0cfc33031c03030c00c3c30003330c
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccc0e00cc0f3f334c32c3c4c0d3337c32
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 840213297
noncomputable def c1110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e03cf0f13334c32cc3303100c3c300c300f1
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1110t⟩
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  decide +kernel
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 1032213297
noncomputable def c1111tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c3ccc003f030fc03330000c0f03000cc33330
noncomputable def c1111tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cd03fc43ff1cffc40cf1300c400f1303c4ccf1
noncomputable def c1111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c1111tll c1111tlr
noncomputable def c1111trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300e0f3373ccdcc0c8cccd0c33730cd03337cccd
noncomputable def c1111trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33cf00f3033ccf3ce0cc3b330e0cf3800f3
noncomputable def c1111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c1111trl c1111trr
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 5 3 2 0xfcc3300), c1111t⟩
theorem c1111tll_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tll.values = true := by
  decide +kernel
theorem c1111tlr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tlr.values = true := by
  decide +kernel
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c1111tll c1111tlr (by decide +kernel) c1111tll_closed c1111tlr_closed
theorem c1111trl_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111trl.values = true := by
  decide +kernel
theorem c1111trr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111trr.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c1111trl c1111trr (by decide +kernel) c1111trl_closed c1111trr_closed
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 1096213297
noncomputable def c1112tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc3f3300ccc3fc3000cc33330cf0c3f0300f0c33030000c030303c0c0fc30
noncomputable def c1112tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf0cf3c33f30cccc30f30c03c30c30cf0c30fc0c3f3c0f00c00c30330c
noncomputable def c1112tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c1112tlll c1112tllr
noncomputable def c1112tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf1f33c7f0f1f03c4f0f1033c7c331003c7cc31f00c4cc3130cc4c0f1
noncomputable def c1112tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00df0034cff1fcfc40ff1f3fc433f1ccfc4c3f1ff3c403f1f0fc4f3f1
noncomputable def c1112tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1112tlrl c1112tlrr
noncomputable def c1112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1112tll c1112tlr
noncomputable def c1112trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33343ccd03334f0cdfc334cccd0c334c0cdf0337c30df3034c30d0033730cd
noncomputable def c1112trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f00e0f038300ecc3cb3cf2cc03b3032cf0c833cd3f337fccdccf373332
noncomputable def c1112trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c1112trll c1112trlr
noncomputable def c1112trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcce0cf3b3ccefc3383cce3f33830cecc33b330eff038330efcc38f0ce
noncomputable def c1112trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3c0fccccf3033cf0cf3f33cf00f3303cfc333f00cfcc33003cfc0f3
noncomputable def c1112trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1112trrl c1112trrr
noncomputable def c1112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211982) c1112trl c1112trr
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 7 3 2 0x3f3f30fc300), c1112t⟩
theorem c1112tlll_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tlll.values = true := by
  decide +kernel
theorem c1112tllr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tllr.values = true := by
  decide +kernel
theorem c1112tll_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c1112tlll c1112tllr (by decide +kernel) c1112tlll_closed c1112tllr_closed
theorem c1112tlrl_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tlrl.values = true := by
  decide +kernel
theorem c1112tlrr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tlrr.values = true := by
  decide +kernel
theorem c1112tlr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1112tlrl c1112tlrr (by decide +kernel) c1112tlrl_closed c1112tlrr_closed
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1112tll c1112tlr (by decide +kernel) c1112tll_closed c1112tlr_closed
theorem c1112trll_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112trll.values = true := by
  decide +kernel
theorem c1112trlr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112trlr.values = true := by
  decide +kernel
theorem c1112trl_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c1112trll c1112trlr (by decide +kernel) c1112trll_closed c1112trlr_closed
theorem c1112trrl_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112trrl.values = true := by
  decide +kernel
theorem c1112trrr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112trrr.values = true := by
  decide +kernel
theorem c1112trr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1112trrl c1112trrr (by decide +kernel) c1112trrl_closed c1112trrr_closed
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211982) c1112trl c1112trr (by decide +kernel) c1112trl_closed c1112trr_closed
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 72213397
noncomputable def c1113tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf1033c43cf1303c4c031003c7c0f130c33c33000c300330000c0f03030cc3c30c
noncomputable def c1113tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f00ffc030f00ff30e0300f3c030cc38300ecc03b30cdff3c430cdcc0c8f30e
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1113t⟩
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tl.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tr.values = true := by
  decide +kernel
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 200213397
noncomputable def c1114tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2a330ca8015401d9c50aaa8008ca8aaaa00232a00004330180000000006014538000180554e00006000005bb0180
noncomputable def c1114tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x155500767542aab6ec32a2aaadbb0ca8015401d9d52aaac330ca8aaaa8cc32a0002c330ca82aab0cc32a0002dbb0ca8
noncomputable def c1114tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732999912616) c1114tlll c1114tllr
noncomputable def c1114tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1555000040d0000000ca0400066032810001d80ca06aaa8e76ee8ae9a000e7600028e76ee82aaa39dbba00550000281
noncomputable def c1114tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x557401cecd55550000aa1017401cecd4aaa8003b1d0001d8660540004edd8152a8a000ec76aaa8003b1d
noncomputable def c1114tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107059221) c1114tlrl c1114tlrr
noncomputable def c1114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 800608762328) c1114tll c1114tlr
noncomputable def c1114trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1555011985501553b76b055554eddac1015404661540557619ac155540466b040556619ac155559866b055557619ac1
noncomputable def c1114trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800050e555401ceb64aa28000382aaaa0000e080554edd8555555986615405576198555555d8661555554edd855
noncomputable def c1114trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22924073045) c1114trll c1114trlr
noncomputable def c1114trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aaaa3305662aaa002159aaaa80085662aaa8cc159955d00766ba000b0cc1438002dbb050e017401d9aeaaaa800354e
noncomputable def c1114trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaaaa3b3b4ac0028eced2b2aaa3b3b4acaaa8e76576aaab0cc1598aaadbb0566aaab6ec159aaaa8e76576
noncomputable def c1114trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733033465190) c1114trrl c1114trrr
noncomputable def c1114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 707986702) c1114trl c1114trr
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22818167489) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4eddec33986408c8e7600ec01cedd84330466000200018000), (unpackWindows 9 3 5 0x2aba01755554aaaaaaa015455140028000), c1114t⟩
theorem c1114tlll_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tlll.values = true := by
  decide +kernel
theorem c1114tllr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tllr.values = true := by
  decide +kernel
theorem c1114tll_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732999912616) c1114tlll c1114tllr (by decide +kernel) c1114tlll_closed c1114tllr_closed
theorem c1114tlrl_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tlrl.values = true := by
  decide +kernel
theorem c1114tlrr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tlrr.values = true := by
  decide +kernel
theorem c1114tlr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107059221) c1114tlrl c1114tlrr (by decide +kernel) c1114tlrl_closed c1114tlrr_closed
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 800608762328) c1114tll c1114tlr (by decide +kernel) c1114tll_closed c1114tlr_closed
theorem c1114trll_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114trll.values = true := by
  decide +kernel
theorem c1114trlr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114trlr.values = true := by
  decide +kernel
theorem c1114trl_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22924073045) c1114trll c1114trlr (by decide +kernel) c1114trll_closed c1114trlr_closed
theorem c1114trrl_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114trrl.values = true := by
  decide +kernel
theorem c1114trrr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114trrr.values = true := by
  decide +kernel
theorem c1114trr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733033465190) c1114trrl c1114trrr (by decide +kernel) c1114trrl_closed c1114trrr_closed
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 707986702) c1114trl c1114trr (by decide +kernel) c1114trl_closed c1114trr_closed
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22818167489) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 392213397
noncomputable def c1115tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca05576d60eac80154eac1d700550000281015401c1c5000041d2714000000006014538000180000127206015768e0eac8
noncomputable def c1115tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb583a4acaabc1d26ba0000e93900c0028e0e92b2a8a0000e08002800050e2a8a000e0740553a4eba12aaf07560d4002c9c850e
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59781761) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x20eac1d2756001c1d27560e1c1d27200018000), (unpackWindows 5 3 5 0x1557015455140028000), c1115t⟩
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tl.values = true := by
  decide +kernel
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tr.values = true := by
  decide +kernel
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59781761) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 456213397
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x51c328100012651c54054497264401500000a040000003281015001c985111b80725b00000000060105380001800000ca3860111bc9725b0
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab93288ca888e4cbd22a22b932f480028e4ca232a0a0000e08002800040e015126522e4a888e4b95d2a22b92e574002b28e40e
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722225608989) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x24ca497200e4ca397260e4c5c96392c0018000), (unpackWindows 5 3 5 0x1511015054140028000), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722225608989) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 712213397
noncomputable def c1117tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4ccf1300c400f1303c4f33000c300330000c0f0300ccc0c30c
noncomputable def c1117tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cf3c330cc3b330e030cf30320c0383ccdcc3340ccdcf337300e
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1117t⟩
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tl.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tr.values = true := by
  decide +kernel
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 1160213397
noncomputable def c1118tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa898071a2d0000cd5ca04a828003a1d01500000a051358e318d044d718c6340000000328144d6000e3400540e3464c015118d193005400746140000000060105380001800001466aee113580718d0
noncomputable def c1118tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa3a3328c002c68cca32a2718d16c8a8980745b22a2638d16c8002d19a45e000a0001038054468c9e92a0a0000e08007468cd652a2718c68b40070e8cd6501503a327a40005199716
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724119525933) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1466a31a0e3400e918c471880718d183a300018000), (unpackWindows 5 3 5 0x1513015054140028000), c1118t⟩
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tl.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tr.values = true := by
  decide +kernel
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724119525933) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 72213497
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3cfcf3031c0f033c00c3030f0c333c
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30fc0e300ccc3f334c3233c7cf13334c0e
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 136213497
noncomputable def c1120tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33c303f0c3fc303c0c3f030000c03030cc0c03c30
noncomputable def c1120tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cf0fc3c00cf0c33c3c3c0fcf0cccc0f330fccc0f03c
noncomputable def c1120tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13104) c1120tlll c1120tllr
noncomputable def c1120tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30c4c031f00c4cc3103cf0cf3ccccf0f33cfccf3cf3c
noncomputable def c1120tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33037ccf130037c00df03c40cf1f0cc400f1303c4ccf1
noncomputable def c1120tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c1120tlrl c1120tlrr
noncomputable def c1120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c1120tll c1120tlr
noncomputable def c1120trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333730cd3c337f0cd30337c0cd30c37c30d0033430cd
noncomputable def c1120trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccb33cdcc0cb3c323f337fccdf33343ccdcf33433cd
noncomputable def c1120trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1120trll c1120trlr
noncomputable def c1120trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc0f330efc00ffc030f03b3c0ecf3c8300ecc038330e
noncomputable def c1120trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c33f30ffcc30cf0c3cc3cc30cf0c3fc30f3cc3
noncomputable def c1120trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c1120trrl c1120trrr
noncomputable def c1120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1120trl c1120trr
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248845) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 7 3 2 0x3f3f30fc300), c1120t⟩
theorem c1120tlll_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tlll.values = true := by
  decide +kernel
theorem c1120tllr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tllr.values = true := by
  decide +kernel
theorem c1120tll_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13104) c1120tlll c1120tllr (by decide +kernel) c1120tlll_closed c1120tllr_closed
theorem c1120tlrl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tlrl.values = true := by
  decide +kernel
theorem c1120tlrr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tlrr.values = true := by
  decide +kernel
theorem c1120tlr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c1120tlrl c1120tlrr (by decide +kernel) c1120tlrl_closed c1120tlrr_closed
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c1120tll c1120tlr (by decide +kernel) c1120tll_closed c1120tlr_closed
theorem c1120trll_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trll.values = true := by
  decide +kernel
theorem c1120trlr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trlr.values = true := by
  decide +kernel
theorem c1120trl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1120trll c1120trlr (by decide +kernel) c1120trll_closed c1120trlr_closed
theorem c1120trrl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trrl.values = true := by
  decide +kernel
theorem c1120trrr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trrr.values = true := by
  decide +kernel
theorem c1120trr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c1120trrl c1120trrr (by decide +kernel) c1120trrl_closed c1120trrr_closed
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1120trl c1120trr (by decide +kernel) c1120trl_closed c1120trr_closed
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248845) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 200213497
noncomputable def c1121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e330cc32c3c4ccdc038031c0c433c00c3c30ccf00f1
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1121t⟩
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  decide +kernel
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 392213497
noncomputable def c1122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e330f0f13334c32ccf303100c3c300cf00f1
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1122t⟩
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  decide +kernel
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 456213497
noncomputable def c1123tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x53157d639d3054c55f58e74c1531559639d3000015658e74c0531559639d3000015f58e74c0c56100000b0c0053000da4450000039d483000000000000c00c147000003000000127520c0000050d639d30
noncomputable def c1123tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x3153087da4550014c89f6915400532258e4550c54c896391540053087da4551531549d49d3000530858e4550000549d49d3014c54e75274c1531539d49d3014c55275274c0c54c21639154
noncomputable def c1123tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22445071664) c1123tlll c1123tllr
noncomputable def c1123tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x58e7521500001d49d485400000000c50154c54088e6610014c0000050100001d483140453150083998454c54020e6610c56100020b7c3158400087d60c56100089f583158400222df0531502239984
noncomputable def c1123tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x53225963914c54c89658e450053000d63914014c21658e453153085963914c54c896595393153087d654e4c54c0035953931584000838b4c56100088e2d31530859654e4c54c89f59539
noncomputable def c1123tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91280939997725) c1123tlrl c1123tlrr
noncomputable def c1123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 216932522824020) c1123tll c1123tlr
noncomputable def c1123trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x531500858e6554c5402163994014c7527525500531639d4954c54c58e7525531531d49d4954c54c58e7554900531d49d5524c54c89f58e453153087d63914014c89f58e4500531639d5524c54c75275549
noncomputable def c1123trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x54c540216856953150225a15a00014e7523038000549d48c0e54c540003856953150227da8514c1400001c0953150087da8554c540896399453150087da8514c54089f6a14000500000c0e
noncomputable def c1123trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91349695434341) c1123trll c1123trlr
noncomputable def c1123trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x54c55275231d9584b0000080314c54e75231d9531539d48c7614c55275231d9531559638c7614c55f58e31d953150d638c7654c54089f856853150d638c7614c55658e31d953157d638c76
noncomputable def c1123trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x54c44089f59ad584b0000228b14c44021f59ad53110087d66b14c44089f59ad53110225963b31564002258ed53110085963b31564000858ec53110085963b14c44089658ec53110000d66b
noncomputable def c1123trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 378554122510883) c1123trrl c1123trrr
noncomputable def c1123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 372824645034330) c1123trl c1123trr
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1426498883141) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 6 0x88089f0087dd49d58e74089689f5887d68965885960085800d649d48e7527d639658e0d63800080000c0000), (unpackWindows 8 3 6 0x31585531514c54c54c005305305000140000), c1123t⟩
theorem c1123tlll_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tlll.values = true := by
  decide +kernel
theorem c1123tllr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tllr.values = true := by
  decide +kernel
theorem c1123tll_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22445071664) c1123tlll c1123tllr (by decide +kernel) c1123tlll_closed c1123tllr_closed
theorem c1123tlrl_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tlrl.values = true := by
  decide +kernel
theorem c1123tlrr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tlrr.values = true := by
  decide +kernel
theorem c1123tlr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91280939997725) c1123tlrl c1123tlrr (by decide +kernel) c1123tlrl_closed c1123tlrr_closed
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 216932522824020) c1123tll c1123tlr (by decide +kernel) c1123tll_closed c1123tlr_closed
theorem c1123trll_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123trll.values = true := by
  decide +kernel
theorem c1123trlr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123trlr.values = true := by
  decide +kernel
theorem c1123trl_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91349695434341) c1123trll c1123trlr (by decide +kernel) c1123trll_closed c1123trlr_closed
theorem c1123trrl_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123trrl.values = true := by
  decide +kernel
theorem c1123trrr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123trrr.values = true := by
  decide +kernel
theorem c1123trr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 378554122510883) c1123trrl c1123trrr (by decide +kernel) c1123trrl_closed c1123trrr_closed
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 372824645034330) c1123trl c1123trr (by decide +kernel) c1123trl_closed c1123trr_closed
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1426498883141) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 520213497
noncomputable def c1124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330e330cc0e3334c320c3b03103c433c00c3c30ccf30f1
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1124t⟩
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  decide +kernel
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 712213497
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c4f3cfcf033c00c3c30f0f333c
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccc32c3c4ccdf334c0e
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 776213497
noncomputable def c1126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4f3cfcf3031f0f033c00c3c3030f333c
noncomputable def c1126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc0ef0cccf3f334c32c3c7c0d3337c32
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1126t⟩
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tl.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tr.values = true := by
  decide +kernel
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 840213497
noncomputable def c1127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc0e33ccc323337ccd30380f1fcf3031ccf0030f0c033c3cf30f1
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1127t⟩
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  decide +kernel
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 1096213497
noncomputable def c1128tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb0cc32a0aa9b330ca89aa6ccc32a26a9a330ca8000a8cc32a0aa9a330ca8000accc32a0aa98eacca8015401d9e500028eacca80000ccc06000000000180514e0000601533800018000010cc06026a98eacca8
noncomputable def c1128tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x54d401d66c66a98003b1d54d40002684aa28003b1d0001566605400066198152aa6000ec74000660328101540000a0400000032812aa600233a26a9c330ca8015401d9f3153500767cc9aa600233a153d000040d
noncomputable def c1128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732765031592) c1128tll c1128tlr
noncomputable def c1128trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa0001438aa280003829aa60000e08055661984d01555666135535559984d54d59866134055011984d0155986670553566199c101555666705535007563d0154046670553501199c154d55666705535011984d
noncomputable def c1128trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x26a78003adb9aa70cc1598aa78003adb9aa6ccc159a6a9a3305662aa6ccc1598aa9c3305669aa63ab159a6a980085662aa63ab159a6a98003d56000accc1438002c33050e2aa60021598aa9a330566
noncomputable def c1128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 707986702) c1128trl c1128trr
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817494589) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19866acc811900eb0cc199823301d5800200018000), (unpackWindows 7 3 5 0x1354caa9aa6a015455140028000), c1128t⟩
theorem c1128tll_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tll.values = true := by
  decide +kernel
theorem c1128tlr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tlr.values = true := by
  decide +kernel
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732765031592) c1128tll c1128tlr (by decide +kernel) c1128tll_closed c1128tlr_closed
theorem c1128trl_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128trl.values = true := by
  decide +kernel
theorem c1128trr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128trr.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 707986702) c1128trl c1128trr (by decide +kernel) c1128trl_closed c1128trr_closed
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817494589) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 1160213497
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c43cf1cf3c7c0f1003c4c0f1033c7c33c00cf0c33c30cc000303c0c00330f0cc0c031
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f3f0f3830f300f38f30efcc38c3cecc03b30320c03830cd0033700cdcc334330e
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 72213597
noncomputable def c1130t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30c300ecc33730320330cc031003c4033c000c0f03030cf030cd
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1130t⟩
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130t.values = true := by
  decide +kernel
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 200213597
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33400f1c03c430cdc0cf0c33c000c0f03000cf0c031
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3c330cccc30f30cc30e0c038030ec0c380cc3
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 392213597
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c400f1303c40cf100cf0c33c000c0f03000cc0c031
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3ccc380cc30f30f300ecc33730320c038330e
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 520213597
noncomputable def c1133tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d7500038c9001c3936f4400000032812a0a000e476282800391d545001c9a500540000281000000006010538000180015001c9a515140000281
noncomputable def c1133tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaa2393688d4eb807253675d526d1d180028e4da23baa2000103800049b47162a0a0000e0a2828000382000a00010380eb8072536
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3205939649489) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe439340018000), (unpackWindows 12 3 5 0x53ae075eea8dd4e001ceba951400a88a0a54140028000), c1133t⟩
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133tl.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133tr.values = true := by
  decide +kernel
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3205939649489) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 840213597
noncomputable def c1134tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cdcc33400f1303c7c0f130cf3c33c000c0f03000cf0c031
noncomputable def c1134tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3cc3cf3cf3ccfcf33cc3bf30e0c03b300e0cc380cf3
noncomputable def c1134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1134tl c1134tr
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1134t⟩
theorem c1134tl_closed : every (GhostNGram.checkLocal c1134M c1134S 2) c1134tl.values = true := by
  decide +kernel
theorem c1134tr_closed : every (GhostNGram.checkLocal c1134M c1134S 2) c1134tr.values = true := by
  decide +kernel
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 2) c1134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1134tl c1134tr (by decide +kernel) c1134tl_closed c1134tr_closed
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 1032213597
noncomputable def c1135tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x65f9794000b0bc2ea1535007479464d401d1e5000051f979400010bc06000006af0180000000006014538000180000197a46000550074794
noncomputable def c1135tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aa747eaec0002e5faba82aa70bc2ec26a9c2f0bb02aa7abc2ea26a9eaf0ba89aa70bc2ea26c9c2f0ba8000babc2ea26c9eaf0ba8
noncomputable def c1135tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732764769192) c1135tlll c1135tllr
noncomputable def c1135tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x54d997e5f3005565f97cc54d597e5f3193565f97cc54d547e5f3193551f97cc2aa797eaec26a9e5fabb0015547e5f3153651f97cc
noncomputable def c1135tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x155785e704aa28003a1d9a8a000e8740553f2fd250001780ca040005e1781564d40000a0400000032810000f48ca040003f57815
noncomputable def c1135tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014401) c1135tlrl c1135tlrr
noncomputable def c1135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656925887408) c1135tll c1135tlr
noncomputable def c1135trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x54d8000e7440553f5784d54d4fd5e1359353f5784d54d5785e1359355e1784d0154fd5e7055353f579c10155785e1355365e1784d
noncomputable def c1135trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbabc143a6c9800050e000b97a5438002c2f050e2a8a0000e0a6a2800038254d8fcbf5955350e8f9e954d4fcbe7a4002800050e
noncomputable def c1135trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457619795301) c1135trll c1135trlr
noncomputable def c1135trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9aa797e9578aa9d1fa55e9aa747e9578aa9e5fa55e9aa70bc1578aa9eaf055e9aa747e58fa6a9e5f963e2aa70bc157a6a9eaf055e
noncomputable def c1135trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9aa6fcbf2ce6a9bf2fcab9b26fcbf2acaa9bf2fcb39b263a3f2ac002bf2fcab000a3a3f2acaa98e8fcab9aa63a3f2acaa9bf2fcab
noncomputable def c1135trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66253955) c1135trrl c1135trrr
noncomputable def c1135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656840402494) c1135trl c1135trr
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457434753473) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x32fd51facbf347e5fabde1700e9abc21783f2f1d1f97a40018000), (unpackWindows 11 3 5 0x1364e6a9955354d8c9a953500aa9a8a55140028000), c1135t⟩
theorem c1135tlll_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tlll.values = true := by
  decide +kernel
theorem c1135tllr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tllr.values = true := by
  decide +kernel
theorem c1135tll_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732764769192) c1135tlll c1135tllr (by decide +kernel) c1135tlll_closed c1135tllr_closed
theorem c1135tlrl_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tlrl.values = true := by
  decide +kernel
theorem c1135tlrr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tlrr.values = true := by
  decide +kernel
theorem c1135tlr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014401) c1135tlrl c1135tlrr (by decide +kernel) c1135tlrl_closed c1135tlrr_closed
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656925887408) c1135tll c1135tlr (by decide +kernel) c1135tll_closed c1135tlr_closed
theorem c1135trll_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135trll.values = true := by
  decide +kernel
theorem c1135trlr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135trlr.values = true := by
  decide +kernel
theorem c1135trl_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457619795301) c1135trll c1135trlr (by decide +kernel) c1135trll_closed c1135trlr_closed
theorem c1135trrl_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135trrl.values = true := by
  decide +kernel
theorem c1135trrr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135trrr.values = true := by
  decide +kernel
theorem c1135trr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66253955) c1135trrl c1135trrr (by decide +kernel) c1135trrl_closed c1135trrr_closed
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656840402494) c1135trl c1135trr (by decide +kernel) c1135trl_closed c1135trr_closed
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457434753473) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 1160213597
noncomputable def c1136tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x111500038c92a22dd56ea6e88b755ba92a0a000e47400000032810000dd54a06282800391d01500000a0400049baab8445526eaae00540072694000000006010538000180545001c9a515140000281
noncomputable def c1136tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x22a88e4dca3446f26e91580028e4dca3445526e5d18a888072536ba2201c94d8002c9ba4568aa2000103a2828000382000a000103a3740e4d8e98a9c39375940540e4d8e92a0a0000e0800049b9716
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1894047077) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x49ba00e439340018000), (unpackWindows 12 3 5 0x446f1546e88951144551ba151400a88a0a54140028000), c1136t⟩
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tl.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tr.values = true := by
  decide +kernel
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1894047077) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 8221217
noncomputable def c1137tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15e36b5b00b3780036c0015e01b5b00057b5b06a8000000006010538000180015e36c1aa0057c1b06a8
noncomputable def c1137tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15001c1454000360a2810000d8294540000003281015f06b5b00057b60d6c001500000a04000414a281
noncomputable def c1137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23544387264) c1137tll c1137tlr
noncomputable def c1137tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb06c1ea80028db07aa000ad6c1ea8002b60a7aa2a0a0000e08002800040e016601c1ea8002b60d83d000ad6b60f4002c1ad83d016601b60f400041b05152a0a000e0740028e0a9a1000a36b60f40028db054d
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56296725) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8360d6c06d800706c1b06b5ad68dad00dad8280018000), (unpackWindows 5 3 5 0xb3015054140028000), c1137t⟩
theorem c1137tll_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tll.values = true := by
  decide +kernel
theorem c1137tlr_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tlr.values = true := by
  decide +kernel
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23544387264) c1137tll c1137tlr (by decide +kernel) c1137tll_closed c1137tlr_closed
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tr.values = true := by
  decide +kernel
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56296725) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 8229217
noncomputable def c1138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc38c32303830e03c70f100c3c30c0c4ccd
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1138t⟩
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  decide +kernel
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 1352237217
noncomputable def c1139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc4cf1f3c73f103c70f0c0c7c3000c303003c30f1
noncomputable def c1139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f300fc03cc3fc0e3338c323337ccd303bcce
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1139t⟩
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tl.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tr.values = true := by
  decide +kernel
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 1416237217
noncomputable def c1140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3cc030c3cc0e3334c32333b3f1c3c43f1c0c4030f0c00f003c700d
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1140t⟩
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  decide +kernel
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 1544237217
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300dc3c43f1cfc703100c3c3003c00f1
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3cc030c3c00330c8c0e333b003
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 1736237217
noncomputable def c1142tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c703130c7c3103c30f000c3030f0c0031
noncomputable def c1142tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dffc400dc0373f133c7cf10fc4ff1
noncomputable def c1142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1142tll c1142tlr
noncomputable def c1142trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cccef338003f0c8c0e3337ccd30cbc0e
noncomputable def c1142trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3cc0ff00c00fc03fc0f
noncomputable def c1142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c1142trl c1142trr
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1142t⟩
theorem c1142tll_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tll.values = true := by
  decide +kernel
theorem c1142tlr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tlr.values = true := by
  decide +kernel
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1142tll c1142tlr (by decide +kernel) c1142tll_closed c1142tlr_closed
theorem c1142trl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142trl.values = true := by
  decide +kernel
theorem c1142trr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142trr.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c1142trl c1142trr (by decide +kernel) c1142trl_closed c1142trr_closed
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 1800237217
noncomputable def c1143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc403100c3c3003c3031
noncomputable def c1143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f3338c030c3f00e3334c320038c0e
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1143t⟩
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tl.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tr.values = true := by
  decide +kernel
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 1864237217
noncomputable def c1144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300dc3c43f1cfc703100c3c3003c00f1
noncomputable def c1144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f00f0c3cc0330c8c0e333800f
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1144t⟩
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tl.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tr.values = true := by
  decide +kernel
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 1992237217
noncomputable def c1145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3cc330c3cc0e3334c32333b3f1c3c43f1c0c4030f0c00f003c700d
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1145t⟩
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  decide +kernel
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 2056237217
noncomputable def c1146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff1c0373f1c3c43f13fc7031f0c40f000c3c30c3c00f1
noncomputable def c1146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ff0cc30fcc3cccef33bc32f334c323038c33
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1146t⟩
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tl.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tr.values = true := by
  decide +kernel
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 2120237217
noncomputable def c1147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc700d0fc73f13fc703103c40f000c3c30c3c30f1
noncomputable def c1147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ff0cc30fcc3cccef33bc32f334c323038c33
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1147t⟩
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tl.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tr.values = true := by
  decide +kernel
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 2184237217
noncomputable def c1148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc700d0fc73f13fc703103c40f000c3c30c3c30f1
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fc330c3f30f333bccef334c323038c33
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1148t⟩
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tl.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
