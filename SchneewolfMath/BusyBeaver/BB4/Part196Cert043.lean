import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c3008M : Machine 4 := unpackMachine4 15106319297
noncomputable def c3008tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8ab296ce7c014ca5b39f001e20025aa0003cf8fd44002e04b67c0078cf8950c01e33e3d4300004f8f180000000006000004f8918001e200014300004f8fa1c
noncomputable def c3008tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x96cf974f153673e650001c48ca0400071e3281000e04b791414cce739f03eb339ce7c0facb6739f08ab2d9ce7c014cb6739f08ab339ce7c00000003281
noncomputable def c3008tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1077136800240) c3008tll c3008tlr
noncomputable def c3008trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfc48e25c003f1e38973c54000120c000367c483000e000e25c000006538200009194e0800a4e73e6501f4d9cf994f154e73e6501f539cf9940003c65382
noncomputable def c3008trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4e7c7d3000f39f1facf154e7ccbf002939f32fc07d4e7ccbf3c54d9f32fc00a367ccbf3c54d9f329cf154e7cca701e339f1eac07d367ccbf
noncomputable def c3008tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 39570335) c3008trl c3008trr
noncomputable def c3008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2741452389) c3008tl c3008tr
noncomputable def c3008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4e7c6cf939cdb39a5b39f1e04b67c48009e3c7c48c0018000), (unpackWindows 6 3 5 0x7d001401e278a80038000), c3008t⟩
theorem c3008tll_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008tll.values = true := by
  decide +kernel
theorem c3008tlr_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008tlr.values = true := by
  decide +kernel
theorem c3008tl_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1077136800240) c3008tll c3008tlr (by decide +kernel) c3008tll_closed c3008tlr_closed
theorem c3008trl_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008trl.values = true := by
  decide +kernel
theorem c3008trr_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008trr.values = true := by
  decide +kernel
theorem c3008tr_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 39570335) c3008trl c3008trr (by decide +kernel) c3008trl_closed c3008trr_closed
theorem c3008t_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2741452389) c3008tl c3008tr (by decide +kernel) c3008tl_closed c3008tr_closed
noncomputable def c3008 : VerifiedNonhalting4 := ⟨c3008M,
  GhostNGram.check_neverHalts c3008M c3008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3008t_closed)⟩
noncomputable def c3009M : Machine 4 := unpackMachine4 15106335297
noncomputable def c3009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdf3300f1c3c4c0cf030cf000c0c30f3c0ccc
noncomputable def c3009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffff2c0cf03f0fcb3f2cff4ffdfff4ff2
noncomputable def c3009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3009tl c3009tr
noncomputable def c3009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3009t⟩
theorem c3009tl_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009tl.values = true := by
  decide +kernel
theorem c3009tr_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009tr.values = true := by
  decide +kernel
theorem c3009t_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3009tl c3009tr (by decide +kernel) c3009tl_closed c3009tr_closed
noncomputable def c3009 : VerifiedNonhalting4 := ⟨c3009M,
  GhostNGram.check_neverHalts c3009M c3009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3009t_closed)⟩
noncomputable def c3010M : Machine 4 := unpackMachine4 15106359297
noncomputable def c3010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfffff43f2c0cc0f10ff7cf000c0cf0f030ffd
noncomputable def c3010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3010t⟩
theorem c3010t_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010t.values = true := by
  decide +kernel
noncomputable def c3010 : VerifiedNonhalting4 := ⟨c3010M,
  GhostNGram.check_neverHalts c3010M c3010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3010t_closed)⟩
noncomputable def c3011M : Machine 4 := unpackMachine4 15106375297
noncomputable def c3011tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ea880096a8000096de4700005db791c01de0025aa1ea8800050c000000006022aa800018001de00014322a8800050c
noncomputable def c3011tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ea8ddb76a88aa296ddaa0128a5b76a801df76ddaa0077a5b76a87aa201ddaa22a880776a804a201ddaa1ea8a5b76a8
noncomputable def c3011tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381693621928) c3011tlll c3011tllr
noncomputable def c3011tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x77a5b75347aa201dd4d22a8807753404a201dd4d0128800953404a376ddaa1ea880095348aa200254d00778077534
noncomputable def c3011tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36ed28104a376dd4d00005db76c80000000ca05ea8ddb75348aa296dd4d0128a5b753401df76dd4d22a8ddb7534
noncomputable def c3011tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2106855224628) c3011tlrl c3011tlrr
noncomputable def c3011tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381791852200) c3011tll c3011tlr
noncomputable def c3011trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xef536edbc554543bb6f165150eedbc500243bb6f16515012dbc5000edbb6ef4ef5012dbc5545404b6f14ef50eedbc5
noncomputable def c3011trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3800379700017694e08ef500004835454000120e5150003bd59454dbb6f1400936edbc55454000ef540000065382
noncomputable def c3011trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1448803752901) c3011trll c3011trlr
noncomputable def c3011trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2515012d8df9454000e37cef5012d8df545404b637cef500038df000edbb5e5d5150000aa794540002a9d51500038df
noncomputable def c3011trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x24dbb637d51536ed8df9454dbb637c0090eed8df3bd43bb637d5150eed8df94543bb637cef536ed8df
noncomputable def c3011trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2417154271) c3011trrl c3011trrr
noncomputable def c3011tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 955176855) c3011trl c3011trr
noncomputable def c3011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940759997) c3011tl c3011tr
noncomputable def c3011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5db74b6e01ddb768eed025a00240018000), (unpackWindows 10 3 5 0x902518aa2f544077ca2a545477a80038000), c3011t⟩
theorem c3011tlll_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tlll.values = true := by
  decide +kernel
theorem c3011tllr_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tllr.values = true := by
  decide +kernel
theorem c3011tll_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381693621928) c3011tlll c3011tllr (by decide +kernel) c3011tlll_closed c3011tllr_closed
theorem c3011tlrl_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tlrl.values = true := by
  decide +kernel
theorem c3011tlrr_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tlrr.values = true := by
  decide +kernel
theorem c3011tlr_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2106855224628) c3011tlrl c3011tlrr (by decide +kernel) c3011tlrl_closed c3011tlrr_closed
theorem c3011tl_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381791852200) c3011tll c3011tlr (by decide +kernel) c3011tll_closed c3011tlr_closed
theorem c3011trll_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011trll.values = true := by
  decide +kernel
theorem c3011trlr_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011trlr.values = true := by
  decide +kernel
theorem c3011trl_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1448803752901) c3011trll c3011trlr (by decide +kernel) c3011trll_closed c3011trlr_closed
theorem c3011trrl_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011trrl.values = true := by
  decide +kernel
theorem c3011trrr_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011trrr.values = true := by
  decide +kernel
theorem c3011trr_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2417154271) c3011trrl c3011trrr (by decide +kernel) c3011trrl_closed c3011trrr_closed
theorem c3011tr_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 955176855) c3011trl c3011trr (by decide +kernel) c3011trl_closed c3011trr_closed
theorem c3011t_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940759997) c3011tl c3011tr (by decide +kernel) c3011tl_closed c3011tr_closed
noncomputable def c3011 : VerifiedNonhalting4 := ⟨c3011M,
  GhostNGram.check_neverHalts c3011M c3011S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3011t_closed)⟩
noncomputable def c3012M : Machine 4 := unpackMachine4 15106399297
noncomputable def c3012tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3281073604be9f39cd812fa7ce738ffc79b000e3ff1e6c0738ffc79b000b812fa7cbd1a0025f8007980097a80000ffc7972f468000c2400000000600079800050cdd1a000309374680097e0
noncomputable def c3012tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x39cda5ff8d3002e97fe34c1cda5ff8d3073897ff71f9ba00096bf003897ff71f9ce25ffdc7000097fee7e8dc0000483000e000e65c0000065382e6e804bfed4003812ffcd3cd4000120c17a00096bf
noncomputable def c3012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 101469847477) c3012tl c3012tr
noncomputable def c3012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x25ff025e00240018000), (unpackWindows 13 3 5 0x739c073800739cd839b002fcdd017a00f3dd1b7a340038000), c3012t⟩
theorem c3012tl_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012tl.values = true := by
  decide +kernel
theorem c3012tr_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012tr.values = true := by
  decide +kernel
theorem c3012t_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 101469847477) c3012tl c3012tr (by decide +kernel) c3012tl_closed c3012tr_closed
noncomputable def c3012 : VerifiedNonhalting4 := ⟨c3012M,
  GhostNGram.check_neverHalts c3012M c3012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3012t_closed)⟩
noncomputable def c3013M : Machine 4 := unpackMachine4 15183047297
noncomputable def c3013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbcf10fcb3f203c70f100c0c0cf030cf1
noncomputable def c3013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fffce0f3b3ce3f3b033
noncomputable def c3013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3013tl c3013tr
noncomputable def c3013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3013t⟩
theorem c3013tl_closed : every (GhostNGram.checkLocal c3013M c3013S 1) c3013tl.values = true := by
  decide +kernel
theorem c3013tr_closed : every (GhostNGram.checkLocal c3013M c3013S 1) c3013tr.values = true := by
  decide +kernel
theorem c3013t_closed : every (GhostNGram.checkLocal c3013M c3013S 1) c3013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3013tl c3013tr (by decide +kernel) c3013tl_closed c3013tr_closed
noncomputable def c3013 : VerifiedNonhalting4 := ⟨c3013M,
  GhostNGram.check_neverHalts c3013M c3013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3013t_closed)⟩
noncomputable def c3014M : Machine 4 := unpackMachine4 15215047297
noncomputable def c3014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3ffbffec0cfcf10fc80f100c3c0c33c43fe
noncomputable def c3014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3014t⟩
theorem c3014t_closed : every (GhostNGram.checkLocal c3014M c3014S 1) c3014t.values = true := by
  decide +kernel
noncomputable def c3014 : VerifiedNonhalting4 := ⟨c3014M,
  GhostNGram.check_neverHalts c3014M c3014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3014t_closed)⟩
noncomputable def c3015M : Machine 4 := unpackMachine4 15234295297
noncomputable def c3015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f13337ccd0c30f0c00c3c30f033f0c
noncomputable def c3015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc3cfc3f33ff0330fc8ff2ffc80f3
noncomputable def c3015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3015tl c3015tr
noncomputable def c3015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3015t⟩
theorem c3015tl_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015tl.values = true := by
  decide +kernel
theorem c3015tr_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015tr.values = true := by
  decide +kernel
theorem c3015t_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3015tl c3015tr (by decide +kernel) c3015tl_closed c3015tr_closed
noncomputable def c3015 : VerifiedNonhalting4 := ⟨c3015M,
  GhostNGram.check_neverHalts c3015M c3015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3015t_closed)⟩
noncomputable def c3016M : Machine 4 := unpackMachine4 15234303297
noncomputable def c3016tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x778076935000e3b46cf40005a3691d00011b48a040004ad22810001695a474077da368c801df695a320077800050c00000000601eda800018001de01da3200000003281
noncomputable def c3016tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf2b49e5cef68000aa7000e000de5c0038ed2797000f1b49e5c0005a4538201de0025aa8ef68003b55000f2b46cf40038ed2b3d00000194e08ef50000483
noncomputable def c3016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1013783357) c3016tl c3016tr
noncomputable def c3016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1695ad1b007695a51b487694ad18da23b440018000), (unpackWindows 4 3 5 0x1de77b40038000), c3016t⟩
theorem c3016tl_closed : every (GhostNGram.checkLocal c3016M c3016S 2) c3016tl.values = true := by
  decide +kernel
theorem c3016tr_closed : every (GhostNGram.checkLocal c3016M c3016S 2) c3016tr.values = true := by
  decide +kernel
theorem c3016t_closed : every (GhostNGram.checkLocal c3016M c3016S 2) c3016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1013783357) c3016tl c3016tr (by decide +kernel) c3016tl_closed c3016tr_closed
noncomputable def c3016 : VerifiedNonhalting4 := ⟨c3016M,
  GhostNGram.check_neverHalts c3016M c3016S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3016t_closed)⟩
noncomputable def c3017M : Machine 4 := unpackMachine4 15234319297
noncomputable def c3017tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03cfc3f3f00ffc3f0f0000c3f0303c3c033f0
noncomputable def c3017tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f34f3cdfcf37f0cd3c03000f13c33433cd
noncomputable def c3017tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c3017tll c3017tlr
noncomputable def c3017trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc03f2f00cff0f23ff37ffcd3c3c80cf2
noncomputable def c3017trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fcff3fffcfc0f3f0ccfcf33ffccfc3f3f
noncomputable def c3017tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c3017trl c3017trr
noncomputable def c3017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c3017tl c3017tr
noncomputable def c3017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c3017t⟩
theorem c3017tll_closed : every (GhostNGram.checkLocal c3017M c3017S 2) c3017tll.values = true := by
  decide +kernel
theorem c3017tlr_closed : every (GhostNGram.checkLocal c3017M c3017S 2) c3017tlr.values = true := by
  decide +kernel
theorem c3017tl_closed : every (GhostNGram.checkLocal c3017M c3017S 2) c3017tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c3017tll c3017tlr (by decide +kernel) c3017tll_closed c3017tlr_closed
theorem c3017trl_closed : every (GhostNGram.checkLocal c3017M c3017S 2) c3017trl.values = true := by
  decide +kernel
theorem c3017trr_closed : every (GhostNGram.checkLocal c3017M c3017S 2) c3017trr.values = true := by
  decide +kernel
theorem c3017tr_closed : every (GhostNGram.checkLocal c3017M c3017S 2) c3017tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c3017trl c3017trr (by decide +kernel) c3017trl_closed c3017trr_closed
theorem c3017t_closed : every (GhostNGram.checkLocal c3017M c3017S 2) c3017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c3017tl c3017tr (by decide +kernel) c3017tl_closed c3017tr_closed
noncomputable def c3017 : VerifiedNonhalting4 := ⟨c3017M,
  GhostNGram.check_neverHalts c3017M c3017S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3017t_closed)⟩
noncomputable def c3018M : Machine 4 := unpackMachine4 15234375297
noncomputable def c3018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdff300f1c3c43cccf30c0c00c3c30f030fcc
noncomputable def c3018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3f03ff0ff3fcbff2f3c83f2cfcb033
noncomputable def c3018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3018tl c3018tr
noncomputable def c3018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3018t⟩
theorem c3018tl_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018tl.values = true := by
  decide +kernel
theorem c3018tr_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018tr.values = true := by
  decide +kernel
theorem c3018t_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3018tl c3018tr (by decide +kernel) c3018tl_closed c3018tr_closed
noncomputable def c3018 : VerifiedNonhalting4 := ⟨c3018M,
  GhostNGram.check_neverHalts c3018M c3018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3018t_closed)⟩
noncomputable def c3019M : Machine 4 := unpackMachine4 15298295297
noncomputable def c3019tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0cf3c03f30cfcc0ff300ccc33330000c3303000cc0f330
noncomputable def c3019tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0c0c333330c3cc333f0c00c30c30ccffc3300c3c033c30c
noncomputable def c3019tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c3019tlll c3019tllr
noncomputable def c3019tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcc003c4f3cc0ff333fcc3f33033cc3c3303ccccf33333cc
noncomputable def c3019tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfcdf3f373ccd30f37c3cd33337cccd30337c0cd033343ccd
noncomputable def c3019tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c3019tlrl c3019tlrr
noncomputable def c3019tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c3019tll c3019tlr
noncomputable def c3019trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3c33cc30f3cc3ccf0f3c03ccc0f3300cfc033003cfc0f3
noncomputable def c3019trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cff30ffccf3f303fcccff3f0fcc33f3f33cc03f330fcf33f3
noncomputable def c3019trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c3019trll c3019trlr
noncomputable def c3019trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff333ffcf3f303ffc0ff30cffc33f3ffccc03ff00fccf3f
noncomputable def c3019trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffcfffc0fff33fffcffff0ffc33ff0f3fc03ff30fff33ff
noncomputable def c3019trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249087) c3019trrl c3019trrr
noncomputable def c3019tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c3019trl c3019trr
noncomputable def c3019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c3019tl c3019tr
noncomputable def c3019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0x3f30fc300), c3019t⟩
theorem c3019tlll_closed : every (GhostNGram.checkLocal c3019M c3019S 2) c3019tlll.values = true := by
  decide +kernel
theorem c3019tllr_closed : every (GhostNGram.checkLocal c3019M c3019S 2) c3019tllr.values = true := by
  decide +kernel
theorem c3019tll_closed : every (GhostNGram.checkLocal c3019M c3019S 2) c3019tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c3019tlll c3019tllr (by decide +kernel) c3019tlll_closed c3019tllr_closed
theorem c3019tlrl_closed : every (GhostNGram.checkLocal c3019M c3019S 2) c3019tlrl.values = true := by
  decide +kernel
theorem c3019tlrr_closed : every (GhostNGram.checkLocal c3019M c3019S 2) c3019tlrr.values = true := by
  decide +kernel
theorem c3019tlr_closed : every (GhostNGram.checkLocal c3019M c3019S 2) c3019tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c3019tlrl c3019tlrr (by decide +kernel) c3019tlrl_closed c3019tlrr_closed
theorem c3019tl_closed : every (GhostNGram.checkLocal c3019M c3019S 2) c3019tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c3019tll c3019tlr (by decide +kernel) c3019tll_closed c3019tlr_closed
theorem c3019trll_closed : every (GhostNGram.checkLocal c3019M c3019S 2) c3019trll.values = true := by
  decide +kernel
theorem c3019trlr_closed : every (GhostNGram.checkLocal c3019M c3019S 2) c3019trlr.values = true := by
  decide +kernel
theorem c3019trl_closed : every (GhostNGram.checkLocal c3019M c3019S 2) c3019trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c3019trll c3019trlr (by decide +kernel) c3019trll_closed c3019trlr_closed
theorem c3019trrl_closed : every (GhostNGram.checkLocal c3019M c3019S 2) c3019trrl.values = true := by
  decide +kernel
theorem c3019trrr_closed : every (GhostNGram.checkLocal c3019M c3019S 2) c3019trrr.values = true := by
  decide +kernel
theorem c3019trr_closed : every (GhostNGram.checkLocal c3019M c3019S 2) c3019trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249087) c3019trrl c3019trrr (by decide +kernel) c3019trrl_closed c3019trrr_closed
theorem c3019tr_closed : every (GhostNGram.checkLocal c3019M c3019S 2) c3019tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c3019trl c3019trr (by decide +kernel) c3019trl_closed c3019trr_closed
theorem c3019t_closed : every (GhostNGram.checkLocal c3019M c3019S 2) c3019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c3019tl c3019tr (by decide +kernel) c3019tl_closed c3019tr_closed
noncomputable def c3019 : VerifiedNonhalting4 := ⟨c3019M,
  GhostNGram.check_neverHalts c3019M c3019S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3019t_closed)⟩
noncomputable def c3020M : Machine 4 := unpackMachine4 15298311297
noncomputable def c3020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc833203370cdcccbccc03c7c0c00c0c3033330f1
noncomputable def c3020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcffccf3f3cfff2cfc8ff2c0cf03f
noncomputable def c3020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3020tl c3020tr
noncomputable def c3020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3020t⟩
theorem c3020tl_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020tl.values = true := by
  decide +kernel
theorem c3020tr_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020tr.values = true := by
  decide +kernel
theorem c3020t_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3020tl c3020tr (by decide +kernel) c3020tl_closed c3020tr_closed
noncomputable def c3020 : VerifiedNonhalting4 := ⟨c3020M,
  GhostNGram.check_neverHalts c3020M c3020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3020t_closed)⟩
noncomputable def c3021M : Machine 4 := unpackMachine4 15298375297
noncomputable def c3021tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8aa7b6ed4d0149807b53401e3b6ed4d22a9807b5340527b6edaa0078807b5349aa601ed4d22a9edbb6a80001b6ee870078edbb6a88aa600014300000000180edb20000600078800050c9aa600014326a9edbb6a8
noncomputable def c3021tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa376ddcd54d4ddb7736935376ddcd000eddb771400000032810000ddb4a04f15376ddcd8aba01edb600006dbb6d001fa01edb622ae8009b3c0527b6ed4d007e8009b3c9aba0026cf26ae807b6d8
noncomputable def c3021tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656954987828) c3021tll c3021tlr
noncomputable def c3021trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8aa60025ead5db0000ca701e20025eac003b76d897000e000e25c0038f6d8973f6c000329cf15000048300000194e080006da538254d43db77d55db0003de5000e3db77d4f150f6ddf5a4d43db77d55350000483
noncomputable def c3021trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa376d9ef54d4ddb67be935376d9ef00283db67bd5350f6d9efa4d43db67bcf15376d9efa4d4000e7bcf1500039ef54d4000e7bd535012fecf000e04bfb1cf15012fecfa4d404bfb3cf150f6d9ef
noncomputable def c3021tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656839964587) c3021trl c3021trr
noncomputable def c3021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1089579531749) c3021tl c3021tr
noncomputable def c3021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1b6ec03db76d1eda00240018000), (unpackWindows 15 3 5 0x135762ae80fd576c7ed800a02939aa7154c078d26a54d478a80038000), c3021t⟩
theorem c3021tll_closed : every (GhostNGram.checkLocal c3021M c3021S 2) c3021tll.values = true := by
  decide +kernel
theorem c3021tlr_closed : every (GhostNGram.checkLocal c3021M c3021S 2) c3021tlr.values = true := by
  decide +kernel
theorem c3021tl_closed : every (GhostNGram.checkLocal c3021M c3021S 2) c3021tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656954987828) c3021tll c3021tlr (by decide +kernel) c3021tll_closed c3021tlr_closed
theorem c3021trl_closed : every (GhostNGram.checkLocal c3021M c3021S 2) c3021trl.values = true := by
  decide +kernel
theorem c3021trr_closed : every (GhostNGram.checkLocal c3021M c3021S 2) c3021trr.values = true := by
  decide +kernel
theorem c3021tr_closed : every (GhostNGram.checkLocal c3021M c3021S 2) c3021tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656839964587) c3021trl c3021trr (by decide +kernel) c3021trl_closed c3021trr_closed
theorem c3021t_closed : every (GhostNGram.checkLocal c3021M c3021S 2) c3021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1089579531749) c3021tl c3021tr (by decide +kernel) c3021tl_closed c3021tr_closed
noncomputable def c3021 : VerifiedNonhalting4 := ⟨c3021M,
  GhostNGram.check_neverHalts c3021M c3021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3021t_closed)⟩
noncomputable def c3022M : Machine 4 := unpackMachine4 15298391297
noncomputable def c3022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb0f103f70fd3333ccc00c0c30f0300f1
noncomputable def c3022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3fff3cf03fffcb03333cccff
noncomputable def c3022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3022tl c3022tr
noncomputable def c3022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3022t⟩
theorem c3022tl_closed : every (GhostNGram.checkLocal c3022M c3022S 1) c3022tl.values = true := by
  decide +kernel
theorem c3022tr_closed : every (GhostNGram.checkLocal c3022M c3022S 1) c3022tr.values = true := by
  decide +kernel
theorem c3022t_closed : every (GhostNGram.checkLocal c3022M c3022S 1) c3022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3022tl c3022tr (by decide +kernel) c3022tl_closed c3022tr_closed
noncomputable def c3022 : VerifiedNonhalting4 := ⟨c3022M,
  GhostNGram.check_neverHalts c3022M c3022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3022t_closed)⟩
noncomputable def c3023M : Machine 4 := unpackMachine4 14082247337
noncomputable def c3023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff03c43f230300300033c0c
noncomputable def c3023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3023t⟩
theorem c3023t_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023t.values = true := by
  decide +kernel
noncomputable def c3023 : VerifiedNonhalting4 := ⟨c3023M,
  GhostNGram.check_neverHalts c3023M c3023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3023t_closed)⟩
noncomputable def c3024M : Machine 4 := unpackMachine4 14274271357
noncomputable def c3024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffffcb3f23fc8c03c0c8c0df0340f100c3c0cc3c43f2
noncomputable def c3024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3024t⟩
theorem c3024t_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024t.values = true := by
  decide +kernel
noncomputable def c3024 : VerifiedNonhalting4 := ⟨c3024M,
  GhostNGram.check_neverHalts c3024M c3024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3024t_closed)⟩
noncomputable def c3025M : Machine 4 := unpackMachine4 14338271357
noncomputable def c3025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc0333fc0033fcbff2c00c3f2f037032c3c4030f0300f130373f2
noncomputable def c3025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3025t⟩
theorem c3025t_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025t.values = true := by
  decide +kernel
noncomputable def c3025 : VerifiedNonhalting4 := ⟨c3025M,
  GhostNGram.check_neverHalts c3025M c3025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3025t_closed)⟩
noncomputable def c3026M : Machine 4 := unpackMachine4 14530271357
noncomputable def c3026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03700d30370f100c3c0c03c400d
noncomputable def c3026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc0333fcff2c0c83f2cfcbff2
noncomputable def c3026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3026tl c3026tr
noncomputable def c3026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3026t⟩
theorem c3026tl_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026tl.values = true := by
  decide +kernel
theorem c3026tr_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026tr.values = true := by
  decide +kernel
theorem c3026t_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3026tl c3026tr (by decide +kernel) c3026tl_closed c3026tr_closed
noncomputable def c3026 : VerifiedNonhalting4 := ⟨c3026M,
  GhostNGram.check_neverHalts c3026M c3026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3026t_closed)⟩
noncomputable def c3027M : Machine 4 := unpackMachine4 14914271357
noncomputable def c3027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333ffff2cfc8ff230cfc32f037032c3c4030f0300f130343f2
noncomputable def c3027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3027t⟩
theorem c3027t_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027t.values = true := by
  decide +kernel
noncomputable def c3027 : VerifiedNonhalting4 := ⟨c3027M,
  GhostNGram.check_neverHalts c3027M c3027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3027t_closed)⟩
noncomputable def c3028M : Machine 4 := unpackMachine4 14978271357
noncomputable def c3028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccffffcb3f23fc8c33c0c8c0df0340f100c3c0cc3c43f2
noncomputable def c3028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3028t⟩
theorem c3028t_closed : every (GhostNGram.checkLocal c3028M c3028S 1) c3028t.values = true := by
  decide +kernel
noncomputable def c3028 : VerifiedNonhalting4 := ⟨c3028M,
  GhostNGram.check_neverHalts c3028M c3028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3028t_closed)⟩
noncomputable def c3029M : Machine 4 := unpackMachine4 15298271357
noncomputable def c3029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb00d3037c0d03c70f100c0c0cf03000d
noncomputable def c3029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33ffff20fcb3f23fc8c33
noncomputable def c3029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3029tl c3029tr
noncomputable def c3029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3029t⟩
theorem c3029tl_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029tl.values = true := by
  decide +kernel
theorem c3029tr_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029tr.values = true := by
  decide +kernel
theorem c3029t_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3029tl c3029tr (by decide +kernel) c3029tl_closed c3029tr_closed
noncomputable def c3029 : VerifiedNonhalting4 := ⟨c3029M,
  GhostNGram.check_neverHalts c3029M c3029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3029t_closed)⟩
noncomputable def c3030M : Machine 4 := unpackMachine4 14146279357
noncomputable def c3030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffff2cfc8ff2c00cc0df0340f100c3c0cc3c43f2
noncomputable def c3030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3030t⟩
theorem c3030t_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030t.values = true := by
  decide +kernel
noncomputable def c3030 : VerifiedNonhalting4 := ⟨c3030M,
  GhostNGram.check_neverHalts c3030M c3030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3030t_closed)⟩
noncomputable def c3031M : Machine 4 := unpackMachine4 14274279357
noncomputable def c3031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc0333ffff2cfc8ff2c00f032f034032c3c4030f0300f130343f2
noncomputable def c3031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3031t⟩
theorem c3031t_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031t.values = true := by
  decide +kernel
noncomputable def c3031 : VerifiedNonhalting4 := ⟨c3031M,
  GhostNGram.check_neverHalts c3031M c3031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3031t_closed)⟩
noncomputable def c3032M : Machine 4 := unpackMachine4 14466279357
noncomputable def c3032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f2c00c03f03c4c0d00c0c30f0300cd
noncomputable def c3032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3032t⟩
theorem c3032t_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032t.values = true := by
  decide +kernel
noncomputable def c3032 : VerifiedNonhalting4 := ⟨c3032M,
  GhostNGram.check_neverHalts c3032M c3032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3032t_closed)⟩
noncomputable def c3033M : Machine 4 := unpackMachine4 14914279357
noncomputable def c3033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333ffff2cfc8ff2c0cfc32f034c32c3c4030f0300f130343f2
noncomputable def c3033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3033t⟩
theorem c3033t_closed : every (GhostNGram.checkLocal c3033M c3033S 1) c3033t.values = true := by
  decide +kernel
noncomputable def c3033 : VerifiedNonhalting4 := ⟨c3033M,
  GhostNGram.check_neverHalts c3033M c3033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3033t_closed)⟩
noncomputable def c3034M : Machine 4 := unpackMachine4 15106279357
noncomputable def c3034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc400dff33ccc3f300f1f030ff03030cf000c00f00fc0ccc
noncomputable def c3034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3f3cfcccff03cc033c0cc3cd0c34f0d0fcb0f3
noncomputable def c3034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c3034tl c3034tr
noncomputable def c3034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3034t⟩
theorem c3034tl_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034tl.values = true := by
  decide +kernel
theorem c3034tr_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034tr.values = true := by
  decide +kernel
theorem c3034t_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c3034tl c3034tr (by decide +kernel) c3034tl_closed c3034tr_closed
noncomputable def c3034 : VerifiedNonhalting4 := ⟨c3034M,
  GhostNGram.check_neverHalts c3034M c3034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3034t_closed)⟩
noncomputable def c3035M : Machine 4 := unpackMachine4 14082295357
noncomputable def c3035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33c0c0c33f0cf3c3ff000c3c30fcc000c
noncomputable def c3035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f230fcf3f3334fcd03c4c0d3c340f2
noncomputable def c3035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c3035tl c3035tr
noncomputable def c3035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3035t⟩
theorem c3035tl_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035tl.values = true := by
  decide +kernel
theorem c3035tr_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035tr.values = true := by
  decide +kernel
theorem c3035t_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c3035tl c3035tr (by decide +kernel) c3035tl_closed c3035tr_closed
noncomputable def c3035 : VerifiedNonhalting4 := ⟨c3035M,
  GhostNGram.check_neverHalts c3035M c3035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3035t_closed)⟩
noncomputable def c3036M : Machine 4 := unpackMachine4 14082303357
noncomputable def c3036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3103c7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c3036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f230fcf3f3334fcd303430d3c340f2
noncomputable def c3036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c3036tl c3036tr
noncomputable def c3036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3036t⟩
theorem c3036tl_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036tl.values = true := by
  decide +kernel
theorem c3036tr_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036tr.values = true := by
  decide +kernel
theorem c3036t_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c3036tl c3036tr (by decide +kernel) c3036tl_closed c3036tr_closed
noncomputable def c3036 : VerifiedNonhalting4 := ⟨c3036M,
  GhostNGram.check_neverHalts c3036M c3036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3036t_closed)⟩
noncomputable def c3037M : Machine 4 := unpackMachine4 14085511357
noncomputable def c3037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc800e03c4030f030c0d
noncomputable def c3037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3037t⟩
theorem c3037t_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037t.values = true := by
  decide +kernel
noncomputable def c3037 : VerifiedNonhalting4 := ⟨c3037M,
  GhostNGram.check_neverHalts c3037M c3037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3037t_closed)⟩
noncomputable def c3038M : Machine 4 := unpackMachine4 14088711357
noncomputable def c3038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fc00e03c83f20c380f13037c0c00c3c3000c4ccd
noncomputable def c3038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3038t⟩
theorem c3038t_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038t.values = true := by
  decide +kernel
noncomputable def c3038 : VerifiedNonhalting4 := ⟨c3038M,
  GhostNGram.check_neverHalts c3038M c3038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3038t_closed)⟩
noncomputable def c3039M : Machine 4 := unpackMachine4 14101511357
noncomputable def c3039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc800e03c4030f030c0d
noncomputable def c3039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3039t⟩
theorem c3039t_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039t.values = true := by
  decide +kernel
noncomputable def c3039 : VerifiedNonhalting4 := ⟨c3039M,
  GhostNGram.check_neverHalts c3039M c3039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3039t_closed)⟩
noncomputable def c3040M : Machine 4 := unpackMachine4 14104711357
noncomputable def c3040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3103c7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c3040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc30e30fcf3f03c83f23c34ccd3f3400e
noncomputable def c3040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c3040tl c3040tr
noncomputable def c3040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3040t⟩
theorem c3040tl_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tl.values = true := by
  decide +kernel
theorem c3040tr_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tr.values = true := by
  decide +kernel
theorem c3040t_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c3040tl c3040tr (by decide +kernel) c3040tl_closed c3040tr_closed
noncomputable def c3040 : VerifiedNonhalting4 := ⟨c3040M,
  GhostNGram.check_neverHalts c3040M c3040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3040t_closed)⟩
noncomputable def c3041M : Machine 4 := unpackMachine4 14120711357
noncomputable def c3041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc803e03f80f100c3c0c30c4c0d
noncomputable def c3041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3041t⟩
theorem c3041t_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041t.values = true := by
  decide +kernel
noncomputable def c3041 : VerifiedNonhalting4 := ⟨c3041M,
  GhostNGram.check_neverHalts c3041M c3041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3041t_closed)⟩
noncomputable def c3042M : Machine 4 := unpackMachine4 14133511357
noncomputable def c3042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fc8c0d3c3403e03c7cccff33c0c00c00f0fc303f1
noncomputable def c3042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3042t⟩
theorem c3042t_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042t.values = true := by
  decide +kernel
noncomputable def c3042 : VerifiedNonhalting4 := ⟨c3042M,
  GhostNGram.check_neverHalts c3042M c3042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3042t_closed)⟩
noncomputable def c3043M : Machine 4 := unpackMachine4 14136711357
noncomputable def c3043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc803e03c4030f030c0d
noncomputable def c3043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3043t⟩
theorem c3043t_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043t.values = true := by
  decide +kernel
noncomputable def c3043 : VerifiedNonhalting4 := ⟨c3043M,
  GhostNGram.check_neverHalts c3043M c3043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3043t_closed)⟩
noncomputable def c3044M : Machine 4 := unpackMachine4 14139911357
noncomputable def c3044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf13037f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c3044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff0fc803e3334fcd03c833e
noncomputable def c3044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c3044tl c3044tr
noncomputable def c3044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3044t⟩
theorem c3044tl_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044tl.values = true := by
  decide +kernel
theorem c3044tr_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044tr.values = true := by
  decide +kernel
theorem c3044t_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c3044tl c3044tr (by decide +kernel) c3044tl_closed c3044tr_closed
noncomputable def c3044 : VerifiedNonhalting4 := ⟨c3044M,
  GhostNGram.check_neverHalts c3044M c3044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3044t_closed)⟩
noncomputable def c3045M : Machine 4 := unpackMachine4 14146319357
noncomputable def c3045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf033f0cf3300f000c0c303cc03f0
noncomputable def c3045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0c0c03f33fc0cd0fc4c0d3c343f2
noncomputable def c3045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3045tl c3045tr
noncomputable def c3045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3045t⟩
theorem c3045tl_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045tl.values = true := by
  decide +kernel
theorem c3045tr_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045tr.values = true := by
  decide +kernel
theorem c3045t_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3045tl c3045tr (by decide +kernel) c3045tl_closed c3045tr_closed
noncomputable def c3045 : VerifiedNonhalting4 := ⟨c3045M,
  GhostNGram.check_neverHalts c3045M c3045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3045t_closed)⟩
noncomputable def c3046M : Machine 4 := unpackMachine4 14274319357
noncomputable def c3046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff300f1fc33ff0f033cccf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c3046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0cfc03f30fcf3f0fc8fcd03c8ccd3c340cd0f34303
noncomputable def c3046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c3046tl c3046tr
noncomputable def c3046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3046t⟩
theorem c3046tl_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046tl.values = true := by
  decide +kernel
theorem c3046tr_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046tr.values = true := by
  decide +kernel
theorem c3046t_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c3046tl c3046tr (by decide +kernel) c3046tl_closed c3046tr_closed
noncomputable def c3046 : VerifiedNonhalting4 := ⟨c3046M,
  GhostNGram.check_neverHalts c3046M c3046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3046t_closed)⟩
noncomputable def c3047M : Machine 4 := unpackMachine4 14466319357
noncomputable def c3047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff03343f20c0ff0c03c4f3000c0c30f030c0d
noncomputable def c3047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3047t⟩
theorem c3047t_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047t.values = true := by
  decide +kernel
noncomputable def c3047 : VerifiedNonhalting4 := ⟨c3047M,
  GhostNGram.check_neverHalts c3047M c3047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3047t_closed)⟩
noncomputable def c3048M : Machine 4 := unpackMachine4 14530319357
noncomputable def c3048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1ff30031fc33ff0f033cccf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c3048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0cfc03f30fcf3f0fc8fcd03c8ccd3c340cd0f34303
noncomputable def c3048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c3048tl c3048tr
noncomputable def c3048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3048t⟩
theorem c3048tl_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048tl.values = true := by
  decide +kernel
theorem c3048tr_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048tr.values = true := by
  decide +kernel
theorem c3048t_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c3048tl c3048tr (by decide +kernel) c3048tl_closed c3048tr_closed
noncomputable def c3048 : VerifiedNonhalting4 := ⟨c3048M,
  GhostNGram.check_neverHalts c3048M c3048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3048t_closed)⟩
noncomputable def c3049M : Machine 4 := unpackMachine4 14914319357
noncomputable def c3049tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c3049tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdf034f0dfc340f1fc33cccff30c0d
noncomputable def c3049tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c3049tll c3049tlr
noncomputable def c3049trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0fc8ff20ccffcdf3343cd3f34cf2
noncomputable def c3049trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c3049tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c3049trl c3049trr
noncomputable def c3049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3049tl c3049tr
noncomputable def c3049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3049t⟩
theorem c3049tll_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049tll.values = true := by
  decide +kernel
theorem c3049tlr_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049tlr.values = true := by
  decide +kernel
theorem c3049tl_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c3049tll c3049tlr (by decide +kernel) c3049tll_closed c3049tlr_closed
theorem c3049trl_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049trl.values = true := by
  decide +kernel
theorem c3049trr_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049trr.values = true := by
  decide +kernel
theorem c3049tr_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c3049trl c3049trr (by decide +kernel) c3049trl_closed c3049trr_closed
theorem c3049t_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3049tl c3049tr (by decide +kernel) c3049tl_closed c3049tr_closed
noncomputable def c3049 : VerifiedNonhalting4 := ⟨c3049M,
  GhostNGram.check_neverHalts c3049M c3049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3049t_closed)⟩
noncomputable def c3050M : Machine 4 := unpackMachine4 15106319357
noncomputable def c3050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fc33cccff300f000c0c303cc3c0c
noncomputable def c3050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc03f33fc3f23034f0d0334333
noncomputable def c3050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3050tl c3050tr
noncomputable def c3050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3050t⟩
theorem c3050tl_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050tl.values = true := by
  decide +kernel
theorem c3050tr_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050tr.values = true := by
  decide +kernel
theorem c3050t_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3050tl c3050tr (by decide +kernel) c3050tl_closed c3050tr_closed
noncomputable def c3050 : VerifiedNonhalting4 := ⟨c3050M,
  GhostNGram.check_neverHalts c3050M c3050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3050t_closed)⟩
noncomputable def c3051M : Machine 4 := unpackMachine4 15170319357
noncomputable def c3051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff03343f20ccff0c03c4f3000c0c30f030c0d
noncomputable def c3051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3051t⟩
theorem c3051t_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051t.values = true := by
  decide +kernel
noncomputable def c3051 : VerifiedNonhalting4 := ⟨c3051M,
  GhostNGram.check_neverHalts c3051M c3051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3051t_closed)⟩
noncomputable def c3052M : Machine 4 := unpackMachine4 15234319357
noncomputable def c3052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff300f1fc33ff0f033cccf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c3052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0cfc03f30fcf3f0fc8fcd03c8ccd3c340cd0f34333
noncomputable def c3052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c3052tl c3052tr
noncomputable def c3052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3052t⟩
theorem c3052tl_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052tl.values = true := by
  decide +kernel
theorem c3052tr_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052tr.values = true := by
  decide +kernel
theorem c3052t_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c3052tl c3052tr (by decide +kernel) c3052tl_closed c3052tr_closed
noncomputable def c3052 : VerifiedNonhalting4 := ⟨c3052M,
  GhostNGram.check_neverHalts c3052M c3052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3052t_closed)⟩
noncomputable def c3053M : Machine 4 := unpackMachine4 14111143357
noncomputable def c3053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4c3df0f4cfdf033c3100c0cf0f3c00f1
noncomputable def c3053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cfcf3ffcfccce3ff7ffd0fcbcce
noncomputable def c3053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3053tl c3053tr
noncomputable def c3053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3053t⟩
theorem c3053tl_closed : every (GhostNGram.checkLocal c3053M c3053S 1) c3053tl.values = true := by
  decide +kernel
theorem c3053tr_closed : every (GhostNGram.checkLocal c3053M c3053S 1) c3053tr.values = true := by
  decide +kernel
theorem c3053t_closed : every (GhostNGram.checkLocal c3053M c3053S 1) c3053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3053tl c3053tr (by decide +kernel) c3053tl_closed c3053tr_closed
noncomputable def c3053 : VerifiedNonhalting4 := ⟨c3053M,
  GhostNGram.check_neverHalts c3053M c3053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3053t_closed)⟩
noncomputable def c3054M : Machine 4 := unpackMachine4 14274351357
noncomputable def c3054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc0333ffff2cfc8ff2300fc32f0f7032c3c4030f0300f130f43f2
noncomputable def c3054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3054t⟩
theorem c3054t_closed : every (GhostNGram.checkLocal c3054M c3054S 1) c3054t.values = true := by
  decide +kernel
noncomputable def c3054 : VerifiedNonhalting4 := ⟨c3054M,
  GhostNGram.check_neverHalts c3054M c3054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3054t_closed)⟩
noncomputable def c3055M : Machine 4 := unpackMachine4 14338351357
noncomputable def c3055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc0333fc0033fcbff2c00c3f2f0f7c32c3c4030f0300f130f73f2
noncomputable def c3055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3055t⟩
theorem c3055t_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055t.values = true := by
  decide +kernel
noncomputable def c3055 : VerifiedNonhalting4 := ⟨c3055M,
  GhostNGram.check_neverHalts c3055M c3055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3055t_closed)⟩
noncomputable def c3056M : Machine 4 := unpackMachine4 14466351357
noncomputable def c3056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00ccff30cbc320fc803d30f7c0c00c0c0c03c7c3d
noncomputable def c3056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3056t⟩
theorem c3056t_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056t.values = true := by
  decide +kernel
noncomputable def c3056 : VerifiedNonhalting4 := ⟨c3056M,
  GhostNGram.check_neverHalts c3056M c3056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3056t_closed)⟩
noncomputable def c3057M : Machine 4 := unpackMachine4 14530351357
noncomputable def c3057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c83f2f00cc3d00c3c0c03c7c3d
noncomputable def c3057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3057t⟩
theorem c3057t_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057t.values = true := by
  decide +kernel
noncomputable def c3057 : VerifiedNonhalting4 := ⟨c3057M,
  GhostNGram.check_neverHalts c3057M c3057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3057t_closed)⟩
noncomputable def c3058M : Machine 4 := unpackMachine4 14914351357
noncomputable def c3058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c83f2f0ccc3d00c3c0c03c7c3d
noncomputable def c3058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3058t⟩
theorem c3058t_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058t.values = true := by
  decide +kernel
noncomputable def c3058 : VerifiedNonhalting4 := ⟨c3058M,
  GhostNGram.check_neverHalts c3058M c3058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3058t_closed)⟩
noncomputable def c3059M : Machine 4 := unpackMachine4 14978351357
noncomputable def c3059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c83f2f0ccc3d00c3c0c03c7c3d
noncomputable def c3059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3059t⟩
theorem c3059t_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059t.values = true := by
  decide +kernel
noncomputable def c3059 : VerifiedNonhalting4 := ⟨c3059M,
  GhostNGram.check_neverHalts c3059M c3059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3059t_closed)⟩
noncomputable def c3060M : Machine 4 := unpackMachine4 15298351357
noncomputable def c3060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc3f2f0cccff30f7c3d00c3c0c03c7c32
noncomputable def c3060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3060t⟩
theorem c3060t_closed : every (GhostNGram.checkLocal c3060M c3060S 1) c3060t.values = true := by
  decide +kernel
noncomputable def c3060 : VerifiedNonhalting4 := ⟨c3060M,
  GhostNGram.check_neverHalts c3060M c3060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3060t_closed)⟩
noncomputable def c3061M : Machine 4 := unpackMachine4 14274359357
noncomputable def c3061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff00ccffffcb3f23fc8c03c0c8c3df0f40f100c3c0cc3c43f2
noncomputable def c3061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3061t⟩
theorem c3061t_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061t.values = true := by
  decide +kernel
noncomputable def c3061 : VerifiedNonhalting4 := ⟨c3061M,
  GhostNGram.check_neverHalts c3061M c3061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3061t_closed)⟩
noncomputable def c3062M : Machine 4 := unpackMachine4 14466359357
noncomputable def c3062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d00c40f100f4c0c00c3c300033c0c
noncomputable def c3062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff00cc3ff0fc3f233f7cfd03c8c03
noncomputable def c3062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3062tl c3062tr
noncomputable def c3062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3062t⟩
theorem c3062tl_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062tl.values = true := by
  decide +kernel
theorem c3062tr_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062tr.values = true := by
  decide +kernel
theorem c3062t_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3062tl c3062tr (by decide +kernel) c3062tl_closed c3062tr_closed
noncomputable def c3062 : VerifiedNonhalting4 := ⟨c3062M,
  GhostNGram.check_neverHalts c3062M c3062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3062t_closed)⟩
noncomputable def c3063M : Machine 4 := unpackMachine4 14914359357
noncomputable def c3063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c83f2f0ccc3d00c3c0c03c7c3d
noncomputable def c3063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3063t⟩
theorem c3063t_closed : every (GhostNGram.checkLocal c3063M c3063S 1) c3063t.values = true := by
  decide +kernel
noncomputable def c3063 : VerifiedNonhalting4 := ⟨c3063M,
  GhostNGram.check_neverHalts c3063M c3063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3063t_closed)⟩
noncomputable def c3064M : Machine 4 := unpackMachine4 15106359357
noncomputable def c3064tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccf033f0c3333cf000c3c30fcc3ff0
noncomputable def c3064tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3df0f433d3cf40f13f33fcc0cc4c3d
noncomputable def c3064tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c3064tll c3064tlr
noncomputable def c3064trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0cff3333cc0f2f3f4ffdfff43f2
noncomputable def c3064trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fffccc3ff0fff3f
noncomputable def c3064tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c3064trl c3064trr
noncomputable def c3064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3064tl c3064tr
noncomputable def c3064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3064t⟩
theorem c3064tll_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064tll.values = true := by
  decide +kernel
theorem c3064tlr_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064tlr.values = true := by
  decide +kernel
theorem c3064tl_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c3064tll c3064tlr (by decide +kernel) c3064tll_closed c3064tlr_closed
theorem c3064trl_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064trl.values = true := by
  decide +kernel
theorem c3064trr_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064trr.values = true := by
  decide +kernel
theorem c3064tr_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c3064trl c3064trr (by decide +kernel) c3064trl_closed c3064trr_closed
theorem c3064t_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3064tl c3064tr (by decide +kernel) c3064tl_closed c3064tr_closed
noncomputable def c3064 : VerifiedNonhalting4 := ⟨c3064M,
  GhostNGram.check_neverHalts c3064M c3064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3064t_closed)⟩
noncomputable def c3065M : Machine 4 := unpackMachine4 14082375357
noncomputable def c3065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccff33f0c0333cccf3c3ff000c3c30fcc3c0c
noncomputable def c3065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f230fcf3f33f4ffd03c4c3d3cf40f2
noncomputable def c3065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c3065tl c3065tr
noncomputable def c3065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3065t⟩
theorem c3065tl_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065tl.values = true := by
  decide +kernel
theorem c3065tr_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065tr.values = true := by
  decide +kernel
theorem c3065t_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c3065tl c3065tr (by decide +kernel) c3065tl_closed c3065tr_closed
noncomputable def c3065 : VerifiedNonhalting4 := ⟨c3065M,
  GhostNGram.check_neverHalts c3065M c3065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3065t_closed)⟩
noncomputable def c3066M : Machine 4 := unpackMachine4 14082383357
noncomputable def c3066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc0fd30f4f3d0fcbfcc03c7f0c00c3c0cf3303f1
noncomputable def c3066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3066t⟩
theorem c3066t_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066t.values = true := by
  decide +kernel
noncomputable def c3066 : VerifiedNonhalting4 := ⟨c3066M,
  GhostNGram.check_neverHalts c3066M c3066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3066t_closed)⟩
noncomputable def c3067M : Machine 4 := unpackMachine4 14146399357
noncomputable def c3067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc4fccff30ccc3c33f0cf333c0c0030c0cf3c0030f0c3f30ffc030c
noncomputable def c3067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3cfc0c330fc0ff03c8cfd3ff433d00f4c3d3cf43f2
noncomputable def c3067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3067tl c3067tr
noncomputable def c3067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3067t⟩
theorem c3067tl_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067tl.values = true := by
  decide +kernel
theorem c3067tr_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067tr.values = true := by
  decide +kernel
theorem c3067t_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3067tl c3067tr (by decide +kernel) c3067tl_closed c3067tr_closed
noncomputable def c3067 : VerifiedNonhalting4 := ⟨c3067M,
  GhostNGram.check_neverHalts c3067M c3067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3067t_closed)⟩
noncomputable def c3068M : Machine 4 := unpackMachine4 14466399357
noncomputable def c3068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff33fc3f200f4c3d030cf0cfc30c0c00c0330f0300f1
noncomputable def c3068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3068t⟩
theorem c3068t_closed : every (GhostNGram.checkLocal c3068M c3068S 1) c3068t.values = true := by
  decide +kernel
noncomputable def c3068 : VerifiedNonhalting4 := ⟨c3068M,
  GhostNGram.check_neverHalts c3068M c3068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3068t_closed)⟩
noncomputable def c3069M : Machine 4 := unpackMachine4 14530399357
noncomputable def c3069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1ff30331f333f0c3330fccf033ff03033f3000c3c30f3c0f0c
noncomputable def c3069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fcc3f3cfccff0fc8ffd03c8f3d30f433d33f40c3
noncomputable def c3069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c3069tl c3069tr
noncomputable def c3069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3069t⟩
theorem c3069tl_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069tl.values = true := by
  decide +kernel
theorem c3069tr_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069tr.values = true := by
  decide +kernel
theorem c3069t_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c3069tl c3069tr (by decide +kernel) c3069tl_closed c3069tr_closed
noncomputable def c3069 : VerifiedNonhalting4 := ⟨c3069M,
  GhostNGram.check_neverHalts c3069M c3069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3069t_closed)⟩
noncomputable def c3070M : Machine 4 := unpackMachine4 15106399357
noncomputable def c3070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fc33cccff33c0c00c03f03030f0c
noncomputable def c3070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ff33fc3f200f4c3d3cf40f3
noncomputable def c3070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3070tl c3070tr
noncomputable def c3070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3070t⟩
theorem c3070tl_closed : every (GhostNGram.checkLocal c3070M c3070S 1) c3070tl.values = true := by
  decide +kernel
theorem c3070tr_closed : every (GhostNGram.checkLocal c3070M c3070S 1) c3070tr.values = true := by
  decide +kernel
theorem c3070t_closed : every (GhostNGram.checkLocal c3070M c3070S 1) c3070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3070tl c3070tr (by decide +kernel) c3070tl_closed c3070tr_closed
noncomputable def c3070 : VerifiedNonhalting4 := ⟨c3070M,
  GhostNGram.check_neverHalts c3070M c3070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3070t_closed)⟩
noncomputable def c3071M : Machine 4 := unpackMachine4 15170399357
noncomputable def c3071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7cccff30f0c00c0c0cf033f0c
noncomputable def c3071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ff33fc3f200f4c3d3cf40f3
noncomputable def c3071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3071tl c3071tr
noncomputable def c3071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3071t⟩
theorem c3071tl_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071tl.values = true := by
  decide +kernel
theorem c3071tr_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071tr.values = true := by
  decide +kernel
theorem c3071t_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3071tl c3071tr (by decide +kernel) c3071tl_closed c3071tr_closed
noncomputable def c3071 : VerifiedNonhalting4 := ⟨c3071M,
  GhostNGram.check_neverHalts c3071M c3071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3071t_closed)⟩
noncomputable def c3072M : Machine 4 := unpackMachine4 15234399357
noncomputable def c3072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f203cc0ff03c403d00c0c0cf030c3d
noncomputable def c3072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3072t⟩
theorem c3072t_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072t.values = true := by
  decide +kernel
noncomputable def c3072 : VerifiedNonhalting4 := ⟨c3072M,
  GhostNGram.check_neverHalts c3072M c3072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3072t_closed)⟩
noncomputable def c3073M : Machine 4 := unpackMachine4 14149447377
noncomputable def c3073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c833233c7cf130c80ccc33300c00c3030f0300f1
noncomputable def c3073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc333fffcef00ccc3f0383cefcc83f23038fce
noncomputable def c3073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3073tl c3073tr
noncomputable def c3073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3073t⟩
theorem c3073tl_closed : every (GhostNGram.checkLocal c3073M c3073S 1) c3073tl.values = true := by
  decide +kernel
theorem c3073tr_closed : every (GhostNGram.checkLocal c3073M c3073S 1) c3073tr.values = true := by
  decide +kernel
theorem c3073t_closed : every (GhostNGram.checkLocal c3073M c3073S 1) c3073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3073tl c3073tr (by decide +kernel) c3073tl_closed c3073tr_closed
noncomputable def c3073 : VerifiedNonhalting4 := ⟨c3073M,
  GhostNGram.check_neverHalts c3073M c3073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3073t_closed)⟩
noncomputable def c3074M : Machine 4 := unpackMachine4 14277447377
noncomputable def c3074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc83f2cccbcf10cc8f32c3c70cc03c7c0c00c30300330cf1
noncomputable def c3074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fccc33f3bfcef30fc0e0f3b00e3fcbff2303b3ce
noncomputable def c3074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3074tl c3074tr
noncomputable def c3074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3074t⟩
theorem c3074tl_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tl.values = true := by
  decide +kernel
theorem c3074tr_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tr.values = true := by
  decide +kernel
theorem c3074t_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3074tl c3074tr (by decide +kernel) c3074tl_closed c3074tr_closed
noncomputable def c3074 : VerifiedNonhalting4 := ⟨c3074M,
  GhostNGram.check_neverHalts c3074M c3074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3074t_closed)⟩
noncomputable def c3075M : Machine 4 := unpackMachine4 14469447377
noncomputable def c3075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10c33f0c033000c00c3030ccc3c0c
noncomputable def c3075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff300cf03330cc0e00c83320fc83ce
noncomputable def c3075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c3075tl c3075tr
noncomputable def c3075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3075t⟩
theorem c3075tl_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075tl.values = true := by
  decide +kernel
theorem c3075tr_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075tr.values = true := by
  decide +kernel
theorem c3075t_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c3075tl c3075tr (by decide +kernel) c3075tl_closed c3075tr_closed
noncomputable def c3075 : VerifiedNonhalting4 := ⟨c3075M,
  GhostNGram.check_neverHalts c3075M c3075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3075t_closed)⟩
noncomputable def c3076M : Machine 4 := unpackMachine4 14597447377
noncomputable def c3076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300f10333ccc0f303f0cfc00f000c3030c3c3c0c
noncomputable def c3076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0f38cc33f0cc0e0c383320fc4ff10fc8f0e
noncomputable def c3076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c3076tl c3076tr
noncomputable def c3076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3076t⟩
theorem c3076tl_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076tl.values = true := by
  decide +kernel
theorem c3076tr_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076tr.values = true := by
  decide +kernel
theorem c3076t_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c3076tl c3076tr (by decide +kernel) c3076tl_closed c3076tr_closed
noncomputable def c3076 : VerifiedNonhalting4 := ⟨c3076M,
  GhostNGram.check_neverHalts c3076M c3076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3076t_closed)⟩
noncomputable def c3077M : Machine 4 := unpackMachine4 14789447377
noncomputable def c3077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cccff0fc8c0e0f380f133c7c0c00c30300330332
noncomputable def c3077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3077t⟩
theorem c3077t_closed : every (GhostNGram.checkLocal c3077M c3077S 1) c3077t.values = true := by
  decide +kernel
noncomputable def c3077 : VerifiedNonhalting4 := ⟨c3077M,
  GhostNGram.check_neverHalts c3077M c3077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3077t_closed)⟩
noncomputable def c3078M : Machine 4 := unpackMachine4 14917447377
noncomputable def c3078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8cf1f3c433203330cc00c3030f0300f1
noncomputable def c3078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcffff38cf3f3cc3ce0fc8c0ef038fce
noncomputable def c3078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3078tl c3078tr
noncomputable def c3078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3078t⟩
theorem c3078tl_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078tl.values = true := by
  decide +kernel
theorem c3078tr_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078tr.values = true := by
  decide +kernel
theorem c3078t_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3078tl c3078tr (by decide +kernel) c3078tl_closed c3078tr_closed
noncomputable def c3078 : VerifiedNonhalting4 := ⟨c3078M,
  GhostNGram.check_neverHalts c3078M c3078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3078t_closed)⟩
noncomputable def c3079M : Machine 4 := unpackMachine4 15109447377
noncomputable def c3079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ccc0f33fcccfc3c0c00c3030c3c00cc
noncomputable def c3079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccf33fcccff3038f0e3fc43320fc83ce
noncomputable def c3079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c3079tl c3079tr
noncomputable def c3079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3079t⟩
theorem c3079tl_closed : every (GhostNGram.checkLocal c3079M c3079S 1) c3079tl.values = true := by
  decide +kernel
theorem c3079tr_closed : every (GhostNGram.checkLocal c3079M c3079S 1) c3079tr.values = true := by
  decide +kernel
theorem c3079t_closed : every (GhostNGram.checkLocal c3079M c3079S 1) c3079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c3079tl c3079tr (by decide +kernel) c3079tl_closed c3079tr_closed
noncomputable def c3079 : VerifiedNonhalting4 := ⟨c3079M,
  GhostNGram.check_neverHalts c3079M c3079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3079t_closed)⟩
noncomputable def c3080M : Machine 4 := unpackMachine4 15237447377
noncomputable def c3080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cccff0fc8c0e0f380f133c7c0c00c30300330332
noncomputable def c3080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3080t⟩
theorem c3080t_closed : every (GhostNGram.checkLocal c3080M c3080S 1) c3080t.values = true := by
  decide +kernel
noncomputable def c3080 : VerifiedNonhalting4 := ⟨c3080M,
  GhostNGram.check_neverHalts c3080M c3080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3080t_closed)⟩
noncomputable def c3081M : Machine 4 := unpackMachine4 15301447377
noncomputable def c3081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff300f10f30cccf330fccf0303f0cfc00f000c3030c3c00cc
noncomputable def c3081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffcff30f38cf333fcc0e0c383320fc4ff10fc8f0e
noncomputable def c3081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c3081tl c3081tr
noncomputable def c3081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3081t⟩
theorem c3081tl_closed : every (GhostNGram.checkLocal c3081M c3081S 1) c3081tl.values = true := by
  decide +kernel
theorem c3081tr_closed : every (GhostNGram.checkLocal c3081M c3081S 1) c3081tr.values = true := by
  decide +kernel
theorem c3081t_closed : every (GhostNGram.checkLocal c3081M c3081S 1) c3081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c3081tl c3081tr (by decide +kernel) c3081tl_closed c3081tr_closed
noncomputable def c3081 : VerifiedNonhalting4 := ⟨c3081M,
  GhostNGram.check_neverHalts c3081M c3081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3081t_closed)⟩
noncomputable def c3082M : Machine 4 := unpackMachine4 14088671377
noncomputable def c3082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf23337ccd03cb03103c7c0c00c3c3000c70f1
noncomputable def c3082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc0e30ffc3fffcb00e0fcb3f23fc8c0e
noncomputable def c3082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3082tl c3082tr
noncomputable def c3082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3082t⟩
theorem c3082tl_closed : every (GhostNGram.checkLocal c3082M c3082S 1) c3082tl.values = true := by
  decide +kernel
theorem c3082tr_closed : every (GhostNGram.checkLocal c3082M c3082S 1) c3082tr.values = true := by
  decide +kernel
theorem c3082t_closed : every (GhostNGram.checkLocal c3082M c3082S 1) c3082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3082tl c3082tr (by decide +kernel) c3082tl_closed c3082tr_closed
noncomputable def c3082 : VerifiedNonhalting4 := ⟨c3082M,
  GhostNGram.check_neverHalts c3082M c3082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3082t_closed)⟩
noncomputable def c3083M : Machine 4 := unpackMachine4 14088711377
noncomputable def c3083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8ccdf334cf2c0c40f100c3c30f0330f1
noncomputable def c3083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fff0ef0fccfff03830e3fcbff23038f0e
noncomputable def c3083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3083tl c3083tr
noncomputable def c3083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3083t⟩
theorem c3083tl_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083tl.values = true := by
  decide +kernel
theorem c3083tr_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083tr.values = true := by
  decide +kernel
theorem c3083t_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3083tl c3083tr (by decide +kernel) c3083tl_closed c3083tr_closed
noncomputable def c3083 : VerifiedNonhalting4 := ⟨c3083M,
  GhostNGram.check_neverHalts c3083M c3083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3083t_closed)⟩
noncomputable def c3084M : Machine 4 := unpackMachine4 14088751377
noncomputable def c3084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff303bcf20fcbc0ef3f40f133f7c0c00c3c30c0c4cf2
noncomputable def c3084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3084t⟩
theorem c3084t_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084t.values = true := by
  decide +kernel
noncomputable def c3084 : VerifiedNonhalting4 := ⟨c3084M,
  GhostNGram.check_neverHalts c3084M c3084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3084t_closed)⟩
noncomputable def c3085M : Machine 4 := unpackMachine4 14088775377
noncomputable def c3085tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c400f13cf33f3cc300c4f0ccfc330f00c000c3f030fc03033cc
noncomputable def c3085tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f20cfc830f23c3cbf0f2f0fc4f0fdf03c403f130fc7f0fd
noncomputable def c3085tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c3085tll c3085tlr
noncomputable def c3085trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30efcc38f00efc038330e3ffcbfff2fcfc80ff20ffc8300e
noncomputable def c3085trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffcf0fffc3fc33ff3c0fff03f0fc38ff0effc3830ff
noncomputable def c3085tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c3085trl c3085trr
noncomputable def c3085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c3085tl c3085tr
noncomputable def c3085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3085t⟩
theorem c3085tll_closed : every (GhostNGram.checkLocal c3085M c3085S 2) c3085tll.values = true := by
  decide +kernel
theorem c3085tlr_closed : every (GhostNGram.checkLocal c3085M c3085S 2) c3085tlr.values = true := by
  decide +kernel
theorem c3085tl_closed : every (GhostNGram.checkLocal c3085M c3085S 2) c3085tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c3085tll c3085tlr (by decide +kernel) c3085tll_closed c3085tlr_closed
theorem c3085trl_closed : every (GhostNGram.checkLocal c3085M c3085S 2) c3085trl.values = true := by
  decide +kernel
theorem c3085trr_closed : every (GhostNGram.checkLocal c3085M c3085S 2) c3085trr.values = true := by
  decide +kernel
theorem c3085tr_closed : every (GhostNGram.checkLocal c3085M c3085S 2) c3085tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c3085trl c3085trr (by decide +kernel) c3085trl_closed c3085trr_closed
theorem c3085t_closed : every (GhostNGram.checkLocal c3085M c3085S 2) c3085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c3085tl c3085tr (by decide +kernel) c3085tl_closed c3085tr_closed
noncomputable def c3085 : VerifiedNonhalting4 := ⟨c3085M,
  GhostNGram.check_neverHalts c3085M c3085S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3085t_closed)⟩
noncomputable def c3086M : Machine 4 := unpackMachine4 14088799377
noncomputable def c3086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fcbcfdc3c4cfd33cbcccc0c7c0c00c3c3033300f1
noncomputable def c3086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcf0efc3bc0effc8c0e0c3bc3f
noncomputable def c3086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3086tl c3086tr
noncomputable def c3086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3086t⟩
theorem c3086tl_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086tl.values = true := by
  decide +kernel
theorem c3086tr_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086tr.values = true := by
  decide +kernel
theorem c3086t_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3086tl c3086tr (by decide +kernel) c3086tl_closed c3086tr_closed
noncomputable def c3086 : VerifiedNonhalting4 := ⟨c3086M,
  GhostNGram.check_neverHalts c3086M c3086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3086t_closed)⟩
noncomputable def c3087M : Machine 4 := unpackMachine4 14155847377
noncomputable def c3087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff200cb0320fcb0f133c7c0c00c303003c7cf1
noncomputable def c3087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3f3bfce300f0ce0f3bc0e0038c0e033b3ce
noncomputable def c3087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3087tl c3087tr
noncomputable def c3087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3087t⟩
theorem c3087tl_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087tl.values = true := by
  decide +kernel
theorem c3087tr_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087tr.values = true := by
  decide +kernel
theorem c3087t_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3087tl c3087tr (by decide +kernel) c3087tl_closed c3087tr_closed
noncomputable def c3087 : VerifiedNonhalting4 := ⟨c3087M,
  GhostNGram.check_neverHalts c3087M c3087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3087t_closed)⟩
noncomputable def c3088M : Machine 4 := unpackMachine4 14283847377
noncomputable def c3088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff03bff23038c03cfcb0320fc80f100c3c0cc3c4ff2
noncomputable def c3088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3088t⟩
theorem c3088t_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088t.values = true := by
  decide +kernel
noncomputable def c3088 : VerifiedNonhalting4 := ⟨c3088M,
  GhostNGram.check_neverHalts c3088M c3088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3088t_closed)⟩
noncomputable def c3089M : Machine 4 := unpackMachine4 14347847377
noncomputable def c3089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc0333fc003303bc0ec00cff20fcb3f2c3c4030f0300f1c0cbff2
noncomputable def c3089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3089t⟩
theorem c3089t_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089t.values = true := by
  decide +kernel
noncomputable def c3089 : VerifiedNonhalting4 := ⟨c3089M,
  GhostNGram.check_neverHalts c3089M c3089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3089t_closed)⟩
noncomputable def c3090M : Machine 4 := unpackMachine4 14475847377
noncomputable def c3090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cb0f100cb0323033c0c00c000cc0300f1
noncomputable def c3090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc0e300fc03003b00ecfc8ff2ffc8c0e
noncomputable def c3090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3090tl c3090tr
noncomputable def c3090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3090t⟩
theorem c3090tl_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090tl.values = true := by
  decide +kernel
theorem c3090tr_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090tr.values = true := by
  decide +kernel
theorem c3090t_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3090tl c3090tr (by decide +kernel) c3090tl_closed c3090tr_closed
noncomputable def c3090 : VerifiedNonhalting4 := ⟨c3090M,
  GhostNGram.check_neverHalts c3090M c3090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3090t_closed)⟩
noncomputable def c3091M : Machine 4 := unpackMachine4 14603847377
noncomputable def c3091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0320fcb0f100c3c0c03c4032
noncomputable def c3091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc0333fcc0effc800ec03bc0e
noncomputable def c3091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3091tl c3091tr
noncomputable def c3091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3091t⟩
theorem c3091tl_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091tl.values = true := by
  decide +kernel
theorem c3091tr_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091tr.values = true := by
  decide +kernel
theorem c3091t_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3091tl c3091tr (by decide +kernel) c3091tl_closed c3091tr_closed
noncomputable def c3091 : VerifiedNonhalting4 := ⟨c3091M,
  GhostNGram.check_neverHalts c3091M c3091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3091t_closed)⟩
noncomputable def c3092M : Machine 4 := unpackMachine4 14859847377
noncomputable def c3092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f200cb0320fc80f100c3c0cf0c70f1
noncomputable def c3092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff338c3333ffc0effcb00e3038cce
noncomputable def c3092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3092tl c3092tr
noncomputable def c3092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3092t⟩
theorem c3092tl_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092tl.values = true := by
  decide +kernel
theorem c3092tr_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092tr.values = true := by
  decide +kernel
theorem c3092t_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3092tl c3092tr (by decide +kernel) c3092tl_closed c3092tr_closed
noncomputable def c3092 : VerifiedNonhalting4 := ⟨c3092M,
  GhostNGram.check_neverHalts c3092M c3092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3092t_closed)⟩
noncomputable def c3093M : Machine 4 := unpackMachine4 14923847377
noncomputable def c3093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333ffc0effc8c0e30cf3f2f0c83f2c3c4030f0300f1c0c8ff2
noncomputable def c3093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3093t⟩
theorem c3093t_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093t.values = true := by
  decide +kernel
noncomputable def c3093 : VerifiedNonhalting4 := ⟨c3093M,
  GhostNGram.check_neverHalts c3093M c3093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3093t_closed)⟩
noncomputable def c3094M : Machine 4 := unpackMachine4 14987847377
noncomputable def c3094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccfff03bff23038c33cfcb0320fc80f100c3c0cc3c4ff2
noncomputable def c3094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3094t⟩
theorem c3094t_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094t.values = true := by
  decide +kernel
noncomputable def c3094 : VerifiedNonhalting4 := ⟨c3094M,
  GhostNGram.check_neverHalts c3094M c3094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3094t_closed)⟩
noncomputable def c3095M : Machine 4 := unpackMachine4 15115847377
noncomputable def c3095t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f30c3fc0f0e00fc8300ecc0cc00f1300c8c0cc000c0f00c0cf303332
noncomputable def c3095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c3095t⟩
theorem c3095t_closed : every (GhostNGram.checkLocal c3095M c3095S 2) c3095t.values = true := by
  decide +kernel
noncomputable def c3095 : VerifiedNonhalting4 := ⟨c3095M,
  GhostNGram.check_neverHalts c3095M c3095S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3095t_closed)⟩
noncomputable def c3096M : Machine 4 := unpackMachine4 15243847377
noncomputable def c3096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2c0c83f2cfcb0f100c3c0c03c4032
noncomputable def c3096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3333fc0ce0038c0ef03b0ce
noncomputable def c3096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3096tl c3096tr
noncomputable def c3096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3096t⟩
theorem c3096tl_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096tl.values = true := by
  decide +kernel
theorem c3096tr_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096tr.values = true := by
  decide +kernel
theorem c3096t_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3096tl c3096tr (by decide +kernel) c3096tl_closed c3096tr_closed
noncomputable def c3096 : VerifiedNonhalting4 := ⟨c3096M,
  GhostNGram.check_neverHalts c3096M c3096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3096t_closed)⟩
noncomputable def c3097M : Machine 4 := unpackMachine4 15307847377
noncomputable def c3097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0320fcb3f203c70f100c0c0cf030032
noncomputable def c3097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33ffc0e003b00e3038c33
noncomputable def c3097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3097tl c3097tr
noncomputable def c3097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3097t⟩
theorem c3097tl_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097tl.values = true := by
  decide +kernel
theorem c3097tr_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097tr.values = true := by
  decide +kernel
theorem c3097t_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3097tl c3097tr (by decide +kernel) c3097tl_closed c3097tr_closed
noncomputable def c3097 : VerifiedNonhalting4 := ⟨c3097M,
  GhostNGram.check_neverHalts c3097M c3097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3097t_closed)⟩
noncomputable def c3098M : Machine 4 := unpackMachine4 14159047377
noncomputable def c3098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc0effc8c0ec00c3f2cfc80f100c3c0cc3c4ff2
noncomputable def c3098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3098t⟩
theorem c3098t_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098t.values = true := by
  decide +kernel
noncomputable def c3098 : VerifiedNonhalting4 := ⟨c3098M,
  GhostNGram.check_neverHalts c3098M c3098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3098t_closed)⟩
noncomputable def c3099M : Machine 4 := unpackMachine4 14287047377
noncomputable def c3099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc0333ffc0effc8c0ec00f3f2c0c83f2c3c4030f0300f100c8ff2
noncomputable def c3099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3099t⟩
theorem c3099t_closed : every (GhostNGram.checkLocal c3099M c3099S 1) c3099t.values = true := by
  decide +kernel
noncomputable def c3099 : VerifiedNonhalting4 := ⟨c3099M,
  GhostNGram.check_neverHalts c3099M c3099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3099t_closed)⟩
noncomputable def c3100M : Machine 4 := unpackMachine4 14351047377
noncomputable def c3100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff000cc0ef03b0033fc83f2cfc80f100c3c0cc3c7ff2
noncomputable def c3100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3100t⟩
theorem c3100t_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100t.values = true := by
  decide +kernel
noncomputable def c3100 : VerifiedNonhalting4 := ⟨c3100M,
  GhostNGram.check_neverHalts c3100M c3100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3100t_closed)⟩
noncomputable def c3101M : Machine 4 := unpackMachine4 14607047377
noncomputable def c3101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff303b003f00cc3200c3c0c03c43f2
noncomputable def c3101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3101t⟩
theorem c3101t_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101t.values = true := by
  decide +kernel
noncomputable def c3101 : VerifiedNonhalting4 := ⟨c3101M,
  GhostNGram.check_neverHalts c3101M c3101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3101t_closed)⟩
noncomputable def c3102M : Machine 4 := unpackMachine4 14927047377
noncomputable def c3102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333ffc0effc8c0ec0cf3f2f0c83f2c3c4030f0300f130c8ff2
noncomputable def c3102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3102t⟩
theorem c3102t_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102t.values = true := by
  decide +kernel
noncomputable def c3102 : VerifiedNonhalting4 := ⟨c3102M,
  GhostNGram.check_neverHalts c3102M c3102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3102t_closed)⟩
noncomputable def c3103M : Machine 4 := unpackMachine4 14991047377
noncomputable def c3103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccffc0ccc0ef038c333fc83f2cfc80f100c3c0cc3c7ff2
noncomputable def c3103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3103t⟩
theorem c3103t_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103t.values = true := by
  decide +kernel
noncomputable def c3103 : VerifiedNonhalting4 := ⟨c3103M,
  GhostNGram.check_neverHalts c3103M c3103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3103t_closed)⟩
noncomputable def c3104M : Machine 4 := unpackMachine4 15183047377
noncomputable def c3104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff33fc03330383cec0cccf10fcbc0c00c0c0c03c400e
noncomputable def c3104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3104t⟩
theorem c3104t_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104t.values = true := by
  decide +kernel
noncomputable def c3104 : VerifiedNonhalting4 := ⟨c3104M,
  GhostNGram.check_neverHalts c3104M c3104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3104t_closed)⟩
noncomputable def c3105M : Machine 4 := unpackMachine4 15311047377
noncomputable def c3105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc380f10fc8c0ef330fcc00c3c0c3333fcc
noncomputable def c3105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcff333fc3ff33cc3f3c0cc0f3c3cf3f3
noncomputable def c3105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3105tl c3105tr
noncomputable def c3105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3105t⟩
theorem c3105tl_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tl.values = true := by
  decide +kernel
theorem c3105tr_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tr.values = true := by
  decide +kernel
theorem c3105t_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3105tl c3105tr (by decide +kernel) c3105tl_closed c3105tr_closed
noncomputable def c3105 : VerifiedNonhalting4 := ⟨c3105M,
  GhostNGram.check_neverHalts c3105M c3105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3105t_closed)⟩
noncomputable def c3106M : Machine 4 := unpackMachine4 14165447377
noncomputable def c3106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff3000cf033f0cccc30f000c30300cc33f0
noncomputable def c3106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3ce300cf030fc8c0e33c4ff100c8f0e
noncomputable def c3106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3106tl c3106tr
noncomputable def c3106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3106t⟩
theorem c3106tl_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106tl.values = true := by
  decide +kernel
theorem c3106tr_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106tr.values = true := by
  decide +kernel
theorem c3106t_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3106tl c3106tr (by decide +kernel) c3106tl_closed c3106tr_closed
noncomputable def c3106 : VerifiedNonhalting4 := ⟨c3106M,
  GhostNGram.check_neverHalts c3106M c3106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3106t_closed)⟩
noncomputable def c3107M : Machine 4 := unpackMachine4 14293447377
noncomputable def c3107tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c80032300cbc032f0030f00c000c0000c3003000f1
noncomputable def c3107tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ff30033c00ff0030c03b300e3c0cbf03200fc83003
noncomputable def c3107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c3107tl c3107tr
noncomputable def c3107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c3107t⟩
theorem c3107tl_closed : every (GhostNGram.checkLocal c3107M c3107S 2) c3107tl.values = true := by
  decide +kernel
theorem c3107tr_closed : every (GhostNGram.checkLocal c3107M c3107S 2) c3107tr.values = true := by
  decide +kernel
theorem c3107t_closed : every (GhostNGram.checkLocal c3107M c3107S 2) c3107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c3107tl c3107tr (by decide +kernel) c3107tl_closed c3107tr_closed
noncomputable def c3107 : VerifiedNonhalting4 := ⟨c3107M,
  GhostNGram.check_neverHalts c3107M c3107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3107t_closed)⟩
noncomputable def c3108M : Machine 4 := unpackMachine4 14357447377
noncomputable def c3108tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0cb30323c0cbc032c00c8c0320c0cb00f13c03000f130030003000033000cf00300032
noncomputable def c3108tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330fffc00c30ffcc00fc0030c00cf003c000f300e0000fc3f2c0fc8c3f20c038c003
noncomputable def c3108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c3108tl c3108tr
noncomputable def c3108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3108t⟩
theorem c3108tl_closed : every (GhostNGram.checkLocal c3108M c3108S 2) c3108tl.values = true := by
  decide +kernel
theorem c3108tr_closed : every (GhostNGram.checkLocal c3108M c3108S 2) c3108tr.values = true := by
  decide +kernel
theorem c3108t_closed : every (GhostNGram.checkLocal c3108M c3108S 2) c3108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c3108tl c3108tr (by decide +kernel) c3108tl_closed c3108tr_closed
noncomputable def c3108 : VerifiedNonhalting4 := ⟨c3108M,
  GhostNGram.check_neverHalts c3108M c3108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3108t_closed)⟩
noncomputable def c3109M : Machine 4 := unpackMachine4 14485447377
noncomputable def c3109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8c0e300c0f100c000cf030032
noncomputable def c3109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3109t⟩
theorem c3109t_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109t.values = true := by
  decide +kernel
noncomputable def c3109 : VerifiedNonhalting4 := ⟨c3109M,
  GhostNGram.check_neverHalts c3109M c3109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3109t_closed)⟩
noncomputable def c3110M : Machine 4 := unpackMachine4 14613447377
noncomputable def c3110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc00e3038c0303c403200c000cf0303f2
noncomputable def c3110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3110t⟩
theorem c3110t_closed : every (GhostNGram.checkLocal c3110M c3110S 1) c3110t.values = true := by
  decide +kernel
noncomputable def c3110 : VerifiedNonhalting4 := ⟨c3110M,
  GhostNGram.check_neverHalts c3110M c3110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3110t_closed)⟩
noncomputable def c3111M : Machine 4 := unpackMachine4 14869447377
noncomputable def c3111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1f3c7fccf0c7f310c33f0c00c000cf033ccc
noncomputable def c3111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc333ccccff3c38cce00c83f23038fce
noncomputable def c3111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3111tl c3111tr
noncomputable def c3111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3111t⟩
theorem c3111tl_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111tl.values = true := by
  decide +kernel
theorem c3111tr_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111tr.values = true := by
  decide +kernel
theorem c3111t_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3111tl c3111tr (by decide +kernel) c3111tl_closed c3111tr_closed
noncomputable def c3111 : VerifiedNonhalting4 := ⟨c3111M,
  GhostNGram.check_neverHalts c3111M c3111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3111t_closed)⟩
noncomputable def c3112M : Machine 4 := unpackMachine4 14933447377
noncomputable def c3112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccfff03800e3038c33f0c80f100c8c0c00c000cf0303f2
noncomputable def c3112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3112t⟩
theorem c3112t_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112t.values = true := by
  decide +kernel
noncomputable def c3112 : VerifiedNonhalting4 := ⟨c3112M,
  GhostNGram.check_neverHalts c3112M c3112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3112t_closed)⟩
noncomputable def c3113M : Machine 4 := unpackMachine4 14997447377
noncomputable def c3113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333ffc0e0038c0e30cc0f100c8c0c00c000cf0303f2
noncomputable def c3113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3113t⟩
theorem c3113t_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113t.values = true := by
  decide +kernel
noncomputable def c3113 : VerifiedNonhalting4 := ⟨c3113M,
  GhostNGram.check_neverHalts c3113M c3113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3113t_closed)⟩
noncomputable def c3114M : Machine 4 := unpackMachine4 15125447377
noncomputable def c3114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc83ccff300f1fc300cc00c000cf033ccc
noncomputable def c3114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33ccff333fcc330fc8c0e3c38f33
noncomputable def c3114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3114tl c3114tr
noncomputable def c3114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3114t⟩
theorem c3114tl_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114tl.values = true := by
  decide +kernel
theorem c3114tr_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114tr.values = true := by
  decide +kernel
theorem c3114t_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3114tl c3114tr (by decide +kernel) c3114tl_closed c3114tr_closed
noncomputable def c3114 : VerifiedNonhalting4 := ⟨c3114M,
  GhostNGram.check_neverHalts c3114M c3114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3114t_closed)⟩
noncomputable def c3115M : Machine 4 := unpackMachine4 15253447377
noncomputable def c3115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3333fc0ce0fc8c0e30cff0c03c400c00c0330f030032
noncomputable def c3115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3115t⟩
theorem c3115t_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115t.values = true := by
  decide +kernel
noncomputable def c3115 : VerifiedNonhalting4 := ⟨c3115M,
  GhostNGram.check_neverHalts c3115M c3115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3115t_closed)⟩
noncomputable def c3116M : Machine 4 := unpackMachine4 15317447377
noncomputable def c3116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fccff0038c0e30cc0f100c8c0c00c000cf0303f2
noncomputable def c3116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3116t⟩
theorem c3116t_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116t.values = true := by
  decide +kernel
noncomputable def c3116 : VerifiedNonhalting4 := ⟨c3116M,
  GhostNGram.check_neverHalts c3116M c3116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3116t_closed)⟩
noncomputable def c3117M : Machine 4 := unpackMachine4 14104655377
noncomputable def c3117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc8c0e03c4030f03000d
noncomputable def c3117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3117t⟩
theorem c3117t_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117t.values = true := by
  decide +kernel
noncomputable def c3117 : VerifiedNonhalting4 := ⟨c3117M,
  GhostNGram.check_neverHalts c3117M c3117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3117t_closed)⟩
noncomputable def c3118M : Machine 4 := unpackMachine4 14104695377
noncomputable def c3118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc8c0e03c4030f03000d
noncomputable def c3118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3118t⟩
theorem c3118t_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118t.values = true := by
  decide +kernel
noncomputable def c3118 : VerifiedNonhalting4 := ⟨c3118M,
  GhostNGram.check_neverHalts c3118M c3118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3118t_closed)⟩
noncomputable def c3119M : Machine 4 := unpackMachine4 14104775377
noncomputable def c3119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff303803d0fc8f0e03c7cccff33c0c00c00f0fc303f1
noncomputable def c3119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3119t⟩
theorem c3119t_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119t.values = true := by
  decide +kernel
noncomputable def c3119 : VerifiedNonhalting4 := ⟨c3119M,
  GhostNGram.check_neverHalts c3119M c3119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3119t_closed)⟩
noncomputable def c3120M : Machine 4 := unpackMachine4 14171847377
noncomputable def c3120tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ccf333c0ccc33f0cc3c33f000c3030ccc300c
noncomputable def c3120tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc803230cbc32f3c4ff1ff300f133c7ff1
noncomputable def c3120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c3120tll c3120tlr
noncomputable def c3120trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f38f0efc383ce303bc0efcc83f2003830e
noncomputable def c3120trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcfc3ff0ccfffc0ccc3300fc033c0fcc3
noncomputable def c3120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c3120trl c3120trr
noncomputable def c3120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3120tl c3120tr
noncomputable def c3120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3120t⟩
theorem c3120tll_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tll.values = true := by
  decide +kernel
theorem c3120tlr_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tlr.values = true := by
  decide +kernel
theorem c3120tl_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c3120tll c3120tlr (by decide +kernel) c3120tll_closed c3120tlr_closed
theorem c3120trl_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120trl.values = true := by
  decide +kernel
theorem c3120trr_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120trr.values = true := by
  decide +kernel
theorem c3120tr_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c3120trl c3120trr (by decide +kernel) c3120trl_closed c3120trr_closed
theorem c3120t_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3120tl c3120tr (by decide +kernel) c3120tl_closed c3120tr_closed
noncomputable def c3120 : VerifiedNonhalting4 := ⟨c3120M,
  GhostNGram.check_neverHalts c3120M c3120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3120t_closed)⟩
noncomputable def c3121M : Machine 4 := unpackMachine4 14299847377
noncomputable def c3121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8c32f0c83f2c3c403200c3c0c03c7032
noncomputable def c3121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff300fc0333fcc0effc800ec03bc0e
noncomputable def c3121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3121tl c3121tr
noncomputable def c3121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3121t⟩
theorem c3121tl_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121tl.values = true := by
  decide +kernel
theorem c3121tr_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121tr.values = true := by
  decide +kernel
theorem c3121t_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3121tl c3121tr (by decide +kernel) c3121tl_closed c3121tr_closed
noncomputable def c3121 : VerifiedNonhalting4 := ⟨c3121M,
  GhostNGram.check_neverHalts c3121M c3121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3121t_closed)⟩
noncomputable def c3122M : Machine 4 := unpackMachine4 14363847377
noncomputable def c3122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8c32f0c83f2c3c403200c3c0c03c7032
noncomputable def c3122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc03f00ccfff038003003b00e303b003
noncomputable def c3122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3122tl c3122tr
noncomputable def c3122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3122t⟩
theorem c3122tl_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122tl.values = true := by
  decide +kernel
theorem c3122tr_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122tr.values = true := by
  decide +kernel
theorem c3122t_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3122tl c3122tr (by decide +kernel) c3122tl_closed c3122tr_closed
noncomputable def c3122 : VerifiedNonhalting4 := ⟨c3122M,
  GhostNGram.check_neverHalts c3122M c3122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3122t_closed)⟩
noncomputable def c3123M : Machine 4 := unpackMachine4 14491847377
noncomputable def c3123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc00e3038c0303c403200c000cf0303f2
noncomputable def c3123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3123t⟩
theorem c3123t_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123t.values = true := by
  decide +kernel
noncomputable def c3123 : VerifiedNonhalting4 := ⟨c3123M,
  GhostNGram.check_neverHalts c3123M c3123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3123t_closed)⟩
noncomputable def c3124M : Machine 4 := unpackMachine4 14619847377
noncomputable def c3124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0038c0e300c03200c3c0c03c43f2
noncomputable def c3124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3124t⟩
theorem c3124t_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124t.values = true := by
  decide +kernel
noncomputable def c3124 : VerifiedNonhalting4 := ⟨c3124M,
  GhostNGram.check_neverHalts c3124M c3124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3124t_closed)⟩
noncomputable def c3125M : Machine 4 := unpackMachine4 14875847377
noncomputable def c3125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff100cbf3103c7cf1f333fcc00c3c0cfc33c31
noncomputable def c3125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc333ccccff3c38cce0038c0e0c38fce
noncomputable def c3125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3125tl c3125tr
noncomputable def c3125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3125t⟩
theorem c3125tl_closed : every (GhostNGram.checkLocal c3125M c3125S 1) c3125tl.values = true := by
  decide +kernel
theorem c3125tr_closed : every (GhostNGram.checkLocal c3125M c3125S 1) c3125tr.values = true := by
  decide +kernel
theorem c3125t_closed : every (GhostNGram.checkLocal c3125M c3125S 1) c3125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3125tl c3125tr (by decide +kernel) c3125tl_closed c3125tr_closed
noncomputable def c3125 : VerifiedNonhalting4 := ⟨c3125M,
  GhostNGram.check_neverHalts c3125M c3125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3125t_closed)⟩
noncomputable def c3126M : Machine 4 := unpackMachine4 14939847377
noncomputable def c3126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccff303bc0e30cfc320fc80f100c3c0c00c800e
noncomputable def c3126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3126t⟩
theorem c3126t_closed : every (GhostNGram.checkLocal c3126M c3126S 1) c3126t.values = true := by
  decide +kernel
noncomputable def c3126 : VerifiedNonhalting4 := ⟨c3126M,
  GhostNGram.check_neverHalts c3126M c3126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3126t_closed)⟩
noncomputable def c3127M : Machine 4 := unpackMachine4 15003847377
noncomputable def c3127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333fcc0ef038c3300c83f200c3c0c03c400e
noncomputable def c3127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3127t⟩
theorem c3127t_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127t.values = true := by
  decide +kernel
noncomputable def c3127 : VerifiedNonhalting4 := ⟨c3127M,
  GhostNGram.check_neverHalts c3127M c3127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3127t_closed)⟩
noncomputable def c3128M : Machine 4 := unpackMachine4 15131847377
noncomputable def c3128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbfcc03c40320333ccc00c3c0cfc303cc
noncomputable def c3128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33ccff333fcc330038c0e3c38f33
noncomputable def c3128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3128tl c3128tr
noncomputable def c3128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3128t⟩
theorem c3128tl_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128tl.values = true := by
  decide +kernel
theorem c3128tr_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128tr.values = true := by
  decide +kernel
theorem c3128t_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3128tl c3128tr (by decide +kernel) c3128tl_closed c3128tr_closed
noncomputable def c3128 : VerifiedNonhalting4 := ⟨c3128M,
  GhostNGram.check_neverHalts c3128M c3128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3128t_closed)⟩
noncomputable def c3129M : Machine 4 := unpackMachine4 15259847377
noncomputable def c3129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x380320cc83f2f333fcc00c3c0cfc300f1
noncomputable def c3129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33ccff333fcc333c380ce0f38f33
noncomputable def c3129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3129tl c3129tr
noncomputable def c3129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3129t⟩
theorem c3129tl_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129tl.values = true := by
  decide +kernel
theorem c3129tr_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129tr.values = true := by
  decide +kernel
theorem c3129t_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3129tl c3129tr (by decide +kernel) c3129tl_closed c3129tr_closed
noncomputable def c3129 : VerifiedNonhalting4 := ⟨c3129M,
  GhostNGram.check_neverHalts c3129M c3129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3129t_closed)⟩
noncomputable def c3130M : Machine 4 := unpackMachine4 15323847377
noncomputable def c3130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff33fc00e3038c3303c403200c0c0cf0303f2
noncomputable def c3130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3130t⟩
theorem c3130t_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130t.values = true := by
  decide +kernel
noncomputable def c3130 : VerifiedNonhalting4 := ⟨c3130M,
  GhostNGram.check_neverHalts c3130M c3130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3130t_closed)⟩
noncomputable def c3131M : Machine 4 := unpackMachine4 14111063377
noncomputable def c3131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf3340cd003700dc33403103c7c3000c0c30f0330f1
noncomputable def c3131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3f00ff03ff0ffff2303b3f2c3c83f23fcbc0e
noncomputable def c3131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3131tl c3131tr
noncomputable def c3131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3131t⟩
theorem c3131tl_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131tl.values = true := by
  decide +kernel
theorem c3131tr_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131tr.values = true := by
  decide +kernel
theorem c3131t_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3131tl c3131tr (by decide +kernel) c3131tl_closed c3131tr_closed
noncomputable def c3131 : VerifiedNonhalting4 := ⟨c3131M,
  GhostNGram.check_neverHalts c3131M c3131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3131t_closed)⟩
noncomputable def c3132M : Machine 4 := unpackMachine4 14111079377
noncomputable def c3132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8c0e00fc0f100c0c30f0300cd
noncomputable def c3132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3132t⟩
theorem c3132t_closed : every (GhostNGram.checkLocal c3132M c3132S 1) c3132t.values = true := by
  decide +kernel
noncomputable def c3132 : VerifiedNonhalting4 := ⟨c3132M,
  GhostNGram.check_neverHalts c3132M c3132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3132t_closed)⟩
noncomputable def c3133M : Machine 4 := unpackMachine4 14111095377
noncomputable def c3133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff03343f2303bc0cfc3033000c0c303cc00f1
noncomputable def c3133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3133t⟩
theorem c3133t_closed : every (GhostNGram.checkLocal c3133M c3133S 1) c3133t.values = true := by
  decide +kernel
noncomputable def c3133 : VerifiedNonhalting4 := ⟨c3133M,
  GhostNGram.check_neverHalts c3133M c3133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3133t_closed)⟩
noncomputable def c3134M : Machine 4 := unpackMachine4 14111103377
noncomputable def c3134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x310cc7cccf033f0cff33f30f3c3c3000c0c303cc3ff0
noncomputable def c3134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcc3f3c3803f3cfc0f20fc8ccd0c340cd3f34c0e
noncomputable def c3134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3134tl c3134tr
noncomputable def c3134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3134t⟩
theorem c3134tl_closed : every (GhostNGram.checkLocal c3134M c3134S 1) c3134tl.values = true := by
  decide +kernel
theorem c3134tr_closed : every (GhostNGram.checkLocal c3134M c3134S 1) c3134tr.values = true := by
  decide +kernel
theorem c3134t_closed : every (GhostNGram.checkLocal c3134M c3134S 1) c3134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3134tl c3134tr (by decide +kernel) c3134tl_closed c3134tr_closed
noncomputable def c3134 : VerifiedNonhalting4 := ⟨c3134M,
  GhostNGram.check_neverHalts c3134M c3134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3134t_closed)⟩
noncomputable def c3135M : Machine 4 := unpackMachine4 14111143377
noncomputable def c3135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fd03f4c3df0f4cfdf0c7cf0f033c3000c0c3033c00f1
noncomputable def c3135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3f33fc33f30ffc3f3cfcccef338c0efff43f2f03803f
noncomputable def c3135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3135tl c3135tr
noncomputable def c3135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3135t⟩
theorem c3135tl_closed : every (GhostNGram.checkLocal c3135M c3135S 1) c3135tl.values = true := by
  decide +kernel
theorem c3135tr_closed : every (GhostNGram.checkLocal c3135M c3135S 1) c3135tr.values = true := by
  decide +kernel
theorem c3135t_closed : every (GhostNGram.checkLocal c3135M c3135S 1) c3135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3135tl c3135tr (by decide +kernel) c3135tl_closed c3135tr_closed
noncomputable def c3135 : VerifiedNonhalting4 := ⟨c3135M,
  GhostNGram.check_neverHalts c3135M c3135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3135t_closed)⟩
noncomputable def c3136M : Machine 4 := unpackMachine4 14111151377
noncomputable def c3136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8c0e00fc0f100c0c30f0300fd
noncomputable def c3136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3136t⟩
theorem c3136t_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136t.values = true := by
  decide +kernel
noncomputable def c3136 : VerifiedNonhalting4 := ⟨c3136M,
  GhostNGram.check_neverHalts c3136M c3136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3136t_closed)⟩
noncomputable def c3137M : Machine 4 := unpackMachine4 14111159377
noncomputable def c3137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff30ffc3ff0383f2303803f33f40f103f7c3000c0c30f033cfd
noncomputable def c3137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3137t⟩
theorem c3137t_closed : every (GhostNGram.checkLocal c3137M c3137S 1) c3137t.values = true := by
  decide +kernel
noncomputable def c3137 : VerifiedNonhalting4 := ⟨c3137M,
  GhostNGram.check_neverHalts c3137M c3137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3137t_closed)⟩
noncomputable def c3138M : Machine 4 := unpackMachine4 14111175377
noncomputable def c3138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff33f0cf3303f000c0c303cc3c0c
noncomputable def c3138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc03f33fcc0e0fc40fd0fc8f0e
noncomputable def c3138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3138tl c3138tr
noncomputable def c3138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3138t⟩
theorem c3138tl_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138tl.values = true := by
  decide +kernel
theorem c3138tr_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138tr.values = true := by
  decide +kernel
theorem c3138t_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3138tl c3138tr (by decide +kernel) c3138tl_closed c3138tr_closed
noncomputable def c3138 : VerifiedNonhalting4 := ⟨c3138M,
  GhostNGram.check_neverHalts c3138M c3138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3138t_closed)⟩
noncomputable def c3139M : Machine 4 := unpackMachine4 14111183377
noncomputable def c3139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc03f33fcc0e03f43f23c380f1f333fccf03003030c0f30fc303f1
noncomputable def c3139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3139t⟩
theorem c3139t_closed : every (GhostNGram.checkLocal c3139M c3139S 1) c3139t.values = true := by
  decide +kernel
noncomputable def c3139 : VerifiedNonhalting4 := ⟨c3139M,
  GhostNGram.check_neverHalts c3139M c3139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3139t_closed)⟩
noncomputable def c3140M : Machine 4 := unpackMachine4 14111191377
noncomputable def c3140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8c0e00fc0f100c0c30f0300fd
noncomputable def c3140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3140t⟩
theorem c3140t_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140t.values = true := by
  decide +kernel
noncomputable def c3140 : VerifiedNonhalting4 := ⟨c3140M,
  GhostNGram.check_neverHalts c3140M c3140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3140t_closed)⟩
noncomputable def c3141M : Machine 4 := unpackMachine4 14120711377
noncomputable def c3141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8c3e33f80f100c3c0cf0c7c0d
noncomputable def c3141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3141t⟩
theorem c3141t_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141t.values = true := by
  decide +kernel
noncomputable def c3141 : VerifiedNonhalting4 := ⟨c3141M,
  GhostNGram.check_neverHalts c3141M c3141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3141t_closed)⟩
noncomputable def c3142M : Machine 4 := unpackMachine4 14120799377
noncomputable def c3142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8c3e33f80f100c3c0cf0c7c3d
noncomputable def c3142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3142t⟩
theorem c3142t_closed : every (GhostNGram.checkLocal c3142M c3142S 1) c3142t.values = true := by
  decide +kernel
noncomputable def c3142 : VerifiedNonhalting4 := ⟨c3142M,
  GhostNGram.check_neverHalts c3142M c3142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3142t_closed)⟩
noncomputable def c3143M : Machine 4 := unpackMachine4 14187847377
noncomputable def c3143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbcf1f0c80f100c3030f030cf1
noncomputable def c3143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffffef00c3fef0f8cfef3f8ffe
noncomputable def c3143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3143tl c3143tr
noncomputable def c3143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3143t⟩
theorem c3143tl_closed : every (GhostNGram.checkLocal c3143M c3143S 1) c3143tl.values = true := by
  decide +kernel
theorem c3143tr_closed : every (GhostNGram.checkLocal c3143M c3143S 1) c3143tr.values = true := by
  decide +kernel
theorem c3143t_closed : every (GhostNGram.checkLocal c3143M c3143S 1) c3143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3143tl c3143tr (by decide +kernel) c3143tl_closed c3143tr_closed
noncomputable def c3143 : VerifiedNonhalting4 := ⟨c3143M,
  GhostNGram.check_neverHalts c3143M c3143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3143t_closed)⟩
noncomputable def c3144M : Machine 4 := unpackMachine4 14315847377
noncomputable def c3144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc0333ffc3effc8c3e300f3f2f0c83f2c3c4030f0300f1c0c8ff2
noncomputable def c3144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3144t⟩
theorem c3144t_closed : every (GhostNGram.checkLocal c3144M c3144S 1) c3144t.values = true := by
  decide +kernel
noncomputable def c3144 : VerifiedNonhalting4 := ⟨c3144M,
  GhostNGram.check_neverHalts c3144M c3144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3144t_closed)⟩
noncomputable def c3145M : Machine 4 := unpackMachine4 14379847377
noncomputable def c3145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc0333fc00330fbc3ec00cff20fcb3f2c3c4030f0300f1f0cbff2
noncomputable def c3145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3145t⟩
theorem c3145t_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145t.values = true := by
  decide +kernel
noncomputable def c3145 : VerifiedNonhalting4 := ⟨c3145M,
  GhostNGram.check_neverHalts c3145M c3145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3145t_closed)⟩
noncomputable def c3146M : Machine 4 := unpackMachine4 14507847377
noncomputable def c3146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00ccff00f8c3ef0f8c32f0cbc0c00c0c0c03c43f2
noncomputable def c3146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3146t⟩
theorem c3146t_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146t.values = true := by
  decide +kernel
noncomputable def c3146 : VerifiedNonhalting4 := ⟨c3146M,
  GhostNGram.check_neverHalts c3146M c3146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3146t_closed)⟩
noncomputable def c3147M : Machine 4 := unpackMachine4 14635847377
noncomputable def c3147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30fbc3ef00fc3200c3c0c03c43f2
noncomputable def c3147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3147t⟩
theorem c3147t_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147t.values = true := by
  decide +kernel
noncomputable def c3147 : VerifiedNonhalting4 := ⟨c3147M,
  GhostNGram.check_neverHalts c3147M c3147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3147t_closed)⟩
noncomputable def c3148M : Machine 4 := unpackMachine4 14891847377
noncomputable def c3148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccfff0f8cfef3fbc320fcbc3100c3c0c03c4c3e
noncomputable def c3148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3148t⟩
theorem c3148t_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148t.values = true := by
  decide +kernel
noncomputable def c3148 : VerifiedNonhalting4 := ⟨c3148M,
  GhostNGram.check_neverHalts c3148M c3148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3148t_closed)⟩
noncomputable def c3149M : Machine 4 := unpackMachine4 14955847377
noncomputable def c3149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30fbc3ef0cfc3200c3c0c03c43f2
noncomputable def c3149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3149t⟩
theorem c3149t_closed : every (GhostNGram.checkLocal c3149M c3149S 1) c3149t.values = true := by
  decide +kernel
noncomputable def c3149 : VerifiedNonhalting4 := ⟨c3149M,
  GhostNGram.check_neverHalts c3149M c3149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3149t_closed)⟩
noncomputable def c3150M : Machine 4 := unpackMachine4 15019847377
noncomputable def c3150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30fbc3ef0cfc3200c3c0c03c43f2
noncomputable def c3150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3150t⟩
theorem c3150t_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150t.values = true := by
  decide +kernel
noncomputable def c3150 : VerifiedNonhalting4 := ⟨c3150M,
  GhostNGram.check_neverHalts c3150M c3150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3150t_closed)⟩
noncomputable def c3151M : Machine 4 := unpackMachine4 15275847377
noncomputable def c3151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333ffc3e33fbcfef0c83f200c3c0c03c4c3e
noncomputable def c3151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3151t⟩
theorem c3151t_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151t.values = true := by
  decide +kernel
noncomputable def c3151 : VerifiedNonhalting4 := ⟨c3151M,
  GhostNGram.check_neverHalts c3151M c3151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3151t_closed)⟩
noncomputable def c3152M : Machine 4 := unpackMachine4 15339847377
noncomputable def c3152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3ef0cccfff0c83f200c3c0c03c4c3e
noncomputable def c3152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3152t⟩
theorem c3152t_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152t.values = true := by
  decide +kernel
noncomputable def c3152 : VerifiedNonhalting4 := ⟨c3152M,
  GhostNGram.check_neverHalts c3152M c3152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3152t_closed)⟩
noncomputable def c3153M : Machine 4 := unpackMachine4 14191047377
noncomputable def c3153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff00ccff3ffbc3e0ffbffe0fc8cf1f3c7c0c00c303003c4c3e
noncomputable def c3153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3153t⟩
theorem c3153t_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153t.values = true := by
  decide +kernel
noncomputable def c3153 : VerifiedNonhalting4 := ⟨c3153M,
  GhostNGram.check_neverHalts c3153M c3153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3153t_closed)⟩
noncomputable def c3154M : Machine 4 := unpackMachine4 14319047377
noncomputable def c3154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff00ccfff0fbff230f8c03cfcb0320fc80f100c3c0cc3c4ff2
noncomputable def c3154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3154t⟩
theorem c3154t_closed : every (GhostNGram.checkLocal c3154M c3154S 1) c3154t.values = true := by
  decide +kernel
noncomputable def c3154 : VerifiedNonhalting4 := ⟨c3154M,
  GhostNGram.check_neverHalts c3154M c3154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3154t_closed)⟩
noncomputable def c3155M : Machine 4 := unpackMachine4 14383047377
noncomputable def c3155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff00ccff000cc3ef0fb0033fc83f2cfc80f100c3c0cc3c7ff2
noncomputable def c3155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3155t⟩
theorem c3155t_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155t.values = true := by
  decide +kernel
noncomputable def c3155 : VerifiedNonhalting4 := ⟨c3155M,
  GhostNGram.check_neverHalts c3155M c3155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3155t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
