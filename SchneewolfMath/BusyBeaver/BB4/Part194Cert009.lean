import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c744M : Machine 4 := unpackMachine4 5077159217
noncomputable def c744tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x730a1c00000050145130a00025c7d61944c28000971f5829930a00025c7d6001cc28000971f580000000000000c0000000147cf503000001cc0001547ca0744c28000971f58
noncomputable def c744tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x1145130025c7e1290001cc00971f84a401d130025c7e1291d144c00971f84a400001df3d40cc150000007cf5031405930a64000000c150000070000033055130a64000001a25
noncomputable def c744tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 50433) c744tlll c744tllr
noncomputable def c744tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x1945144025c7cc8500745100971f3214745144025c7cc8545145100971f3214730a6401547cc3d29944c00971f84a4c29930025c7e12900000700551f3cc4000744025c7cc85
noncomputable def c744tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x1d125c7e144c8000000551f3d41e00000725c7e144c8000000f5031470230a65100971f321401cc280000007020000000000c51c0801cc2800001541e
noncomputable def c744tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 749027178771369093) c744tlrl c744tlrr
noncomputable def c744tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1820882515696017705) c744tll c744tlr
noncomputable def c744trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x730a58000025c4e1cc29925c7e144c9130a64971f8513264c29925c7e144c8a65144971f851321d145125c7e144c9145144971f8513265145125c7e144c8c29944971f85132
noncomputable def c744trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x30a65a000000240d944c2800002597230a64c000000240c744c2800002597264c2960000097138a64c2800001595200730a1547cf6549144c28000025972
noncomputable def c744trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1238671866701438030) c744trll c744trlr
noncomputable def c744trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0xa64c2800094d6671d130a000253599d144c2800094d66765130a000253599d930a640000253330001cc51f3d4283c730a6400002533344c2990000094ccc01cc2800094d667
noncomputable def c744trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x29944c00025c29fd145130000970a7f65144c00025c29fc01d130000970a7f44c2990000094dad930a6400002536b30a64c00015429fc745130000970a7f
noncomputable def c744trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 518096750955877227) c744trrl c744trrr
noncomputable def c744tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 126443837196815) c744trl c744trr
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8185080001876274) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 6 0x971f00551f00025c51f3d40001541547cf0000090000057cf503000003000000), (unpackWindows 24 4 6 0x64c29944c2991cc29930a6512994516514514514511d14510074510001d130a64c29944c65144c45144c1d144c00744c0001cc29930a65130a45130a1d130a00730a000007000000), c744t⟩
theorem c744tlll_closed : every (GhostNGram.checkLocal c744M c744S 3) c744tlll.values = true := by
  decide +kernel
theorem c744tllr_closed : every (GhostNGram.checkLocal c744M c744S 3) c744tllr.values = true := by
  decide +kernel
theorem c744tll_closed : every (GhostNGram.checkLocal c744M c744S 3) c744tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 50433) c744tlll c744tllr (by decide +kernel) c744tlll_closed c744tllr_closed
theorem c744tlrl_closed : every (GhostNGram.checkLocal c744M c744S 3) c744tlrl.values = true := by
  decide +kernel
theorem c744tlrr_closed : every (GhostNGram.checkLocal c744M c744S 3) c744tlrr.values = true := by
  decide +kernel
theorem c744tlr_closed : every (GhostNGram.checkLocal c744M c744S 3) c744tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 749027178771369093) c744tlrl c744tlrr (by decide +kernel) c744tlrl_closed c744tlrr_closed
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 3) c744tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1820882515696017705) c744tll c744tlr (by decide +kernel) c744tll_closed c744tlr_closed
theorem c744trll_closed : every (GhostNGram.checkLocal c744M c744S 3) c744trll.values = true := by
  decide +kernel
theorem c744trlr_closed : every (GhostNGram.checkLocal c744M c744S 3) c744trlr.values = true := by
  decide +kernel
theorem c744trl_closed : every (GhostNGram.checkLocal c744M c744S 3) c744trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1238671866701438030) c744trll c744trlr (by decide +kernel) c744trll_closed c744trlr_closed
theorem c744trrl_closed : every (GhostNGram.checkLocal c744M c744S 3) c744trrl.values = true := by
  decide +kernel
theorem c744trrr_closed : every (GhostNGram.checkLocal c744M c744S 3) c744trrr.values = true := by
  decide +kernel
theorem c744trr_closed : every (GhostNGram.checkLocal c744M c744S 3) c744trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 518096750955877227) c744trrl c744trrr (by decide +kernel) c744trrl_closed c744trrr_closed
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 3) c744tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 126443837196815) c744trl c744trr (by decide +kernel) c744trl_closed c744trr_closed
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 3) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8185080001876274) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 3867559217
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xea4000038200000194e08003ba318b9000f17462e400396318b9000f18c62e4ea980058b9000f18ba2e40000003281000000006014838000281000e000d45407680b18b9
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1d402c5d38075000040f01d402ba688003962e6aa000e58c5cd800045d171e0000e8c5c78ea4000571e0000e8b8e08000462e382000118b9c78000463171e
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73196418) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4631746258c62e880b18c5c00140018000), (unpackWindows 4 3 5 0x1d475200038000), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 2) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73196418) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 3934759217
noncomputable def c746tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f10fc33f000c00f0c3c0c31
noncomputable def c746tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80f2c3c83f23f37fcd3034ccdf334032
noncomputable def c746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c746tll c746tlr
noncomputable def c746trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cfceff38003c3383ceffc800e033b3ce
noncomputable def c746trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3cf0ffc3f0cfc03c30fcc0cf03fc0f30f
noncomputable def c746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c746trl c746trr
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c746t⟩
theorem c746tll_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tll.values = true := by
  decide +kernel
theorem c746tlr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tlr.values = true := by
  decide +kernel
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c746tll c746tlr (by decide +kernel) c746tll_closed c746tlr_closed
theorem c746trl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746trl.values = true := by
  decide +kernel
theorem c746trr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746trr.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c746trl c746trr (by decide +kernel) c746trl_closed c746trr_closed
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 4254759217
noncomputable def c747tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x42cd71d522a001670400042cd281000e000d454003c2cd51500013859ae148380002810000000060000396166a8000f3859aa00000003281
noncomputable def c747tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3a900016078ea4000038200000194e0800059a5382722a59ce70548ace739c1522a02ce705c8a80b39c1522a59ce705c8ace739c1
noncomputable def c747tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1961323682241) c747tll c747tlr
noncomputable def c747trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3a9139c2b680e400b0ada3a9059c2b680e41670ada3a9139ce1580e44e73856039002ce158ea41673856039059ce158ea400b0ada
noncomputable def c747trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d38590dc0751616437001c58590dc0754e16437001c59c2c8c0754e70b2301d4000103c07500b0b2301d459c2c8c0074e70b23
noncomputable def c747tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61285534426) c747trl c747trr
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1006096824406) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9c2c585a7399673016739c0b3800b0859a00140018000), (unpackWindows 6 3 5 0x700ea039075200038000), c747t⟩
theorem c747tll_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tll.values = true := by
  decide +kernel
theorem c747tlr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tlr.values = true := by
  decide +kernel
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1961323682241) c747tll c747tlr (by decide +kernel) c747tll_closed c747tlr_closed
theorem c747trl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747trl.values = true := by
  decide +kernel
theorem c747trr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747trr.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61285534426) c747trl c747trr (by decide +kernel) c747trl_closed c747trr_closed
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 2) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1006096824406) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 4574759217
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc8fcdff343cd3337ccdcf340cd03c70f1f3c003030c0cf030c70cd
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f00f033ff33ccccf33003f033c338033003b3f23fcbff20338333
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 4894759217
noncomputable def c749tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x12ab4a0548380002810000000ca0400042556b80000000060000396156a8000f2955aa00004a556b8
noncomputable def c749tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x39002c255800055a53823a900016078ea40000382000f2ab545400042ad71d00012ab5c740000065382
noncomputable def c749tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939537685) c749tll c749tlr
noncomputable def c749trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1c584aa8c075000040f01d402c2a8cea44a529560390584a558ea442529560391094a5580e44a52956
noncomputable def c749trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d29550dc007425543701d529550dc0071615437001d094aa8c0754a52aa3001d294aa8c0754255437
noncomputable def c749tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31476492963) c749trl c749trr
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1006119233878) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1295612a961594a50948b0900b0955a00140018000), (unpackWindows 5 3 5 0xe01d475200038000), c749t⟩
theorem c749tll_closed : every (GhostNGram.checkLocal c749M c749S 2) c749tll.values = true := by
  decide +kernel
theorem c749tlr_closed : every (GhostNGram.checkLocal c749M c749S 2) c749tlr.values = true := by
  decide +kernel
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 2) c749tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939537685) c749tll c749tlr (by decide +kernel) c749tll_closed c749tlr_closed
theorem c749trl_closed : every (GhostNGram.checkLocal c749M c749S 2) c749trl.values = true := by
  decide +kernel
theorem c749trr_closed : every (GhostNGram.checkLocal c749M c749S 2) c749trr.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 2) c749tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31476492963) c749trl c749trr (by decide +kernel) c749trl_closed c749trr_closed
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 2) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1006119233878) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 3877159237
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4ccd03c70f133c4cccf33300c00c30303030c31
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb00f0ffb3fe3ffbff203fb3f200c83f23fcb0fe
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 3877159277
noncomputable def c751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c0fec3f8ff20fcb3f2ffc80323337ccd03c40303030c31c3c7032
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c751t⟩
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  decide +kernel
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 3877159337
noncomputable def c752tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c3cc30fc0c00c30c30c03030cc0c0c030000c30030f00c0f030
noncomputable def c752tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00cfc033c00c0c033300c00033000ccf0c0fc30ff0c0c00c
noncomputable def c752tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15408) c752tlll c752tllr
noncomputable def c752tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30cf0c33fc0c00c33030c0f0333c0cc3030cc0cf3030fc0c
noncomputable def c752tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3331003c7f0cc0c0c43c310c33330ccccc30f30cfcc30f0cc
noncomputable def c752tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c752tlrl c752tlrr
noncomputable def c752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3084) c752tll c752tlr
noncomputable def c752trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33730cdc0334c0cdf0334f0f1fc3c430f1303c7c0f1cc3c400cd
noncomputable def c752trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f2f0fcb033200fcb03f2030cb0c32fc3340032c00c80332
noncomputable def c752trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c752trll c752trlr
noncomputable def c752trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fef0ffb0cfe00ffb03fe003fb00feccfc8f3f2fcfc80cfe
noncomputable def c752trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0ff303fc00f0303f0c0f0003f000fccff8f3fefcff8c00f
noncomputable def c752trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c752trrl c752trrr
noncomputable def c752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c752trl c752trr
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c752t⟩
theorem c752tlll_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tlll.values = true := by
  decide +kernel
theorem c752tllr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tllr.values = true := by
  decide +kernel
theorem c752tll_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15408) c752tlll c752tllr (by decide +kernel) c752tlll_closed c752tllr_closed
theorem c752tlrl_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tlrl.values = true := by
  decide +kernel
theorem c752tlrr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tlrr.values = true := by
  decide +kernel
theorem c752tlr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c752tlrl c752tlrr (by decide +kernel) c752tlrl_closed c752tlrr_closed
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3084) c752tll c752tlr (by decide +kernel) c752tll_closed c752tlr_closed
theorem c752trll_closed : every (GhostNGram.checkLocal c752M c752S 2) c752trll.values = true := by
  decide +kernel
theorem c752trlr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752trlr.values = true := by
  decide +kernel
theorem c752trl_closed : every (GhostNGram.checkLocal c752M c752S 2) c752trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c752trll c752trlr (by decide +kernel) c752trll_closed c752trlr_closed
theorem c752trrl_closed : every (GhostNGram.checkLocal c752M c752S 2) c752trrl.values = true := by
  decide +kernel
theorem c752trrr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752trrr.values = true := by
  decide +kernel
theorem c752trr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c752trrl c752trrr (by decide +kernel) c752trrl_closed c752trrr_closed
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c752trl c752trr (by decide +kernel) c752trl_closed c752trr_closed
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 2) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 3877159377
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd30c40f100c0c3030330f1
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c0fec3f800fffc803e0fcb3f23fcb03e
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 3877159397
noncomputable def c754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03f0fe003fff2cfc8ff203f80323337ccd03c40303030c31c3c43f2
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c754t⟩
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  decide +kernel
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 3877159437
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c0fec3f8ff20fcb3f2ffcbccdc3c4ccd30c4030f0c0c3c03c4032
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 3877159457
noncomputable def c756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334c3100c0c3cf0f3c31
noncomputable def c756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc3f8cfef3fbff20fcb3f23fc80fe
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c756t⟩
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  decide +kernel
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 3877159477
noncomputable def c757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0f13337ccd30c7c3100c0c3cf0f00f1
noncomputable def c757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc3f8cfef3fbff20fcb3f23fc80fe
noncomputable def c757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c757tl c757tr
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c757t⟩
theorem c757tl_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tl.values = true := by
  decide +kernel
theorem c757tr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tr.values = true := by
  decide +kernel
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c757tl c757tr (by decide +kernel) c757tl_closed c757tr_closed
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 3877159537
noncomputable def c758tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fc03f30fc33f0ff0ffc03f000c0c30cfc0c3c
noncomputable def c758tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3373f13fc7ff103c70f13ff3ffc30c43f1
noncomputable def c758tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c758tll c758tlr
noncomputable def c758trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff200f83f2cfc8ff23f37fcdf3343cdcf34032
noncomputable def c758trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00f033f0cf3ffbffec3f83fecff800f
noncomputable def c758tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c758trl c758trr
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c758t⟩
theorem c758tll_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tll.values = true := by
  decide +kernel
theorem c758tlr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tlr.values = true := by
  decide +kernel
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c758tll c758tlr (by decide +kernel) c758tll_closed c758tlr_closed
theorem c758trl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758trl.values = true := by
  decide +kernel
theorem c758trr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758trr.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c758trl c758trr (by decide +kernel) c758trl_closed c758trr_closed
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 3877159557
noncomputable def c759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33340f100c0c3c30c70f1
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f0fe003fff20fcb3f23fc80fe
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c759t⟩
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tl.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 3877159577
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f03fb0fe3fc83f2cfcbff2f3370f13334c3100c0c3c03c4032
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 3877159597
noncomputable def c761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd00c80cdc334ccd30c40f100c0c3030f30f1
noncomputable def c761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33c00fc03c0cf00f80fecfc8ff2ffcb0fe
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c761t⟩
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tl.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tr.values = true := by
  decide +kernel
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 3944359217
noncomputable def c762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03f0fec00fff2cfc8ff203f80323337ccdc3c403030c40f130343f2
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c762t⟩
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  decide +kernel
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 4584359217
noncomputable def c763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd03c70f100c0c3030c4c0d
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc3fb033003fff20fcb3f23fc80fe
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c763t⟩
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 3883559217
noncomputable def c764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbccd00cbc3203c70f100c0c31f0c4ccd
noncomputable def c764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc3f8cfef3fbc3e3fcbff230f80fe
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c764t⟩
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tl.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tr.values = true := by
  decide +kernel
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 3886759217
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fec03fff2cfc8ff203fb032f334032c3c403030c40f133343f2
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 3893159217
noncomputable def c766tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe57cdaa400035e3281000e000d454003b5e351501d536c66814838000281000000006000004daf18001d402be6800000003281
noncomputable def c766tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d536bd03cea43e6d8be3a9119b62f8075000040f3a900015e780003e6d79e3a900000e0800000653820000f194e08000466d79e
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996357801) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd8ccaf9cdb19b5e02be336be6d000ad78c0018000), (unpackWindows 4 3 5 0x1d475200038000), c766t⟩
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tl.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tr.values = true := by
  decide +kernel
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 2) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996357801) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 3896359217
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x323f37fcd0f34ccdf3373cd3fc43f1cfc40f100c0c31c3c7ff1
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfc03cffefff80cf0ff80fec3fbff2cfc8ff200fb3fe
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 3899559217
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fb00fffcb3f23fc80fe00c8ccdf3340f100c0c31c3c43f2
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 4286759217
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x44113c3e174ea4000038200013c3e07608b8005a4d04113c3e1768c380002810000000ca0608b96787d00000000060000396787a8520e0000a040038003515
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8167843f822059e10fd17a000061701d402cf08d17a00b3c33041002cef8910400b3be200000194e08ea4000599ebd180016678075000040f
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3248605889410) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1678016600140018000), (unpackWindows 11 3 5 0x1045d17a411000217a300752208041075200038000), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 2) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3248605889410) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 4926759217
noncomputable def c770tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x13ab4a0548380002810000000ca0400046756b80000000060000396356a8000f39d5aa00004e756b8
noncomputable def c770tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x39002c675800055a53823a900016278ea40000382000f3ab545400046ad71d00013ab5c740000065382
noncomputable def c770tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939537685) c770tll c770tlr
noncomputable def c770trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1c58cea8c075000040f01d402c6a8cea44e739d6039058ce758ea446739d6039119ce7580e44e739d6
noncomputable def c770trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d39d50dc007467543701d539d50dc0071635437001d19cea8c0754e73aa3001d39cea8c0754675437
noncomputable def c770tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31480822435) c770trl c770trr
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1006119369174) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x139d633a96359ce719ccb1980b19d5a00140018000), (unpackWindows 5 3 5 0xe01d475200038000), c770t⟩
theorem c770tll_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tll.values = true := by
  decide +kernel
theorem c770tlr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tlr.values = true := by
  decide +kernel
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939537685) c770tll c770tlr (by decide +kernel) c770tll_closed c770tlr_closed
theorem c770trl_closed : every (GhostNGram.checkLocal c770M c770S 2) c770trl.values = true := by
  decide +kernel
theorem c770trr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770trr.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31480822435) c770trl c770trr (by decide +kernel) c770trl_closed c770trr_closed
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 2) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1006119369174) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 5185959217
noncomputable def c771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f3f23fcbff23337ccd00c00f1c3c43f2
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c771t⟩
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  decide +kernel
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 5333159217
noncomputable def c772tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3281000e000d8562c500b2bd0520e0000a0554380002813b14003af422c5000ebd000000000600ec500b2ba08b1402cae80ec500b2bd0
noncomputable def c772tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c62595d994f1881d76658c62075d99407896576653c58595f2a63161657ca93c58075f2a631601d7ca901d8595f2a407881d7665
noncomputable def c772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31677316265) c772tll c772tlr
noncomputable def c772trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2318baf98b2000f2be62c8003baf98b201e2ebe62c8f18baf98b262a80001c598a4000591e62900000e098aa000038200000194e098aa000591e
noncomputable def c772trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8c5802c957cf16000e55f8c58003957cf1600b255f01d8000143e2c50000a3b3c632be62ca318caf98b23b14000100e2c50005a4b
noncomputable def c772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32425089202) c772trl c772trr
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411781781093) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x595c0eb80b2001c00140018000), (unpackWindows 12 3 5 0x62a918c4f1880f18c5878b0076458a3b14c5200038000), c772t⟩
theorem c772tll_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tll.values = true := by
  decide +kernel
theorem c772tlr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tlr.values = true := by
  decide +kernel
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31677316265) c772tll c772tlr (by decide +kernel) c772tll_closed c772tlr_closed
theorem c772trl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772trl.values = true := by
  decide +kernel
theorem c772trr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772trr.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32425089202) c772trl c772trr (by decide +kernel) c772trl_closed c772trr_closed
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 2) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411781781093) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 5365159217
noncomputable def c773tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x761677ca93c5859df2a5c8380002810000000ca040038003615db1402cee8154700b3ba000000000600ec500b3ba08b1402cee814838000281
noncomputable def c773tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18a40000382a3900000e0b718967766556e259dd9958ad967766501e259dd994f189677665dc5859df2a55b61677ca962a859df2e63189677665
noncomputable def c773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411110825129) c773tll c773tlr
noncomputable def c773trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xec54ef9dd28b153be774b718cef98b256e33be62c98adcef98b201e33be62c8f18cef98b26290001667a8e4000599e000f3be62ca318cef98b2
noncomputable def c773trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x56d802cd57cf1600b355f8c5802cd57f71600b355f62a80001c5e2c50005a4f3b14000100d547000040301d8000143f6c50005a4f
noncomputable def c773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3763816340946) c773trl c773trr
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1677016600140018000), (unpackWindows 20 3 5 0x62b6c5515b8ee318c6278c4078aa8e56d9b8b23161e2c01d9b62a2c51d8aa390c5200038000), c773t⟩
theorem c773tll_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tll.values = true := by
  decide +kernel
theorem c773tlr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tlr.values = true := by
  decide +kernel
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411110825129) c773tll c773tlr (by decide +kernel) c773tll_closed c773tlr_closed
theorem c773trl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773trl.values = true := by
  decide +kernel
theorem c773trr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773trr.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3763816340946) c773trl c773trr (by decide +kernel) c773trl_closed c773trr_closed
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 2) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 5525159217
noncomputable def c774t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c3f03c33003c03ce0f33403f2c000c3cf10c3c40cf133cc00030300c00f30003c430cd
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c774t⟩
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 2) c774t.values = true := by
  decide +kernel
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 5534759217
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc0fc3c0cc00fc300c03cec000c0f030c33400f10c3c40c30000c0c030330c003f2
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 2) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 5557159217
noncomputable def c776tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x551c005b2a15476633ca85758005b2a00766633ca800000000600000663318001d800232a15d66633ca8
noncomputable def c776tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x62ba0b662c58aec6798b172bb19e62c400381198b10001198ca040038003615000f198d854003c6798b1
noncomputable def c776tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c776tlll c776tllr
noncomputable def c776tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3b156cefb4bac54f3bed2a3953cefb480004f3199e00013194e08000233199e3b153cefb49cae82d966d72bb19e59b58ae82d966d72a80b676e58aa4679db972a919e76e58aa02d9db962bb19e59b40000065382
noncomputable def c776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970990323889) c776tll c776tlr
noncomputable def c776trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x62a80b65d1d8aa467974772a919e5d1d8aa011974701d998cd43e8e50000b2372a80465d1cec50000403eb156cc67da8e55b319f6a3953cc67da8e55b3bed23b153cc67dbac54f319f63b156cc67d8076000050f
noncomputable def c776trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x551c005959d54766335675758005959d5470008567eb140002d6e8e50000b5b575998cd59fac55b31a4fa3953cc693cec55b31a4f3b153cc693cec52331a4feb148cc693e8e52331a4feb153cc693e8e55b31a4f
noncomputable def c776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969782363975) c776trl c776trr
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4038707101394) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5b319e408c8016cc676cc6798a3310011198c0018000), (unpackWindows 12 3 5 0x72bac575caa3154551caeb007651caeb1476280038000), c776t⟩
theorem c776tlll_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tlll.values = true := by
  decide +kernel
theorem c776tllr_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tllr.values = true := by
  decide +kernel
theorem c776tll_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c776tlll c776tllr (by decide +kernel) c776tlll_closed c776tllr_closed
theorem c776tlr_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tlr.values = true := by
  decide +kernel
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970990323889) c776tll c776tlr (by decide +kernel) c776tll_closed c776tlr_closed
theorem c776trl_closed : every (GhostNGram.checkLocal c776M c776S 2) c776trl.values = true := by
  decide +kernel
theorem c776trr_closed : every (GhostNGram.checkLocal c776M c776S 2) c776trr.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969782363975) c776trl c776trr (by decide +kernel) c776trl_closed c776trr_closed
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 2) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4038707101394) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 5566759217
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd0c3c40cf10f3c4cf30000c0c03003cc000f1
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c3f0fc33003f03c300fc803fec000c0fc3
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 2) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 5653159217
noncomputable def c778tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c430f1cc3c40cf10fcc33031000c0333003cc000f1
noncomputable def c778tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc83ccd300c80332cffc430cd0cfc733f10ffc40ccd
noncomputable def c778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c778tll c778tlr
noncomputable def c778trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc030ccfcec000c00c300f38c3ce33cc803f2303380fce
noncomputable def c778trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c3c030f30c3c0f0f03f0f0fc3c330c03c3c0f0cc00f
noncomputable def c778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3267) c778trl c778trr
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c778t⟩
theorem c778tll_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tll.values = true := by
  decide +kernel
theorem c778tlr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tlr.values = true := by
  decide +kernel
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c778tll c778tlr (by decide +kernel) c778tll_closed c778tlr_closed
theorem c778trl_closed : every (GhostNGram.checkLocal c778M c778S 2) c778trl.values = true := by
  decide +kernel
theorem c778trr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778trr.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3267) c778trl c778trr (by decide +kernel) c778trl_closed c778trr_closed
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 2) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 5685159217
noncomputable def c779tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xa62100001b210001c0003305400006d74541d1cc8400006c84050a01b5dd600000000000c00000701b5d1304cc2806d7758000000000c501
noncomputable def c779tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x4d775f4cc800000031470200730000884a804d36d774c7d4d331b5dd7ca400146d775f290004db5dd31f534d36d774c7d
noncomputable def c779tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 5276056379177) c779tll c779tlr
noncomputable def c779trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1cc280000200cc2980006d78650a60001b5e1800005dd7d3524d34d775f4cc8c2980002213a50a60000884e801cc0006d786
noncomputable def c779trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x4d33006d729dd429800000e6f0133006d729dc050a0006d85f007300000283c001401b5ca474cc28001b617cc29800000e6f
noncomputable def c779tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 182579059755011) c779trl c779trr
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 5305859035954) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x1b5dd0006c06d70000c0000), (unpackWindows 13 3 6 0x1429830a6000144d34c04d30004d34cc0133001cc01429330a0001c0000), c779t⟩
theorem c779tll_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tll.values = true := by
  decide +kernel
theorem c779tlr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tlr.values = true := by
  decide +kernel
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 5276056379177) c779tll c779tlr (by decide +kernel) c779tll_closed c779tlr_closed
theorem c779trl_closed : every (GhostNGram.checkLocal c779M c779S 2) c779trl.values = true := by
  decide +kernel
theorem c779trr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779trr.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 182579059755011) c779trl c779trr (by decide +kernel) c779trl_closed c779trr_closed
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 2) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 5305859035954) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 5825959217
noncomputable def c780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f00cc00f3fc83f2cfcbff233340cdc3340f100c0c30c3c7ccd
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c780t⟩
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  decide +kernel
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 5909159217
noncomputable def c781tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x328155955000b87b03b1490000028155589000002813b155000b87b0000000000018000000c6e32180000ec000b8da8ab155000b87b0
noncomputable def c781tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x62aca0170fb553b1550171b64501d8a0170fb555558a0170fb5500007dc643615ab1550000061555955000006150000700003615000070171b8b1
noncomputable def c781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3697554049) c781tll c781tlr
noncomputable def c781trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xb2aac00000483b2aac00005c2601d8a0000048362aac0000048301d8a00005c260000000065382000008c865382000002e37191e62aac00005c26
noncomputable def c781trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x62aac000b856f5558a00005ae362aca00005ae3b2aca00005ae355956000b853f000ecc6e3250f3b156000b853fab156000b853f01d8a2e371acb
noncomputable def c781tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1013612283151) c781trl c781trr
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3143271839759189) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x171b000b8c6e322e37100005dc6430000300000), (unpackWindows 15 4 5 0x55956ab1563b15655955ab1553b155b2aac62aac000ecb2aca62aca5558a01d8a0000700000), c781t⟩
theorem c781tll_closed : every (GhostNGram.checkLocal c781M c781S 3) c781tll.values = true := by
  decide +kernel
theorem c781tlr_closed : every (GhostNGram.checkLocal c781M c781S 3) c781tlr.values = true := by
  decide +kernel
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 3) c781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3697554049) c781tll c781tlr (by decide +kernel) c781tll_closed c781tlr_closed
theorem c781trl_closed : every (GhostNGram.checkLocal c781M c781S 3) c781trl.values = true := by
  decide +kernel
theorem c781trr_closed : every (GhostNGram.checkLocal c781M c781S 3) c781trr.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 3) c781tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1013612283151) c781trl c781trr (by decide +kernel) c781trl_closed c781trr_closed
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 3) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3143271839759189) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 5941159217
noncomputable def c782tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x70000361500007cc663615551c900000281000000000328100000cc663281eb154000b7cb8a3954000b7cb8000ec000b7ca8000000000018000000be6331803b154000b7cb83b14900000281
noncomputable def c782tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x8cc65382000002df3199e7759d016f966d551dd016f966d0000000065382551ca016f9dd101d9d016f966d01d8a016f9dd16758a016f9dd17758a016f9dd16759d016f966d
noncomputable def c782tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30088861873) c782tll c782tlr
noncomputable def c782trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x72a8e00000483000ec0000050f72a8e2df3beaa01d8a0000048362a8e00000483eb3ac2df3beaaa3bac2df3beaa000ec2df3beaa62a8e00005ba672a8e00005ba63b3ac2df3beaa62a8e2df3beaa
noncomputable def c782trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xa3bac000b756762a8e000b7567551ca00005a5f3b3ac000b7567eb3ac000b756701d8a2df31a4f6758a00005a5feb15400000717a3954000007173b154016f97477758a00005a5f
noncomputable def c782tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1016806454543) c782trl c782trr
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32478542715814) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x16f9000b7be6332df3100005cc6630000300000), (unpackWindows 19 4 5 0x551dd7759d6759d01d9da3954eb1543b15472a8e62a8ea3baceb3ac3b3ac000ec551ca7758a6758a01d8a0000700000), c782t⟩
theorem c782tll_closed : every (GhostNGram.checkLocal c782M c782S 3) c782tll.values = true := by
  decide +kernel
theorem c782tlr_closed : every (GhostNGram.checkLocal c782M c782S 3) c782tlr.values = true := by
  decide +kernel
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 3) c782tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30088861873) c782tll c782tlr (by decide +kernel) c782tll_closed c782tlr_closed
theorem c782trl_closed : every (GhostNGram.checkLocal c782M c782S 3) c782trl.values = true := by
  decide +kernel
theorem c782trr_closed : every (GhostNGram.checkLocal c782M c782S 3) c782trr.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 3) c782tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1016806454543) c782trl c782trr (by decide +kernel) c782trl_closed c782trr_closed
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 3) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32478542715814) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
