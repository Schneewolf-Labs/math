import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c187M : Machine 4 := unpackMachine4 1592647387
noncomputable def c187tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x30a6011783cc558045e0f31565df383c01d977ce0f30a65df383c01d8045e0f00764df383cc29937ce0f30a60000420000000004000760000408c55800010831564df383c
noncomputable def c187tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3e14f9be7855853e6f9e1562a0022ec6b8a8008bb1000ef9be7855850008bb1ae140022ec40038008bb10000f9bca0400022ef2813e140022ec4f8a8008bb1
noncomputable def c187tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c187tlll c187tllr
noncomputable def c187tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x114e080004de53823e2a8bbe78558aa2ef9e1ae2a8bbe784f8522ef9e156148bbe786b8abe6f9e13e2af9be78558abe6f9e1000e8bbe786b8522ef9e1
noncomputable def c187tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc2b0045eaab15c0117aaac2b177ceaab15c5df3aaa01f0045eaab0ac4df3aaac57137ceaa8000011779e000137cde780005df379e01f137ceaa807c5df3aaa
noncomputable def c187tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98456450) c187tlrl c187tlrr
noncomputable def c187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2990704884193) c187tll c187tlr
noncomputable def c187trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3be70c333e14f9c30cc003be6f617c570045df580038002617000e8bbd85f15c5df37d601f0045df5807c5df37d6c2b137cdf5b15c4df37d6c2b177cdf5b0ac01177d6
noncomputable def c187trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xae2a8bc30cc07c4df3543ae148bc30ccf8aa2f0c33562a8bc30cc003a2f0c333e148bc30cd58abe70c33ae14f9c30ccf8abe70c33ae2af9c30cd58522f0c33
noncomputable def c187trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1478876400691) c187trll c187trlr
noncomputable def c187trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3e2af9bd93d58abe6f64f3e14f9bd93d5853e6f64fae14f9bd93c07c0117543c2b0045d50f0ac5df3543c57137cd50c07c5df3543c57177cd50f15c0117543
noncomputable def c187trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x562a002197eb8a800865f5614002197eb85000865f3e2a002197d58aa2ef64fae2a8bbd93eb8522ef64f3e148bbd93d58522ef64f3e2a8bbd93cf85000865f
noncomputable def c187trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2992181278287) c187trrl c187trrr
noncomputable def c187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3344787518787) c187trl c187trr
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33367734230) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x22f77ce6f9a2ef7cde00200010000), (unpackWindows 11 3 5 0x18ae30ac00f8ae2aac54f8ad70a56147c280038000), c187t⟩
theorem c187tlll_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tlll.values = true := by
  decide +kernel
theorem c187tllr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tllr.values = true := by
  decide +kernel
theorem c187tll_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c187tlll c187tllr (by decide +kernel) c187tlll_closed c187tllr_closed
theorem c187tlrl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tlrl.values = true := by
  decide +kernel
theorem c187tlrr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tlrr.values = true := by
  decide +kernel
theorem c187tlr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98456450) c187tlrl c187tlrr (by decide +kernel) c187tlrl_closed c187tlrr_closed
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2990704884193) c187tll c187tlr (by decide +kernel) c187tll_closed c187tlr_closed
theorem c187trll_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trll.values = true := by
  decide +kernel
theorem c187trlr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trlr.values = true := by
  decide +kernel
theorem c187trl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1478876400691) c187trll c187trlr (by decide +kernel) c187trll_closed c187trlr_closed
theorem c187trrl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trrl.values = true := by
  decide +kernel
theorem c187trrr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trrr.values = true := by
  decide +kernel
theorem c187trr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2992181278287) c187trrl c187trrr (by decide +kernel) c187trrl_closed c187trrr_closed
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3344787518787) c187trl c187trr (by decide +kernel) c187trl_closed c187trr_closed
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 2) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33367734230) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 1720647387
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc4c31cc330cccf333c000333000003000c30300c
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cf03303cf0f03f80030fc40f20fc8c03
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 1848647387
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4f31c3333cc00c73c0c0333000003000c30330c
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cf03303cf0f00f80fe0fc40f20fc8c03
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 1912647387
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc4c31cc330cccf330c0cf003000003000cc0300c
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c00f303cf0f03f8c030fc40f20fc8f03
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 2360647387
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3130c70cccc300cccf330c0cf033000003000030300c
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf3cccc0f3c3c0fe30cc0f23cc43f10fc8333
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 2488647387
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c730cc3333ccc3033c00003000cc0300c
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf03f8c330fc40f20fc8f33
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 2552647387
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c4f31cf3330cc330031c0333c000333000003000c30030c
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf0f0fccc0f033cc333ccc0fe03c83f200cc0f3
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 1336711447
noncomputable def c194tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffc303f0ccfc30ff0c30000000c00033000cf00
noncomputable def c194tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0340ff1cc0343cf10c0c43c310c3c403f1
noncomputable def c194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c194tll c194tlr
noncomputable def c194trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f800f203fcb33cdcfc3730cdcf3373fcd
noncomputable def c194trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c3c0f0cf3c03fe30cf8cf3e003f8300f
noncomputable def c194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52286) c194trl c194trr
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c194t⟩
theorem c194tll_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tll.values = true := by
  decide +kernel
theorem c194tlr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tlr.values = true := by
  decide +kernel
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c194tll c194tlr (by decide +kernel) c194tll_closed c194tlr_closed
theorem c194trl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194trl.values = true := by
  decide +kernel
theorem c194trr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194trr.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52286) c194trl c194trr (by decide +kernel) c194trl_closed c194trr_closed
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 2) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 1336799447
noncomputable def c195tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a0400023772813c9c0022b10079011bcdc93aa0000a04fd9000bcb4ef64002f2d0fd90005cb4000000004000790000408ef6400172d3b270000ac4
noncomputable def c195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf2c80088ed00000114e08fd9016ddb9ef6405b76e40038008dc93f6402b76e7bd900addb993aa0001687b2c80008ad01e402b76e4079016ddb9
noncomputable def c195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4066394507413) c195tll c195tlr
noncomputable def c195trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xec9c0015b58f27000b6d63f7ab6efb2bbdeadbbeca3c9c0015b5bbde95bbeca000eb6efb2807e95bbeca0000046ee7800395bbeca3f7a56efb2807eadbbeca
noncomputable def c195trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfde816d96fef7a05b65bcfde80ad96fef7a02b65bc07e816d96fef640045d9c0790111767000e000a45c003a3779173f640045d9c07e80ad96f
noncomputable def c195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4064918157014) c195trl c195trr
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116282242) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x11b46ee05b4056800b001000140010000), (unpackWindows 10 3 5 0x3bde9fbd01fbdec8fd900f2ec9c79380038000), c195t⟩
theorem c195tll_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tll.values = true := by
  decide +kernel
theorem c195tlr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tlr.values = true := by
  decide +kernel
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4066394507413) c195tll c195tlr (by decide +kernel) c195tll_closed c195tlr_closed
theorem c195trl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trl.values = true := by
  decide +kernel
theorem c195trr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trr.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4064918157014) c195trl c195trr (by decide +kernel) c195trl_closed c195trr_closed
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116282242) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 1336663467
noncomputable def c196tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c4cffcf3ff00031f03f0c3fc00000c000303f3c3fc
noncomputable def c196tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f10cfc733f13cfc4c3f1cc0c403f1c0fc7c3f1
noncomputable def c196tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c196tlll c196tllr
noncomputable def c196tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x337fff100037000d0ffc73ff1c3fc4cff1f3fc4fff1
noncomputable def c196tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcdf0f340fcdc3f3703cd30337c0cd00f34c3cd
noncomputable def c196tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c196tlrl c196tlrr
noncomputable def c196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c196tll c196tlr
noncomputable def c196trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc8c0f2f03c80ff2fff3400f20ff373fcd3ff3700f2
noncomputable def c196trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fecc0f800fec03f8fff2f3fc83ff2cffcbfff2
noncomputable def c196trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c196trll c196trlr
noncomputable def c196trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffff83ffecfff8fffec3ff8cffecc3fb33fe03ffbcffe
noncomputable def c196trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf0ff3f3fcf3ff3cf3cfcc03c33cfccf3ff3cf
noncomputable def c196trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c196trrl c196trrr
noncomputable def c196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c196trl c196trr
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249805) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c196t⟩
theorem c196tlll_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tlll.values = true := by
  decide +kernel
theorem c196tllr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tllr.values = true := by
  decide +kernel
theorem c196tll_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c196tlll c196tllr (by decide +kernel) c196tlll_closed c196tllr_closed
theorem c196tlrl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tlrl.values = true := by
  decide +kernel
theorem c196tlrr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tlrr.values = true := by
  decide +kernel
theorem c196tlr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c196tlrl c196tlrr (by decide +kernel) c196tlrl_closed c196tlrr_closed
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c196tll c196tlr (by decide +kernel) c196tll_closed c196tlr_closed
theorem c196trll_closed : every (GhostNGram.checkLocal c196M c196S 2) c196trll.values = true := by
  decide +kernel
theorem c196trlr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196trlr.values = true := by
  decide +kernel
theorem c196trl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c196trll c196trlr (by decide +kernel) c196trll_closed c196trlr_closed
theorem c196trrl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196trrl.values = true := by
  decide +kernel
theorem c196trrr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196trrr.values = true := by
  decide +kernel
theorem c196trr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c196trrl c196trrr (by decide +kernel) c196trrl_closed c196trrr_closed
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c196trl c196trr (by decide +kernel) c196trl_closed c196trr_closed
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 2) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249805) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 1336679467
noncomputable def c197tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x776679acc745d99e6b31cab0119acc745c0466b32d170119accb2ac0466b31cab0000420b2ac0001081d170000420000000004000770000408b45c00010800770119acc
noncomputable def c197tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ba28ccf2e62e8a333cb98ba200232e55688008cb9000e8ccf2e40004f33281000e00232e4000000228172ad99e6b32cab6679acc00008ccca04ee88008cb9
noncomputable def c197tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3098657921740) c197tlll c197tllr
noncomputable def c197tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x745d99b5556d17666d55572ac0435556cab010d55501dd99b5554077010d555745c04355562e8cf33cb9000f3ccf2e4ee8cf33cb955a33ccf2e6d17010d555
noncomputable def c197tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x114e0800066653823b953ccf3662e54f33cd955953ccf364ee52333cd98b948ccf3662e50008cd9b2ad99b5554ee50008cd9559400233655652333cd9
noncomputable def c197tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970155214165) c197tlrl c197tlrr
noncomputable def c197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1471197428921) c197tll c197tlr
noncomputable def c197trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb2ad99e62a807701199c6745d99e62aad1766798aa72ad99e62a9cab01198aab2ac04662a9d1701198aa000199e667807701198aab45c04662a807766798aa
noncomputable def c197trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x55aa0021b98eeaa3336e6b2ad99e6718eea80086e68baa0021b99d1766799c6b45d99e671acab01199c6b45c0466719cab01199c601dd99e6719cab66799c6
noncomputable def c197trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1999039994310) c197trll c197trlr
noncomputable def c197trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b948ccecde2e52333b373b940022cde2e50008b3755940022cdc0038002717000e8ccdc5e2eacf336e655aa8ccdb98eeacf336e655ab3ccdb98003cf33717
noncomputable def c197trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8ba33ccdd9d568cf337678ba28ccdd9d568a3337673ba33ccdd9e2e8800876755a20021d9d5654f33b373b953ccecde2e54f33b373ba20021d9cee8a333767
noncomputable def c197trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1470257904439) c197trrl c197trrr
noncomputable def c197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2399447234278) c197trl c197trr
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1153438) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x199e408ccf33466600200010000), (unpackWindows 13 3 5 0x595672acab462e89dd1b45ce8b80772aca8b9477280038000), c197t⟩
theorem c197tlll_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tlll.values = true := by
  decide +kernel
theorem c197tllr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tllr.values = true := by
  decide +kernel
theorem c197tll_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3098657921740) c197tlll c197tllr (by decide +kernel) c197tlll_closed c197tllr_closed
theorem c197tlrl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tlrl.values = true := by
  decide +kernel
theorem c197tlrr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tlrr.values = true := by
  decide +kernel
theorem c197tlr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970155214165) c197tlrl c197tlrr (by decide +kernel) c197tlrl_closed c197tlrr_closed
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1471197428921) c197tll c197tlr (by decide +kernel) c197tll_closed c197tlr_closed
theorem c197trll_closed : every (GhostNGram.checkLocal c197M c197S 2) c197trll.values = true := by
  decide +kernel
theorem c197trlr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197trlr.values = true := by
  decide +kernel
theorem c197trl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1999039994310) c197trll c197trlr (by decide +kernel) c197trll_closed c197trlr_closed
theorem c197trrl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197trrl.values = true := by
  decide +kernel
theorem c197trrr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197trrr.values = true := by
  decide +kernel
theorem c197trr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1470257904439) c197trrl c197trrr (by decide +kernel) c197trrl_closed c197trrr_closed
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2399447234278) c197trl c197trr (by decide +kernel) c197trl_closed c197trr_closed
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 2) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1153438) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 1336695467
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc400310c0c43c3130c00330000000c00033000c0fc
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf003f8300f0f03f303e3033400f203fcb3c3e
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0ccc00), (unpackWindows 3 3 2 0x3300), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 2) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 1336703467
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cd0c0c4333100fc4ccfc00000c000303f00031
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c0cfe0c03f333e003c80ff2cc0f800fe
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 1336743467
noncomputable def c200tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc433f1cc0c4f031fc0c4cffc000c4c0fc00000c00030ff03031
noncomputable def c200tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f403fd0c3f730fd3c3f4f03dfc0f73ff103fc43ff1cc0f4c0fd
noncomputable def c200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c200tll c200tlr
noncomputable def c200trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0f800feffff400f203fc8cffdcfff4f3fd0cff733fdfcff4fffd
noncomputable def c200trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3ccffecfff8300ffc3fb33fe0c3fb30fe3c3f80ffe
noncomputable def c200tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c200trl c200trr
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c200t⟩
theorem c200tll_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tll.values = true := by
  decide +kernel
theorem c200tlr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tlr.values = true := by
  decide +kernel
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c200tll c200tlr (by decide +kernel) c200tll_closed c200tlr_closed
theorem c200trl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trl.values = true := by
  decide +kernel
theorem c200trr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trr.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c200trl c200trr (by decide +kernel) c200trl_closed c200trr_closed
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 2) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 1336751467
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0cf3f303e003c80ff2003f8303100fc4c0fc00000c000000c4c0fd
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 2) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 1336759467
noncomputable def c202tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x233328100011ccca040776639accb2ed98e6b100770119acc00000008a05cbb0119ac4b2ec0466b11cbb0000420000000004000770000408b2ec0001081cbb6639ac4
noncomputable def c202tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b968cc7365765a331cd9b2ed98b5754ee58008cd95d960023366cbb010d5d501dd98b5754077010d5d5000e8cc72e4003c731cb972ec0435755cbb662d5d5
noncomputable def c202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939560121) c202tll c202tlr
noncomputable def c202trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xeea80086e65daa0021b99cbb66398aeb2ec04662b807766398aeb2ed98e62b8000663999e01dc04662b800066653825d971cc7364000004538200000466679cbb01198ae
noncomputable def c202trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b971cc6cdd765c731b375d960022cdcee5a331b375d968cc6cdc003a333717000f1ccdc5d76ac7316e65daa8cc5b98eeac7316e6000e0009c5cee58008b37
noncomputable def c202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1025057691366) c202trl c202trr
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023753264345) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x663902331ccd199c731466200200010000), (unpackWindows 7 3 5 0x165d9cbb00ee5d96772c0038000), c202t⟩
theorem c202tll_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tll.values = true := by
  decide +kernel
theorem c202tlr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tlr.values = true := by
  decide +kernel
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939560121) c202tll c202tlr (by decide +kernel) c202tll_closed c202tlr_closed
theorem c202trl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trl.values = true := by
  decide +kernel
theorem c202trr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trr.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1025057691366) c202trl c202trr (by decide +kernel) c202trl_closed c202trr_closed
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023753264345) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 1336775467
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f10ccc43f310c0c4ccfc000c403310cf00ccc030f00c0c000000c00003300c0fc
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c33cf0c03c00fe033f8330fcccf80ff2cc0f800f2303f4ccfd033cb3f3e
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 2) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 1336783467
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc4c0fd00fc433f103fc4cffc000c4c0fc00000c00030ff03031
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf03ffb3ffe0c03c00fecc3f80ff233ff400f2cc0fb33fe
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 1336647487
noncomputable def c205tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x226f28101d8044e2f00764d738bc00000008a0591601138ac000000004000760000408645800010819164d738ac
noncomputable def c205tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b22b9ae6c62c8a26b9b1000eb9ae6c4003a26b9b1000e00226c4ec880089b18b2200226c4ec8a26b9b1
noncomputable def c205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48689793) c205tll c205tlr
noncomputable def c205trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x645935cd71991601135c601d935cd7180004d7379e00000114e080004de53820000044de7807601135c6
noncomputable def c205trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8b22b9ad93e2c8a26b64f3b22b9ad93e2c8800864f000e89bd85c003ae6f6173b22002193cec8a26b64f
noncomputable def c205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939533847) c205trl c205trr
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2390332193201) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4d730226b9bd137ae6b44d600200010000), (unpackWindows 6 3 5 0x22c89d91645803b00038000), c205t⟩
theorem c205tll_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tll.values = true := by
  decide +kernel
theorem c205tlr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tlr.values = true := by
  decide +kernel
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48689793) c205tll c205tlr (by decide +kernel) c205tll_closed c205tlr_closed
theorem c205trl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205trl.values = true := by
  decide +kernel
theorem c205trr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205trr.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939533847) c205trl c205trr (by decide +kernel) c205trl_closed c205trr_closed
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 2) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2390332193201) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 1336671527
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc70fccff0fc00003000330303c
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c3f20fc430d03c80fe
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 1336751527
noncomputable def c207tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcff0303cc3f3cc000030003300fc0
noncomputable def c207tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7f3d0ff433d30c7c310fc4f3d
noncomputable def c207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c207tll c207tlr
noncomputable def c207trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbff203f83f203c8cf2f3c8ff2
noncomputable def c207trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f3ffbffe303cccf
noncomputable def c207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c207trl c207trr
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c207t⟩
theorem c207tll_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tll.values = true := by
  decide +kernel
theorem c207tlr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tlr.values = true := by
  decide +kernel
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c207tll c207tlr (by decide +kernel) c207tll_closed c207tlr_closed
theorem c207trl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207trl.values = true := by
  decide +kernel
theorem c207trr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207trr.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c207trl c207trr (by decide +kernel) c207trl_closed c207trr_closed
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 1336647547
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c403130c70fc0003000c0f33fc
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c0fe3fc40f20fc83fe
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 1336719567
noncomputable def c209tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfd500086ec002c8dd6120077011bcd401dd546f353bd52375420000000004000770000408ef5400010800772375440
noncomputable def c209tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe8dd65d4003eea8db90001bac3764fdeeea8da900000008a0400023752813f7a00236a40038008db9
noncomputable def c209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1088084936428) c209tll c209tlr
noncomputable def c209trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1fa046ebd807ed50deaa000e8de7ae8000551ba9e0001ba94e08000561b3820000046ea7807e810deaa
noncomputable def c209trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfbac1dbc07e811b56701fb546d59cfde8008537000e0009c5c003a3757170001bacac7cfdeeea8537
noncomputable def c209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34046327542) c209trl c209trr
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xaa36046d1baeeb0dd5000200010000), (unpackWindows 4 3 5 0x3f7a03f40038000), c209t⟩
theorem c209tll_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tll.values = true := by
  decide +kernel
theorem c209tlr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tlr.values = true := by
  decide +kernel
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1088084936428) c209tll c209tlr (by decide +kernel) c209tll_closed c209tlr_closed
theorem c209trl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trl.values = true := by
  decide +kernel
theorem c209trr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trr.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34046327542) c209trl c209trr (by decide +kernel) c209trl_closed c209trr_closed
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 2) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 1336799567
noncomputable def c210tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1faa000086ec003aa0011bcd4000ee0011bcd4ef7aa000004200000000000100000ee000004083f7aa0000042000016023758cc
noncomputable def c210tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x4538200007023759f50001d023759f5077bd00008da90000000002281000000237528101fbd00008da90000700008db9
noncomputable def c210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 131572028180204) c210tll c210tlr
noncomputable def c210trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3bd0011baf60000046eb1eda000fd0011baf60001d02379eaa000000011ba9e000fd0010deaa003bd0010deaa0000702379eba
noncomputable def c210trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x46eb3b77000fd0011b567003bd0011b567077bd0000853700007023757170000046eb3b1f01fbd000085370001d02375547
noncomputable def c210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30064781079) c210trl c210trr
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1189761922) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0x11b02375000080000200000), (unpackWindows 7 4 5 0x77bd01fbd003bd000fd0001d0000700000), c210t⟩
theorem c210tll_closed : every (GhostNGram.checkLocal c210M c210S 3) c210tll.values = true := by
  decide +kernel
theorem c210tlr_closed : every (GhostNGram.checkLocal c210M c210S 3) c210tlr.values = true := by
  decide +kernel
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 3) c210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 131572028180204) c210tll c210tlr (by decide +kernel) c210tll_closed c210tlr_closed
theorem c210trl_closed : every (GhostNGram.checkLocal c210M c210S 3) c210trl.values = true := by
  decide +kernel
theorem c210trr_closed : every (GhostNGram.checkLocal c210M c210S 3) c210trr.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 3) c210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30064781079) c210trl c210trr (by decide +kernel) c210trl_closed c210trr_closed
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 3) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1189761922) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 1400647587
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333ccc30fc80fe3f0c3f100c4c31c3f0000c00303ccff00f2
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 1528647587
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff103c8c3133c43f1c3f33fc0003000c0f0031
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cfc3303cccf0ffb3fec0f80fec3f8cc3
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 1592647587
noncomputable def c213tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x4a6cf9d65209b3e7594826979d6528c00016584a6979d652c9a5e75944a60088d1072b99553475800058e28c0000e2000000008007280008081ca21154d1d60001658
noncomputable def c213tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x49d016cd8607405b361007979952400253450100700844a401f3e654900000214068a96cefe47765b3bf928ab996fe48260168f32c9805a3cc776e65bf90001134501
noncomputable def c213tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 191583122836) c213tlll c213tllr
noncomputable def c213tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x4a800e7f060a0039fc181dcf996c6c765e65b149dcf996c6c773e65b149d97996c60a33e5b81b28cf96e06ca25e5b814a89796e060a25e5b814a8cf96e060765e65b1
noncomputable def c213tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x28816cf97676c5b3e5d9db39979761d2e65e5da8839979761d25b3e5d8000d14702000211347aca0059fc14a80167f060a0059fc10000851c08003994d1e
noncomputable def c213tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 191663153089) c213tlrl c213tlrr
noncomputable def c213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 190925091681) c213tll c213tlr
noncomputable def c213trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x795548ac74884665700794d285c01c008a1700744d285c01d15522ba2059f7689db0e7dda21d259f7688748e7dda2a20e5b7689db396dda2a2039f7689db167dda2
noncomputable def c213trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x4a8008c23e0a005b08f81d01661fec7403987f49d01661fec7405987f49d00e61fe0773e766fb1dcf9d9bec765e766f49d979d9be0765e766f49dcf9d9be07403987f
noncomputable def c213trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 31333115479) c213trll c213trlr
noncomputable def c213trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xa20e659afddb39966bf828cef82aeca25be0ab4a8cef82aeca33be0ab4a896f82ae8839d689b76ce75a26ddb168e89b1d2223a26e88168e89b1d2e75a26e0a25be0ab
noncomputable def c213trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x20773becdbb1dcefb36ec765becdb49d96fb36e0765becdb49dcefb36d2a33e6ad7828cf9ab5e0a25e6ad776c5b39afd2a25e6ad7b28979ab5eca33e6ad7
noncomputable def c213trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 173970089663) c213trrl c213trrr
noncomputable def c213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 191663288463) c213trl c213trr
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 31332949410) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 6 0xcf99795b3e6501621100e94d44d008002000), (unpackWindows 11 2 6 0x76cb288284a8a20b1d81d49d1d2007000), c213t⟩
theorem c213tlll_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tlll.values = true := by
  decide +kernel
theorem c213tllr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tllr.values = true := by
  decide +kernel
theorem c213tll_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 191583122836) c213tlll c213tllr (by decide +kernel) c213tlll_closed c213tllr_closed
theorem c213tlrl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tlrl.values = true := by
  decide +kernel
theorem c213tlrr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tlrr.values = true := by
  decide +kernel
theorem c213tlr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 191663153089) c213tlrl c213tlrr (by decide +kernel) c213tlrl_closed c213tlrr_closed
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 190925091681) c213tll c213tlr (by decide +kernel) c213tll_closed c213tlr_closed
theorem c213trll_closed : every (GhostNGram.checkLocal c213M c213S 1) c213trll.values = true := by
  decide +kernel
theorem c213trlr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213trlr.values = true := by
  decide +kernel
theorem c213trl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 31333115479) c213trll c213trlr (by decide +kernel) c213trll_closed c213trlr_closed
theorem c213trrl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213trrl.values = true := by
  decide +kernel
theorem c213trrr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213trrr.values = true := by
  decide +kernel
theorem c213trr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 173970089663) c213trrl c213trrr (by decide +kernel) c213trrl_closed c213trrr_closed
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 191663288463) c213trl c213trr (by decide +kernel) c213trl_closed c213trr_closed
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 31332949410) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 1720647587
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff00310cf333cc3f30c0cf003000003000cc0303c
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf3f0cc0f3c3c0fe030c0f23cc43f10fc8cc3
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 1848647587
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4f31c3f33fc00c73c0c0f33000003000c30333c
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cfc3303cf0f0cf80fe0fc40f20fc8cc3
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 1912647587
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3130c70fcc0f333ccff30c00f03300000300003033c0
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf303c30f3c3c0fe330c0f23cc43f10fc8fc3
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 2040647587
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f3f33fcfff3c3c0003000c0f30fc
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3fccc0f333c0fe0fc40f20fc8cf3
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 2360647587
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3130c43fcccf30fccff03c0cf033000003000c30303c
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf3fccc0f3c3c0fe33cc0f23cc43f10fc83f3
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 2488647587
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc403130c70fc0003000c0f33fc
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333ccf30fc80fe0ff8ff3
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 2552647587
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc73fc00c4c3103f30fc0003000c0f03fc
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cccf0f3c3f30fc80fe33ccff3
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 1339847247
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03c803f2cc0c400f2303c80031c00c4c00c00000c000f00303031
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33c300fcc03c30cf003f8c0feccfc8f3f2fcfcbc0fe
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 2) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 1467847267
noncomputable def c222tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4031c0c70cc0003000c0333cc
noncomputable def c222tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8cf200c80f2c3cbcf2
noncomputable def c222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c222tll c222tlr
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0f300cc0f333cffe0ffb3fe33f803e03fb0fef3fbffe
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c222t⟩
theorem c222tll_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tll.values = true := by
  decide +kernel
theorem c222tlr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tlr.values = true := by
  decide +kernel
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c222tll c222tlr (by decide +kernel) c222tll_closed c222tlr_closed
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 2107847267
noncomputable def c223tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4031c0c70cc0003000c0333cc
noncomputable def c223tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8cf200c80f2c3cbcf2
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c223tll c223tlr
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0f30ccc0f333cffe0ffb3fe33f803e03fb0fef3fbffe
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c223t⟩
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tll.values = true := by
  decide +kernel
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tlr.values = true := by
  decide +kernel
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 1467847287
noncomputable def c224tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31c3303cccf3300c000300000300cc
noncomputable def c224tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3c83f2cfcb0f230c7c3103c8cf2
noncomputable def c224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c224tll c224tlr
noncomputable def c224trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c224trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf303fc0f033fccf
noncomputable def c224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c224trl c224trr
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c224t⟩
theorem c224tll_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tll.values = true := by
  decide +kernel
theorem c224tlr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tlr.values = true := by
  decide +kernel
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c224tll c224tlr (by decide +kernel) c224tll_closed c224tlr_closed
theorem c224trl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224trl.values = true := by
  decide +kernel
theorem c224trr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224trr.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c224trl c224trr (by decide +kernel) c224trl_closed c224trr_closed
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 1723847287
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31c3303cccf3300c000300000300cc
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3c83f2cfcb0f230c7c3103c8cf2
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c225tll c225tlr
noncomputable def c225trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c225trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf303fc0f033fccf
noncomputable def c225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c225trl c225trr
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225trl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trl.values = true := by
  decide +kernel
theorem c225trr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trr.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c225trl c225trr (by decide +kernel) c225trl_closed c225trr_closed
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 2107847287
noncomputable def c226tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31c3303cccf3300c000300000300cc
noncomputable def c226tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3c83f2cfcb0f230c7c3103c8cf2
noncomputable def c226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c226tll c226tlr
noncomputable def c226trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c226trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf303fc0f033fccf
noncomputable def c226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c226trl c226trr
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c226t⟩
theorem c226tll_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tll.values = true := by
  decide +kernel
theorem c226tlr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tlr.values = true := by
  decide +kernel
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c226tll c226tlr (by decide +kernel) c226tll_closed c226tlr_closed
theorem c226trl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226trl.values = true := by
  decide +kernel
theorem c226trr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226trr.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c226trl c226trr (by decide +kernel) c226trl_closed c226trr_closed
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 2363847287
noncomputable def c227tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3330cc0c3000cc03330c0f000c0c3003000003000cc033c0
noncomputable def c227tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c80f23cc7f31c3cbc310cc7031cf3003130c7331
noncomputable def c227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c227tll c227tlr
noncomputable def c227trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330cccffe0ffb3fefffb0fe33fbff2cfc8ff203fbcfe
noncomputable def c227trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccf033cccf0f3c30f3c3cc0f0fcc00ff03ff0f
noncomputable def c227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c227trl c227trr
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c227t⟩
theorem c227tll_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tll.values = true := by
  decide +kernel
theorem c227tlr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tlr.values = true := by
  decide +kernel
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c227tll c227tlr (by decide +kernel) c227tll_closed c227tlr_closed
theorem c227trl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227trl.values = true := by
  decide +kernel
theorem c227trr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227trr.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c227trl c227trr (by decide +kernel) c227trl_closed c227trr_closed
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 1723847387
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f333c0030fc80fe300c03130c400c0003000c0300f2
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 2363847387
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c730c033003103030c00003000cc0300c
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0cccc0f3c3c0fe3cc40f20fc8c33
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 1339847447
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f20c0c73031003cbc03c00000c000300f00031
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf0c03c30cf3c33cc0fe3cfcbf3f2003fbc0fe
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 2) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 1467847467
noncomputable def c231tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4031c0c70fc0003000c0f33fc
noncomputable def c231tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8cf230c80f2c3cbcf2
noncomputable def c231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c231tll c231tlr
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ff00cc0f333cffe0ffb3fe33f8c3e03fb0fef3fbffe
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c231t⟩
theorem c231tll_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tll.values = true := by
  decide +kernel
theorem c231tlr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tlr.values = true := by
  decide +kernel
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c231tll c231tlr (by decide +kernel) c231tll_closed c231tlr_closed
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 2107847467
noncomputable def c232tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4031c0c70fc0003000c0f33fc
noncomputable def c232tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8cf230c80f2c3cbcf2
noncomputable def c232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c232tll c232tlr
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ff0ccc0f333cffe0ffb3fe33f8c3e03fb0fef3fbffe
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c232t⟩
theorem c232tll_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tll.values = true := by
  decide +kernel
theorem c232tlr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tlr.values = true := by
  decide +kernel
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c232tll c232tlr (by decide +kernel) c232tll_closed c232tlr_closed
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 1467847487
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc8cf203cb0f2f3c8c3100c7031c3f0000c00303ccff3c31
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc03303cccf3ff83fecff8cfe03fb0fef3fbffe
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 2107847487
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc8cf203cb0f2f3c8c3100c7031c3f0000c00303ccff3c31
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc33303cccf3ff83fecff8cfe03fb0fef3fbffe
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 1339871527
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cccf03c83f203f803130c4cc00003000c0f030d
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 1339951527
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c8f3dfcf7c3100c4c310cf70fcff0303cf300000c000cc03f033fc
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ffff8c0f333c3fe33fbcfeffcbcf20fc8ff203f8ffe
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 1723847587
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31c0f033cccf330000030000c030c0
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf330cc0f3c3c0fe3cc40f20fc80c3
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 2363847587
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff0031ccf30fc0ff03c0cf033000003000c30303c
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf3fccc0f3c3c0fe33cc0f20cc4f310fc83f3
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 1407047327
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f03f8f3103c83c300c70c003303000003000cc00c31
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 1407047527
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff33c003f30c00003000cc003c0
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c3c3303c0f230c43313cc40fe
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 1471063207
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f203f83c330c400d000300000c40cd
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 1471079207
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fe0f0c00f30c40cd000300000c40f2
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 1471095207
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f03f80cd03c83c330c70c000c43000003000cc00f31
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 1471103207
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f03f80cd03c83c30cc403130c73000003000c300f31
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 1471159207
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c80fe0f0cc31000300000c40fd
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 1471175207
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c73c000c70c00003000cc003c0
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c3c3303c0f23cc40fd0ff40fe
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 1471199207
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c80fe0f0cc31000300000c40fd
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 1535047207
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe0f0cc31000300000c40f2
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 1599047247
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0fe0f0cc0f00c4c31000300000300f2
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 1599047327
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0fe0f0cc0f00c4c31000300000300f2
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 1599047447
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0fe0f0cc0f00c4c31000300000f00f2
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 1599047527
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc403c0cf00c00003000cc030c0
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3c0fe0cc4f3103c83c3
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 1727047207
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f03f8f3103c83c300c70c0cf003000003000cc00c31
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 1791047207
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f03f8f3103c83c330c73c000c73000003000c300331
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 1855047207
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33200c4c313cc70c00003000cc033c0
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cfc3303ccc30cf80fe030c3c3
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 1919047207
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0f0cc0f000c0f203f830330c73c000c73000003000c300f31
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
