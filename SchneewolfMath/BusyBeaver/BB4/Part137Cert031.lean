import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c2113M : Machine 4 := unpackMachine4 8997419497
noncomputable def c2113tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf25dead4ed880725bd0000bbd6a740768003ba5000e01dead4000000320100017ad4804ed880777d400000000600ed480001803b6325ddf500000ef5a9d
noncomputable def c2113tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6c5e392e57db17ae4b95f01da3bd6358076aef58d66c5e000e57c076800048e000e000da48000006438201da392ef14076ae4bbc500015a90e08003deb5692
noncomputable def c2113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020265964989) c2113tl c2113tr
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x125dc03baef51deb7ad64b900725c96392c0018000), (unpackWindows 4 3 5 0x3b6203b40038000), c2113t⟩
theorem c2113tl_closed : every (GhostNGram.checkLocal c2113M c2113S 2) c2113tl.values = true := by
  decide +kernel
theorem c2113tr_closed : every (GhostNGram.checkLocal c2113M c2113S 2) c2113tr.values = true := by
  decide +kernel
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 2) c2113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020265964989) c2113tl c2113tr (by decide +kernel) c2113tl_closed c2113tr_closed
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 10277419497
noncomputable def c2114tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x38077ab53b6201e6eb4ed8e6f9bad00017bd6a740005eb520100003bd6a740768003ba53b639bddf51b15df37cc83b6201ddf51b158003cc800000000600ed480001806c563cdf3200000003201
noncomputable def c2114tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6c5e3cde57db17df3795f01db7bd6358ed8e6f25be01da3bd6359b17800395f000f7ad5a48076800048e000e000da48000006438201da3cdef14076df37bc500015a90e08ed880725be
noncomputable def c2114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1047493301) c2114tl c2114tr
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19be403cdf371e6f9bdc03bdef51deb7ad40018000), (unpackWindows 4 3 5 0x3b6203b40038000), c2114t⟩
theorem c2114tl_closed : every (GhostNGram.checkLocal c2114M c2114S 2) c2114tl.values = true := by
  decide +kernel
theorem c2114tr_closed : every (GhostNGram.checkLocal c2114M c2114S 2) c2114tr.values = true := by
  decide +kernel
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 2) c2114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1047493301) c2114tl c2114tr (by decide +kernel) c2114tl_closed c2114tr_closed
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 15397419497
noncomputable def c2115tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xefa813d6c5000e01ef2f4003f5bbcbdac6e04f66d40003779c9d01de000f6b6b1bf67d9b5ac6e000123400000032010001bce4804efa807b8e400000000600ef580001803bebd6ee3900000f79c9d
noncomputable def c2115tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f58cfadbef7d62000efbdf58a7adbef01de3de6b980038003792000fbce5e48077b779ae600019c90e09f58cfb3edd00000190e09f588009edd01de9eb7754077cfaddd57d629ecfb74077800058e
noncomputable def c2115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029440001733) c2115tl c2115tr
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x3b3e813deb7601edbbc8f79de733ecd3d9cfad4f5a00240018000), (unpackWindows 5 3 5 0x1df57d6203bc0038000), c2115t⟩
theorem c2115tl_closed : every (GhostNGram.checkLocal c2115M c2115S 2) c2115tl.values = true := by
  decide +kernel
theorem c2115tr_closed : every (GhostNGram.checkLocal c2115M c2115S 2) c2115tr.values = true := by
  decide +kernel
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 2) c2115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029440001733) c2115tl c2115tr (by decide +kernel) c2115tl_closed c2115tr_closed
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 16677419497
noncomputable def c2116tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5eb52017ce201ddf91f38e5777e40000000c804ed880777d400000000600ed480001807cd20000600ed8e5777d4
noncomputable def c2116tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f38aef95bd3b623be56f5f388ef95bd3b62bbe56f40038077ab50000bbd6a740768003ba58be6000ee94003e577ab5
noncomputable def c2116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15686301) c2116tll c2116tlr
noncomputable def c2116trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22f9800048e00000190e0800056a438201da0001239b17e577ccd8be77caef15b178077ccd9c5e01df336717e577ccd
noncomputable def c2116trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2717df2b9df6c5e000e77e71780039df6c5f7cae77c0768ef58d6000f7ad5a4a2f98ef98ae8be6bbe62b8076aef58d6
noncomputable def c2116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538066) c2116trl c2116trr
noncomputable def c2116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31909395397) c2116tl c2116tr
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x177c8ef9caee01dd77a8ef5bd6b7cac0018000), (unpackWindows 8 3 5 0x8be6f9c4ed8ce2f6c5e03b40038000), c2116t⟩
theorem c2116tll_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tll.values = true := by
  decide +kernel
theorem c2116tlr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tlr.values = true := by
  decide +kernel
theorem c2116tl_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15686301) c2116tll c2116tlr (by decide +kernel) c2116tll_closed c2116tlr_closed
theorem c2116trl_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116trl.values = true := by
  decide +kernel
theorem c2116trr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116trr.values = true := by
  decide +kernel
theorem c2116tr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538066) c2116trl c2116trr (by decide +kernel) c2116trl_closed c2116trr_closed
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31909395397) c2116tl c2116tr (by decide +kernel) c2116tl_closed c2116tr_closed
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 20517419497
noncomputable def c2117tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x768003ba50000000c8040005eb520100003bd6a74ed880735bc00000000600ed480001803b6201e56b0ed880777d4
noncomputable def c2117tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b158003ce701da3bd6359b158003ccf6c5e000e77c003800369200000190e0800056a438201da0001238003deb5692
noncomputable def c2117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940014261) c2117tl c2117tr
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x771deb7ad40018000), (unpackWindows 4 3 5 0x3b6203b40038000), c2117t⟩
theorem c2117tl_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117tl.values = true := by
  decide +kernel
theorem c2117tr_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117tr.values = true := by
  decide +kernel
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940014261) c2117tl c2117tr (by decide +kernel) c2117tl_closed c2117tr_closed
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 21797419497
noncomputable def c2118tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf35dead4ed880735bd0000bbd6a740768003ba5000e01dead4000000320100017ad4804ed880777d400000000600ed480001803b6335ddf500000ef5a9d
noncomputable def c2118tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6c5e39ae77db17ae6b9df01da3bd6358076aef58d66c5e000e77c076800048e000e000da48000006438201da39aef14076ae6bbc500015a90e08003deb5692
noncomputable def c2118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020270163389) c2118tl c2118tr
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x135dc03baef51deb7ad66b980735cd639ac0018000), (unpackWindows 4 3 5 0x3b6203b40038000), c2118t⟩
theorem c2118tl_closed : every (GhostNGram.checkLocal c2118M c2118S 2) c2118tl.values = true := by
  decide +kernel
theorem c2118tr_closed : every (GhostNGram.checkLocal c2118M c2118S 2) c2118tr.values = true := by
  decide +kernel
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 2) c2118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020270163389) c2118tl c2118tr (by decide +kernel) c2118tl_closed c2118tr_closed
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 7717419597
noncomputable def c2119tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccf3fff0fc0f0333cfc3c3fcf0000c3f03000cc3f3f0
noncomputable def c2119tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff40cc103f04f0fdfcff3fffcffcf3f0fcff3f000c1
noncomputable def c2119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c2119tll c2119tlr
noncomputable def c2119trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f83cf20cfc83ff200cc80f3203ff43ffd3fff430f2
noncomputable def c2119trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3c0ccf3f33cf3cf3cff8fffe3fcf8f0fe3f3f8f0cf
noncomputable def c2119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c2119trl c2119trr
noncomputable def c2119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2119tl c2119tr
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2119t⟩
theorem c2119tll_closed : every (GhostNGram.checkLocal c2119M c2119S 2) c2119tll.values = true := by
  decide +kernel
theorem c2119tlr_closed : every (GhostNGram.checkLocal c2119M c2119S 2) c2119tlr.values = true := by
  decide +kernel
theorem c2119tl_closed : every (GhostNGram.checkLocal c2119M c2119S 2) c2119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c2119tll c2119tlr (by decide +kernel) c2119tll_closed c2119tlr_closed
theorem c2119trl_closed : every (GhostNGram.checkLocal c2119M c2119S 2) c2119trl.values = true := by
  decide +kernel
theorem c2119trr_closed : every (GhostNGram.checkLocal c2119M c2119S 2) c2119trr.values = true := by
  decide +kernel
theorem c2119tr_closed : every (GhostNGram.checkLocal c2119M c2119S 2) c2119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c2119trl c2119trr (by decide +kernel) c2119trl_closed c2119trr_closed
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 2) c2119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2119tl c2119tr (by decide +kernel) c2119tl_closed c2119tr_closed
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 20517419597
noncomputable def c2120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fd0cff400c10fff3fffc03f07f0fc0cff00ff0000c3f030fc0f3f3fc
noncomputable def c2120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcf0ff3cff8fffe3cffc3ff23c0f830f200cc80f320cfc8f0fe
noncomputable def c2120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2120tl c2120tr
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2120t⟩
theorem c2120tl_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120tl.values = true := by
  decide +kernel
theorem c2120tr_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120tr.values = true := by
  decide +kernel
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2120tl c2120tr (by decide +kernel) c2120tl_closed c2120tr_closed
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 1317427297
noncomputable def c2121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8cfdf3f4332f3300c100c3c3033330c1
noncomputable def c2121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fcff8ffefffbc3efcc8cf2f3c83fe
noncomputable def c2121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2121tl c2121tr
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2121t⟩
theorem c2121tl_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tl.values = true := by
  decide +kernel
theorem c2121tr_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tr.values = true := by
  decide +kernel
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2121tl c2121tr (by decide +kernel) c2121tl_closed c2121tr_closed
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 2597427297
noncomputable def c2122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c3233f7cfd00c80010304ccc00c3c30f3330c1
noncomputable def c2122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb00f0ffb3fe3ff8cf2f3c8f320ccb332fccbc3e
noncomputable def c2122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2122tl c2122tr
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2122t⟩
theorem c2122tl_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tl.values = true := by
  decide +kernel
theorem c2122tr_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tr.values = true := by
  decide +kernel
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2122tl c2122tr (by decide +kernel) c2122tl_closed c2122tr_closed
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 3877427297
noncomputable def c2123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c8cfdf3f4032f3300c100c3c3033330c1
noncomputable def c2123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec03c3fecff8ffe33cbcf2ccc8f32fccbc3e
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2123t⟩
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tl.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tr.values = true := by
  decide +kernel
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 10277427297
noncomputable def c2124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cffefffbc3e0cc8cf20ff8c3233f7cfdf330030f0c0ccc0307c32
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2124t⟩
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124t.values = true := by
  decide +kernel
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 16677427297
noncomputable def c2125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320cc8cfdf3f4c32f3300c100c3c3033330c1
noncomputable def c2125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff3fe3ffbffef3cbc3e3ccbf3233c83fe
noncomputable def c2125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2125tl c2125tr
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2125t⟩
theorem c2125tl_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tl.values = true := by
  decide +kernel
theorem c2125tr_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tr.values = true := by
  decide +kernel
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2125tl c2125tr (by decide +kernel) c2125tl_closed c2125tr_closed
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 20517427297
noncomputable def c2126tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fd00304f0fd0ff3033cc3cf30ffcc3ffc0f3f00ffc0f0f0000c3f0300cfc0f0cc
noncomputable def c2126tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cffff0ffccffff03ffc03f303fcc3ff03ff8f03e0cff830f20fff4033203fc83ffe
noncomputable def c2126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2126tl c2126tr
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2126t⟩
theorem c2126tl_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126tl.values = true := by
  decide +kernel
theorem c2126tr_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126tr.values = true := by
  decide +kernel
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 2) c2126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2126tl c2126tr (by decide +kernel) c2126tl_closed c2126tr_closed
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 21797427297
noncomputable def c2127tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc0ffc0fff03c33033f0000c3f0303c3c0f3f0
noncomputable def c2127tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd3cf043fc13ff04f0c10ff30ffcc0030433c1
noncomputable def c2127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c2127tll c2127tlr
noncomputable def c2127trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3e3c0f8333e03cf830f203ff43ffd00cc80ff2
noncomputable def c2127trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfff30fffc3ff33ffcc0ff03ff83ffef00ffc0ff
noncomputable def c2127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c2127trl c2127trr
noncomputable def c2127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2127tl c2127tr
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2127t⟩
theorem c2127tll_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tll.values = true := by
  decide +kernel
theorem c2127tlr_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tlr.values = true := by
  decide +kernel
theorem c2127tl_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c2127tll c2127tlr (by decide +kernel) c2127tll_closed c2127tlr_closed
theorem c2127trl_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127trl.values = true := by
  decide +kernel
theorem c2127trr_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127trr.values = true := by
  decide +kernel
theorem c2127tr_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c2127trl c2127trr (by decide +kernel) c2127trl_closed c2127trr_closed
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2127tl c2127tr (by decide +kernel) c2127tl_closed c2127tr_closed
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 23077427297
noncomputable def c2128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f3ffbffef0f8cf2f3c83fef3f40c133f4ccc00c3c30f330332
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2128t⟩
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128t.values = true := by
  decide +kernel
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 2597427497
noncomputable def c2129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40c133f7cfc00c3c3033f3001
noncomputable def c2129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cffefffbc3ef0c833233c83fe
noncomputable def c2129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2129tl c2129tr
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2129t⟩
theorem c2129tl_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129tl.values = true := by
  decide +kernel
theorem c2129tr_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129tr.values = true := by
  decide +kernel
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2129tl c2129tr (by decide +kernel) c2129tl_closed c2129tr_closed
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 3877427497
noncomputable def c2130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c8cfdf3f7032f3f00c100c3c3033f30c1
noncomputable def c2130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef03c3fecff8ffe33cbcf2ccc8f32fccbc3e
noncomputable def c2130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2130tl c2130tr
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2130t⟩
theorem c2130tl_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130tl.values = true := by
  decide +kernel
theorem c2130tr_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130tr.values = true := by
  decide +kernel
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2130tl c2130tr (by decide +kernel) c2130tl_closed c2130tr_closed
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 10277427497
noncomputable def c2131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f3ffbffef0f8cf230f83fef3f40c133f4cfc00c3c30f3f0332
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2131t⟩
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131t.values = true := by
  decide +kernel
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 14117427497
noncomputable def c2132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ff8cf2f0f8ffef3f40c133f4cfc00c3c30f3f0332
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2132t⟩
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  decide +kernel
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 15397427497
noncomputable def c2133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcffefffbc3e33c8c3e0ffbcfd0304cfdf3f0030f0c0cfcf004332
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2133t⟩
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  decide +kernel
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 16677427497
noncomputable def c2134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f3ffbffef0f833233c83fef3f40c133f4cfc00c3c30f3f3c32
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2134t⟩
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134t.values = true := by
  decide +kernel
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 20517427497
noncomputable def c2135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ff8cf2f0f8ffef3f40c133f4cfc00c3c30f3f0332
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2135t⟩
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135t.values = true := by
  decide +kernel
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 21797427497
noncomputable def c2136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ff8cf2f0f8ffef3f40c133f4cfc00c3c30f3f0332
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2136t⟩
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  decide +kernel
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 1317435237
noncomputable def c2137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0c133f7cfd03330cc00c3c3000300c1
noncomputable def c2137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fcf23ccbf3233cbc3e
noncomputable def c2137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2137tl c2137tr
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2137t⟩
theorem c2137tl_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tl.values = true := by
  decide +kernel
theorem c2137tr_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tr.values = true := by
  decide +kernel
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2137tl c2137tr (by decide +kernel) c2137tl_closed c2137tr_closed
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 1317435297
noncomputable def c2138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8cfdf3f4332c3300c100c3c3003330c1
noncomputable def c2138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fc3efcc8cf2f3c800f
noncomputable def c2138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2138tl c2138tr
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2138t⟩
theorem c2138tl_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138tl.values = true := by
  decide +kernel
theorem c2138tr_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138tr.values = true := by
  decide +kernel
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2138tl c2138tr (by decide +kernel) c2138tl_closed c2138tr_closed
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 1317435377
noncomputable def c2139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3fcf2fcc8cf2f0f833233f7cfdc330030f0c00cc0304f32
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2139t⟩
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  decide +kernel
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 1317435437
noncomputable def c2140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0c133f7cfd03f30fc00c3c3030f00c1
noncomputable def c2140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fcf23ccbf3233cbc3e
noncomputable def c2140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2140tl c2140tr
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2140t⟩
theorem c2140tl_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tl.values = true := by
  decide +kernel
theorem c2140tr_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tr.values = true := by
  decide +kernel
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2140tl c2140tr (by decide +kernel) c2140tl_closed c2140tr_closed
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 1317435477
noncomputable def c2141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8cfdf3f4332c3f00c100c3c3003f30c1
noncomputable def c2141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cc3efcc8cf2f3cbc3e
noncomputable def c2141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2141tl c2141tr
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2141t⟩
theorem c2141tl_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tl.values = true := by
  decide +kernel
theorem c2141tr_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tr.values = true := by
  decide +kernel
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2141tl c2141tr (by decide +kernel) c2141tl_closed c2141tr_closed
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 1317435577
noncomputable def c2142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320304cfdf3f40fc00c3c30f0f30fc
noncomputable def c2142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff3f83cf3f3fc3e0fc8ff2ffc8cfe
noncomputable def c2142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2142tl c2142tr
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2142t⟩
theorem c2142tl_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tl.values = true := by
  decide +kernel
theorem c2142tr_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tr.values = true := by
  decide +kernel
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2142tl c2142tr (by decide +kernel) c2142tl_closed c2142tr_closed
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 2725435217
noncomputable def c2143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cfc3f0f83c3ff0c33233f7cfd03f4030f0c00c1c3f4cf2
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2143t⟩
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143t.values = true := by
  decide +kernel
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 2853435217
noncomputable def c2144tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f403d03f40c100c3c3000070c1
noncomputable def c2144tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332ccc8c32f3f4032c0cbc32
noncomputable def c2144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2144tll c2144tlr
noncomputable def c2144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cf003c0cf0f3cfc30f0f3c3030ccf2f3cbc3ec30ffc3
noncomputable def c2144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2144tl c2144tr
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2144t⟩
theorem c2144tll_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tll.values = true := by
  decide +kernel
theorem c2144tlr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tlr.values = true := by
  decide +kernel
theorem c2144tl_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2144tll c2144tlr (by decide +kernel) c2144tll_closed c2144tlr_closed
theorem c2144tr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tr.values = true := by
  decide +kernel
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2144tl c2144tr (by decide +kernel) c2144tl_closed c2144tr_closed
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 3045435217
noncomputable def c2145tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xdfc99d0000000003201000007f268201000007f1fc2013b7711bf2fcf0000000000018001dab000001803b7710006fcf03b771cbf2fcf0
noncomputable def c2145tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x6438201db400df97dd01db47e5f97dd000147e5fc7cd000077e5fc9b501dbb00df9bc501dbb7e5f9bc5000f4000037dd
noncomputable def c2145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1017907264429) c2145tll c2145tlr
noncomputable def c2145trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xedcbf8fdf2000ed1bf93da201dbb7e5fc8be01dbb00dfc8ce000077f26869200000e3f84382000ed0000058e0000700003692000077f1fc692
noncomputable def c2145trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xedcbf37a6f00000cbf8fe53000ed1bf37a6f000ed1bf2fe5300000cbf93a1f0000700077a37000070006fe53000edcbf2fe53
noncomputable def c2145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 469316611) c2145trl c2145trr
noncomputable def c2145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3838854018) c2145tl c2145tr
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 4 5 0x7f1fc7e5fc00dfc7e5f900df91bf93cbf8fcbf2f1bf2f0006f7f2680000300000), (unpackWindows 4 4 5 0x1dbb000ed0000700000), c2145t⟩
theorem c2145tll_closed : every (GhostNGram.checkLocal c2145M c2145S 3) c2145tll.values = true := by
  decide +kernel
theorem c2145tlr_closed : every (GhostNGram.checkLocal c2145M c2145S 3) c2145tlr.values = true := by
  decide +kernel
theorem c2145tl_closed : every (GhostNGram.checkLocal c2145M c2145S 3) c2145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1017907264429) c2145tll c2145tlr (by decide +kernel) c2145tll_closed c2145tlr_closed
theorem c2145trl_closed : every (GhostNGram.checkLocal c2145M c2145S 3) c2145trl.values = true := by
  decide +kernel
theorem c2145trr_closed : every (GhostNGram.checkLocal c2145M c2145S 3) c2145trr.values = true := by
  decide +kernel
theorem c2145tr_closed : every (GhostNGram.checkLocal c2145M c2145S 3) c2145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 469316611) c2145trl c2145trr (by decide +kernel) c2145trl_closed c2145trr_closed
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 3) c2145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3838854018) c2145tl c2145tr (by decide +kernel) c2145tl_closed c2145tr_closed
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 3365435217
noncomputable def c2146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cff3f0f83f3ffcc33233f7cfd03f4030f0c00c1c3f4cf2
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2146t⟩
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  decide +kernel
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 3493435217
noncomputable def c2147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c833233f7cfd30cb03d03f700100c3c3003070fd
noncomputable def c2147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3cff3ffcfcf3f0f8cf30fcfc0f
noncomputable def c2147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2147tl c2147tr
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2147t⟩
theorem c2147tl_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tl.values = true := by
  decide +kernel
theorem c2147tr_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tr.values = true := by
  decide +kernel
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2147tl c2147tr (by decide +kernel) c2147tl_closed c2147tr_closed
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 3813435217
noncomputable def c2148t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c0fcf0cfcc30f23c0f80ff303ff4f0fd00ff400c1000c3f030303f40332
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2148t⟩
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148t.values = true := by
  decide +kernel
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 3877435257
noncomputable def c2149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320cc8cfdf3f4c32c0040c100c3c3030330c1
noncomputable def c2149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0fe0f3f3cff3cbc3e3ccbf3233c80fe
noncomputable def c2149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2149tl c2149tr
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2149t⟩
theorem c2149tl_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tl.values = true := by
  decide +kernel
theorem c2149tr_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tr.values = true := by
  decide +kernel
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2149tl c2149tr (by decide +kernel) c2149tl_closed c2149tr_closed
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 3877435277
noncomputable def c2150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320ccbcfdc0c8c3203070c100c3c303030cfd
noncomputable def c2150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0fe0f3f3cff3cbc3e3ccbf3233c80fe
noncomputable def c2150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2150tl c2150tr
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2150t⟩
theorem c2150tl_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tl.values = true := by
  decide +kernel
theorem c2150tr_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tr.values = true := by
  decide +kernel
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2150tl c2150tr (by decide +kernel) c2150tl_closed c2150tr_closed
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 3877435397
noncomputable def c2151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb33200c8c32f0cb0c133f4c0c00c3c300307cfd
noncomputable def c2151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc03c3cfcf3c0fec3fbcf2fcc8cf2f0f800f
noncomputable def c2151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2151tl c2151tr
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2151t⟩
theorem c2151tl_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151tl.values = true := by
  decide +kernel
theorem c2151tr_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151tr.values = true := by
  decide +kernel
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2151tl c2151tr (by decide +kernel) c2151tl_closed c2151tr_closed
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 3877435437
noncomputable def c2152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbcfd0ccb33203070c100c3c3030f0cfd
noncomputable def c2152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0fe33cbcf2f0fb0fe
noncomputable def c2152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2152tl c2152tr
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2152t⟩
theorem c2152tl_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tl.values = true := by
  decide +kernel
theorem c2152tr_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tr.values = true := by
  decide +kernel
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2152tl c2152tr (by decide +kernel) c2152tl_closed c2152tr_closed
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 3877435457
noncomputable def c2153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8cfdf3f4332f0040c100c3c3030f30c1
noncomputable def c2153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcff0f80fe33cbcf230fb0fe
noncomputable def c2153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2153tl c2153tr
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2153t⟩
theorem c2153tl_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tl.values = true := by
  decide +kernel
theorem c2153tr_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tr.values = true := by
  decide +kernel
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2153tl c2153tr (by decide +kernel) c2153tl_closed c2153tr_closed
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 3877435477
noncomputable def c2154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccbcfdf0c833203070c100c3c3030f0cfd
noncomputable def c2154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcff0f80fefcc8cf2f3cb0fe
noncomputable def c2154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2154tl c2154tr
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2154t⟩
theorem c2154tl_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tl.values = true := by
  decide +kernel
theorem c2154tr_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tr.values = true := by
  decide +kernel
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2154tl c2154tr (by decide +kernel) c2154tl_closed c2154tr_closed
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 3877435577
noncomputable def c2155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbcfd0ccb33203070c100c3c3030f0cfd
noncomputable def c2155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0fe33cbcf2f0fb0fe
noncomputable def c2155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2155tl c2155tr
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2155t⟩
theorem c2155tl_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tl.values = true := by
  decide +kernel
theorem c2155tr_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tr.values = true := by
  decide +kernel
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2155tl c2155tr (by decide +kernel) c2155tl_closed c2155tr_closed
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 5221435217
noncomputable def c2156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c304cfd00c3c300307cfd
noncomputable def c2156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003c0cff3cbc3e000f0cf
noncomputable def c2156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2156tl c2156tr
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2156t⟩
theorem c2156tl_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tl.values = true := by
  decide +kernel
theorem c2156tr_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tr.values = true := by
  decide +kernel
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2156tl c2156tr (by decide +kernel) c2156tl_closed c2156tr_closed
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 5285435217
noncomputable def c2157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332ccc8c3200cb032f0cb0c133f400100c3c300307cfd
noncomputable def c2157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3c003003fcf2fcc8cf2f0f80cf
noncomputable def c2157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2157tl c2157tr
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2157t⟩
theorem c2157tl_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157tl.values = true := by
  decide +kernel
theorem c2157tr_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157tr.values = true := by
  decide +kernel
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2157tl c2157tr (by decide +kernel) c2157tl_closed c2157tr_closed
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 5349435217
noncomputable def c2158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3230cbc320cc8cfdf3f40c100c3c30c304032
noncomputable def c2158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cf000c00f33cbcf2f0f80cf
noncomputable def c2158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2158tl c2158tr
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2158t⟩
theorem c2158tl_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158tl.values = true := by
  decide +kernel
theorem c2158tr_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158tr.values = true := by
  decide +kernel
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2158tl c2158tr (by decide +kernel) c2158tl_closed c2158tr_closed
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 5413435217
noncomputable def c2159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c304cfd00c3c300307cfd
noncomputable def c2159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003c0cff3cbc3e000f0cf
noncomputable def c2159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2159tl c2159tr
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2159t⟩
theorem c2159tl_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tl.values = true := by
  decide +kernel
theorem c2159tr_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tr.values = true := by
  decide +kernel
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2159tl c2159tr (by decide +kernel) c2159tl_closed c2159tr_closed
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 5541435217
noncomputable def c2160tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33332f0cc83332c0ccbf0fd00cc8c332f030700c130307f030000c3003000304f0fd
noncomputable def c2160tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cff033f000f3033c33cffc0fbf0f23c0fb30f2fccc830f23c3c80003
noncomputable def c2160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c2160tl c2160tr
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2160t⟩
theorem c2160tl_closed : every (GhostNGram.checkLocal c2160M c2160S 2) c2160tl.values = true := by
  decide +kernel
theorem c2160tr_closed : every (GhostNGram.checkLocal c2160M c2160S 2) c2160tr.values = true := by
  decide +kernel
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 2) c2160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c2160tl c2160tr (by decide +kernel) c2160tl_closed c2160tr_closed
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 5605435217
noncomputable def c2161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c320ccb032f3f403230c80c1c30400100c3c30c004cfd
noncomputable def c2161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3fc3e000ccf23ccbf32f3c800f
noncomputable def c2161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2161tl c2161tr
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2161t⟩
theorem c2161tl_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tl.values = true := by
  decide +kernel
theorem c2161tr_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tr.values = true := by
  decide +kernel
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2161tl c2161tr (by decide +kernel) c2161tl_closed c2161tr_closed
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 5669435217
noncomputable def c2162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332c0c8c32f0c8cfdf3f40c100c3c30c304032
noncomputable def c2162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3c003003fcf2fcc8cf2f0f80cf
noncomputable def c2162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2162tl c2162tr
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2162t⟩
theorem c2162tl_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tl.values = true := by
  decide +kernel
theorem c2162tr_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tr.values = true := by
  decide +kernel
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2162tl c2162tr (by decide +kernel) c2162tl_closed c2162tr_closed
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 5733435217
noncomputable def c2163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2f0fbf32ccc8f3233c8cfdf3f40c100c3c30c304332
noncomputable def c2163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3f00f303fc03c00cc03003fc0f
noncomputable def c2163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c2163tl c2163tr
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2163t⟩
theorem c2163tl_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tl.values = true := by
  decide +kernel
theorem c2163tr_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tr.values = true := by
  decide +kernel
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c2163tl c2163tr (by decide +kernel) c2163tl_closed c2163tr_closed
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 5925435217
noncomputable def c2164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf23ccbf320cc8cfdf3f733203f40c1c307c3000c0c3030070fd
noncomputable def c2164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc33c00f033c3cf3fcc3f3cfcfc3e00fb03e00cfff3
noncomputable def c2164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2164tl c2164tr
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2164t⟩
theorem c2164tl_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tl.values = true := by
  decide +kernel
theorem c2164tr_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164tr.values = true := by
  decide +kernel
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2164tl c2164tr (by decide +kernel) c2164tl_closed c2164tr_closed
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 5989435217
noncomputable def c2165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8c32f0c8332c304cfd00c3c300307cfd
noncomputable def c2165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cf00cc00f33cbcf2f0f80cf
noncomputable def c2165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2165tl c2165tr
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2165t⟩
theorem c2165tl_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165tl.values = true := by
  decide +kernel
theorem c2165tr_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165tr.values = true := by
  decide +kernel
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2165tl c2165tr (by decide +kernel) c2165tl_closed c2165tr_closed
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 6053435217
noncomputable def c2166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3233c8332ccc8f32c304cfd00c3c300307cfd
noncomputable def c2166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cff0cc00ff0f803330cc0cf
noncomputable def c2166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2166tl c2166tr
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2166t⟩
theorem c2166tl_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166tl.values = true := by
  decide +kernel
theorem c2166tr_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166tr.values = true := by
  decide +kernel
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2166tl c2166tr (by decide +kernel) c2166tl_closed c2166tr_closed
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 6245435217
noncomputable def c2167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c304cfd00c3c300307cfd
noncomputable def c2167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003c0cff3cbc3e00cf0cf
noncomputable def c2167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2167tl c2167tr
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2167t⟩
theorem c2167tl_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tl.values = true := by
  decide +kernel
theorem c2167tr_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tr.values = true := by
  decide +kernel
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2167tl c2167tr (by decide +kernel) c2167tl_closed c2167tr_closed
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 6309435217
noncomputable def c2168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2ccc8f32fcc8cfdf3f40c100c3c30c304332
noncomputable def c2168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cf00cc00ff3c8c3ef0f80cf
noncomputable def c2168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2168tl c2168tr
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2168t⟩
theorem c2168tl_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tl.values = true := by
  decide +kernel
theorem c2168tr_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tr.values = true := by
  decide +kernel
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2168tl c2168tr (by decide +kernel) c2168tl_closed c2168tr_closed
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 6373435217
noncomputable def c2169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fcf00f300fcc0033cc3c8f03e003ccc33200ccb0332c03040030fc0c000c13c3f430f2
noncomputable def c2169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3c0fcfc3f3c33cf00f3f03cfccf3c00cf0003f000f0ffcc0ff3c3fcccff3cffccc0cf
noncomputable def c2169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c2169tl c2169tr
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c2169t⟩
theorem c2169tl_closed : every (GhostNGram.checkLocal c2169M c2169S 2) c2169tl.values = true := by
  decide +kernel
theorem c2169tr_closed : every (GhostNGram.checkLocal c2169M c2169S 2) c2169tr.values = true := by
  decide +kernel
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 2) c2169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c2169tl c2169tr (by decide +kernel) c2169tl_closed c2169tr_closed
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 7717435237
noncomputable def c2170tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5d103de2cf28840f78b3c45103de2cf0f3ec77f8b03cfa3dfe2c1f3e8f7f8b07cfb1dfe2c00000f78b1c422800010326ba000040c3cd6000060000000001804510000060174400001807cd600006000004778b1c
noncomputable def c2170tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x422c01eff826ba477f444002c01eff826ba0f7f4449ae91de2cf108a0f7f44442291dfd111f35c778b3c5d111de2cf0f35c778b3ca2111de2cf1f358f78b3c42283de2cf26ba0f78b3c45111de2cf108a4778b3c
noncomputable def c2170tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045169670972) c2170tlll c2170tllr
noncomputable def c2170tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x451001ed1f0f35eff1a6c7cd7bfc69b1f358003a6ca210000e9b0f358003a6ca211bfc69b114b7e3bfe0a22df8eff826bb7e3bfe0002df8eff826bb007bfe0452c01eff8174b007bfe0422df8eff8174b7e3bfe0
noncomputable def c2170tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x42283dfd964f358f7f6597cd63dfd9651440f7f65900003dfd9668840f7f6595d103dfd9656f98003dad01e6000f6b50f98003dad4228000d8851447e3b47c5d11f8ed1f000000032019ae8000d8868f98003dad
noncomputable def c2170tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1598802080892) c2170tlrl c2170tlrr
noncomputable def c2170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2786092105696) c2170tll c2170tlr
noncomputable def c2170trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x43e600016380006fec38201e6000163a8f9eff1df543e7bfc77d56f9eff1df500000190e0a6ba477f6597cd71dfd96508a477f6595d111dfd964000477f659a2111dfd965144477f6593cd71dfd964079eff1df5
noncomputable def c2170trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x451e3dfe6ca8878f7f9b29ade3dfe6c80038f7f9b2421e000e6ca6b780039b2421e3dfe6c96f9efeceae01e7bfb3ab90f9efeceae4229bfb1e8800380039924511bfb1e897446fec7a29ae9bfb1e8a8f9efeceae
noncomputable def c2170trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1578803135886) c2170trll c2170trlr
noncomputable def c2170trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa3e601ed7f90f9807b5fe5be601ed7f9f35efec7d2a211bfb1f48f35efec7d201e601ed7f8f35806c7d25d1f1dfe6ca884006c7d29adf1dfe6c8003c77f9b2421f1dfe6ca887c77f9b2451f1dfe6c9f35806c7d2
noncomputable def c2170trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1747fe3bc4f9adff8ef13d147fe3bc4f421ff8ef13d747807bc4f000ff8ef13e887fe3bc4f9ade01ef13d087807bc4fa21e01ef13e8f9fe3b5fe43e7f8ed7f96f9fe3b5fe000e01ef13d147807bc4f
noncomputable def c2170trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32747271678) c2170trrl c2170trrr
noncomputable def c2170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599757351346) c2170trl c2170trr
noncomputable def c2170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661285361241) c2170tl c2170tr
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x11dfc7bffe3b00f7bfc40018000), (unpackWindows 18 3 5 0x26ba2114a3e6b7cd0f980f35d1e8a3e6b7d10f421ef9acf35ae88451144200038000), c2170t⟩
theorem c2170tlll_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170tlll.values = true := by
  decide +kernel
theorem c2170tllr_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170tllr.values = true := by
  decide +kernel
theorem c2170tll_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045169670972) c2170tlll c2170tllr (by decide +kernel) c2170tlll_closed c2170tllr_closed
theorem c2170tlrl_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170tlrl.values = true := by
  decide +kernel
theorem c2170tlrr_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170tlrr.values = true := by
  decide +kernel
theorem c2170tlr_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1598802080892) c2170tlrl c2170tlrr (by decide +kernel) c2170tlrl_closed c2170tlrr_closed
theorem c2170tl_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2786092105696) c2170tll c2170tlr (by decide +kernel) c2170tll_closed c2170tlr_closed
theorem c2170trll_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170trll.values = true := by
  decide +kernel
theorem c2170trlr_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170trlr.values = true := by
  decide +kernel
theorem c2170trl_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1578803135886) c2170trll c2170trlr (by decide +kernel) c2170trll_closed c2170trlr_closed
theorem c2170trrl_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170trrl.values = true := by
  decide +kernel
theorem c2170trrr_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170trrr.values = true := by
  decide +kernel
theorem c2170trr_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32747271678) c2170trrl c2170trrr (by decide +kernel) c2170trrl_closed c2170trrr_closed
theorem c2170tr_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599757351346) c2170trl c2170trr (by decide +kernel) c2170trl_closed c2170trr_closed
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 2) c2170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661285361241) c2170tl c2170tr (by decide +kernel) c2170tl_closed c2170tr_closed
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 7717435257
noncomputable def c2171tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0323c3f7f0fd30f0400c100f07c3c1ffc303f0c3fc33f00c000c3f03003c33c001
noncomputable def c2171tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cf0cf3cf3cf3c3fbf3f23c0fbf0fe0cfcbff320c3c83f3200cc80f323fcc8f3f2
noncomputable def c2171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2171tl c2171tr
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2171t⟩
theorem c2171tl_closed : every (GhostNGram.checkLocal c2171M c2171S 2) c2171tl.values = true := by
  decide +kernel
theorem c2171tr_closed : every (GhostNGram.checkLocal c2171M c2171S 2) c2171tr.values = true := by
  decide +kernel
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 2) c2171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2171tl c2171tr (by decide +kernel) c2171tl_closed c2171tr_closed
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 7717435277
noncomputable def c2172tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0c33c33cf0c0fc300f0c000c3f0303c0330f0c
noncomputable def c2172tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cbc032cc0c8f0fdffc3000c1c0307f0fd
noncomputable def c2172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65292) c2172tll c2172tlr
noncomputable def c2172trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fcb30f200fcbc33200ccb033230cc830f2
noncomputable def c2172trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3f30fef0fc8f03e0c3f833cf
noncomputable def c2172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c2172trl c2172trr
noncomputable def c2172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2172tl c2172tr
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2172t⟩
theorem c2172tll_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172tll.values = true := by
  decide +kernel
theorem c2172tlr_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172tlr.values = true := by
  decide +kernel
theorem c2172tl_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65292) c2172tll c2172tlr (by decide +kernel) c2172tll_closed c2172tlr_closed
theorem c2172trl_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172trl.values = true := by
  decide +kernel
theorem c2172trr_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172trr.values = true := by
  decide +kernel
theorem c2172tr_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c2172trl c2172trr (by decide +kernel) c2172trl_closed c2172trr_closed
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2172tl c2172tr (by decide +kernel) c2172tl_closed c2172tr_closed
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 7717435337
noncomputable def c2173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf333fcc3c33c0c0c33f0c0033cf0ffc033000c3c30fcc0c0c
noncomputable def c2173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcffffbf3ef3f83cf3fc833233c8ffd33f7cfdfff7c3e
noncomputable def c2173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2173tl c2173tr
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2173t⟩
theorem c2173tl_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tl.values = true := by
  decide +kernel
theorem c2173tr_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tr.values = true := by
  decide +kernel
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2173tl c2173tr (by decide +kernel) c2173tl_closed c2173tr_closed
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 7717435357
noncomputable def c2174tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x78b778a3c3c578a5fb81ff9e2974347fe78a5da81ff9800043401e28de28f00000f78a1c0001dde287000052f818000000000600f1580001807fe60001031ff980006a0
noncomputable def c2174tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x606438200018a10e0a2ffd2eddcd8bff4ba37362ff800ddcd00000190e08078d2fddad000fbc52f140006f142010000000c8040005f0320101e2000f6b62ff8008dcd
noncomputable def c2174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2197381805172) c2174tll c2174tlr
noncomputable def c2174trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf1781bbfe23c5f76eff88f17811bfe201e3dde1f48f17807bfe23c5f746ff880788f787d201e28de1f48003df0389201e34be16380038003892000fbc52248078b7787d2
noncomputable def c2174trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf1781bbc7f3c5f76ef1fcf17811bc7f000e01ef11c003dfbbc473c5f746f1fe2ffd2ed9ee8bff4bf67ba2ffd2e89ee8bfe000e7ba2ff80089ee8bfe00367b80006297c1f
noncomputable def c2174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037200768994) c2174trl c2174trr
noncomputable def c2174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346473870) c2174tl c2174tr
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 5 0x52fdbf7776ec0dddd1b023601efbbc377846f03de297c6297de294bb4006d2e800117c0c0018000), (unpackWindows 5 3 5 0x45ff01e278bc0038000), c2174t⟩
theorem c2174tll_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174tll.values = true := by
  decide +kernel
theorem c2174tlr_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174tlr.values = true := by
  decide +kernel
theorem c2174tl_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2197381805172) c2174tll c2174tlr (by decide +kernel) c2174tll_closed c2174tlr_closed
theorem c2174trl_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174trl.values = true := by
  decide +kernel
theorem c2174trr_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174trr.values = true := by
  decide +kernel
theorem c2174tr_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037200768994) c2174trl c2174trr (by decide +kernel) c2174trl_closed c2174trr_closed
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 2) c2174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346473870) c2174tl c2174tr (by decide +kernel) c2174tl_closed c2174tr_closed
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 7717435477
noncomputable def c2175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfd0304cfdf3f0f3cfcf3ffcf0f3cf0ffc033000c3c30fcc033c
noncomputable def c2175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcff3fbc3efcfbffe3fc8cf2f3c8332fff7c32fccbff2
noncomputable def c2175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2175tl c2175tr
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2175t⟩
theorem c2175tl_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tl.values = true := by
  decide +kernel
theorem c2175tr_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tr.values = true := by
  decide +kernel
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2175tl c2175tr (by decide +kernel) c2175tl_closed c2175tr_closed
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 7717435537
noncomputable def c2176tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf00fc3f3000c3c300cc00f0
noncomputable def c2176tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff00fc0cf0f3cfcf0cfc
noncomputable def c2176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2176tll c2176tlr
noncomputable def c2176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3fcfef0fbf3efff8cf2fff4332f3f40c10f04cfd3ff4ff2
noncomputable def c2176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2176tl c2176tr
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2176t⟩
theorem c2176tll_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tll.values = true := by
  decide +kernel
theorem c2176tlr_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tlr.values = true := by
  decide +kernel
theorem c2176tl_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2176tll c2176tlr (by decide +kernel) c2176tll_closed c2176tlr_closed
theorem c2176tr_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tr.values = true := by
  decide +kernel
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2176tl c2176tr (by decide +kernel) c2176tl_closed c2176tr_closed
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 7717435557
noncomputable def c2177t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3cff3e0cf3c3cf200cc830f23c0f8f0fd003040cc1fffc00030fc0c3f3f003cf0fffd
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2177t⟩
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 2) c2177t.values = true := by
  decide +kernel
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 7717435577
noncomputable def c2178tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f3f3000c3c300cc3cf0
noncomputable def c2178tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f7ffc3cf3f3cf3f00c1
noncomputable def c2178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c2178tll c2178tlr
noncomputable def c2178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cffe33fbcfefffbf3ef0f8f3e3fc833203c8cf230f80fe
noncomputable def c2178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2178tl c2178tr
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2178t⟩
theorem c2178tll_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tll.values = true := by
  decide +kernel
theorem c2178tlr_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tlr.values = true := by
  decide +kernel
theorem c2178tl_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c2178tll c2178tlr (by decide +kernel) c2178tll_closed c2178tlr_closed
theorem c2178tr_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tr.values = true := by
  decide +kernel
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2178tl c2178tr (by decide +kernel) c2178tl_closed c2178tr_closed
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 9125435217
noncomputable def c2179t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c30f23c0f80cc303cf4f0fd000c3f030003040332
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0xf0c0), c2179t⟩
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 2) c2179t.values = true := by
  decide +kernel
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 9381435217
noncomputable def c2180tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3d3c3f7fff0003040cc1fc3c3fcf0000c3f03000cc3f3f0
noncomputable def c2180tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3cff3e0330c33cf0f3c8f03e3fff403320c3c8f33e
noncomputable def c2180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2180tl c2180tr
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2180t⟩
theorem c2180tl_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180tl.values = true := by
  decide +kernel
theorem c2180tr_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180tr.values = true := by
  decide +kernel
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2180tl c2180tr (by decide +kernel) c2180tl_closed c2180tr_closed
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 9445435217
noncomputable def c2181tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x128a0805bb7d735cc80000000c805bb78075cc800000000600ed580001806dde01d7321b77d735cc8
noncomputable def c2181tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x190e08edbe6b9abd3b779ae6af4edb8eb9abd00003aca2740768003aad000f9aca2d4edd8eb9abd
noncomputable def c2181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77799937) c2181tll c2181tlr
noncomputable def c2181tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1db5cd65bc003807593701db5cd657c00056514033b779ac9f18076d651dca0001594647cedd8eb27c601db5946e88edb8eb27c6000f28a1a48000464438201da00016380038003692000f28c9a48edbe6b27c6
noncomputable def c2181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72369026) c2181tl c2181tr
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19ae475cd73500eb9ac87594a32aca328a00018000), (unpackWindows 5 3 5 0x1dbb3b6e03b40038000), c2181t⟩
theorem c2181tll_closed : every (GhostNGram.checkLocal c2181M c2181S 2) c2181tll.values = true := by
  decide +kernel
theorem c2181tlr_closed : every (GhostNGram.checkLocal c2181M c2181S 2) c2181tlr.values = true := by
  decide +kernel
theorem c2181tl_closed : every (GhostNGram.checkLocal c2181M c2181S 2) c2181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77799937) c2181tll c2181tlr (by decide +kernel) c2181tll_closed c2181tlr_closed
theorem c2181tr_closed : every (GhostNGram.checkLocal c2181M c2181S 2) c2181tr.values = true := by
  decide +kernel
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 2) c2181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72369026) c2181tl c2181tr (by decide +kernel) c2181tl_closed c2181tr_closed
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 9509435217
noncomputable def c2182t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c0cc30cf3cf03e0c3c83cf23fcf8fffd03cf4f0fdfffc00030fc0c3f3f0003040332
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2182t⟩
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182t.values = true := by
  decide +kernel
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 9573435217
noncomputable def c2183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3f4f3fd03cf7fff000304f0fdff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c2183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c03030000c0c030330cfc3e3ccf83cf200cc830f23c0f8ff3e
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2183t⟩
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183tl.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183tr.values = true := by
  decide +kernel
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 9765435217
noncomputable def c2184tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x13a10e08004eef47cd00000190e08edeeefbbc5000fbbd26d4ede8efbbc500123bd1f340000ef499d000149d080400051f82016f637ddf74000000001803b560000601bd88077dd00000000c8040768003bad
noncomputable def c2184tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x76df77a7700017a3f09c0038077a3700017a4d20c076de93ed201db7a3fb880005e93a1f3b7a3bd2338ede8ef48be3b7bbbd22f8003d27469201da00016380038003692000f47e1a48edeeef48ce
noncomputable def c2184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66077570) c2184tl c2184tr
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xddf63bee8fc5f7700efbbd077a5274bd277a3c0018000), (unpackWindows 4 3 5 0x3b7a03b40038000), c2184t⟩
theorem c2184tl_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tl.values = true := by
  decide +kernel
theorem c2184tr_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tr.values = true := by
  decide +kernel
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66077570) c2184tl c2184tr (by decide +kernel) c2184tl_closed c2184tr_closed
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
