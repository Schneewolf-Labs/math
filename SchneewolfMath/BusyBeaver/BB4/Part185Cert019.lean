import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c2268M : Machine 4 := unpackMachine4 6227367497
noncomputable def c2268t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3ccff30c03cc03300f380fce30fcc3ff10c3c40cf1033f0003003cc000fc003c403c2
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2268t⟩
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 2) c2268t.values = true := by
  decide +kernel
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 6233767497
noncomputable def c2269tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff00fcc3f03f000c00f0c3c33f0
noncomputable def c2269tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc08ff10c083f103c70f133c73f1
noncomputable def c2269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2269tll c2269tlr
noncomputable def c2269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3cfcf3f0cf303c0cf333c00f00cf0330f383c2cf08fc2cf3b00f
noncomputable def c2269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2269tl c2269tr
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2269t⟩
theorem c2269tll_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tll.values = true := by
  decide +kernel
theorem c2269tlr_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tlr.values = true := by
  decide +kernel
theorem c2269tl_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2269tll c2269tlr (by decide +kernel) c2269tll_closed c2269tlr_closed
theorem c2269tr_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tr.values = true := by
  decide +kernel
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2269tl c2269tr (by decide +kernel) c2269tl_closed c2269tr_closed
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 6236967497
noncomputable def c2270t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3ccff30c03c0f3303f38c03330fcc03c2033c43ff1003c40030003f00cfc0c3c403ce
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2270t⟩
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270t.values = true := by
  decide +kernel
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 6243367497
noncomputable def c2271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ffff83fe3ffb033f3c40f133c4cfc00c00fcf3f03c2
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2271t⟩
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271t.values = true := by
  decide +kernel
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 6249767497
noncomputable def c2272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303fffec0cc3fe33fbcfe3ff83c2f3c7c0203c4030c0c00fc33c7c3e
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2272t⟩
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272t.values = true := by
  decide +kernel
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 6252967497
noncomputable def c2273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333f00f303c0330ffb3fec0cf3c233c43c203c403003f30fcc3c4fc2
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2273t⟩
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273t.values = true := by
  decide +kernel
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 6259367497
noncomputable def c2274tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xd3d540272d9e8019fa4e5b37e47e9fa4e5b37e433d540272d9e8000000272d99800000000001800000600003794000064e5b37947aa9a000097e4
noncomputable def c2274tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xcfcb679d2a7aa9000009cd9000000006530200000cb6653027e9ea4e5b3cd1000004e5b3281000cf00009ca9019ea4e5b3cd15534f00009cd9
noncomputable def c2274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12929) c2274tll c2274tlr
noncomputable def c2274trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xcf0000050f019ea00000483a69f600000483552160000048333d5400139d42d3f4fcb679d2a00006001396be7aa9a001396bed3d5400139d42
noncomputable def c2274trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xd3d5400009867d3f4f0272d54f33d5400009867000cf0272d54f7aa9000000b27019ea00139a377e9ea00139a3733f4f0272d54f
noncomputable def c2274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1498973651077927) c2274trl c2274trr
noncomputable def c2274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 914036877663530) c2274tl c2274tr
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 5 0x1394e5b30272d000090000300000), (unpackWindows 14 4 5 0x7aa9a7e9fa019fad3d5433d547aa905534fd3f4f33f4f000cf7e9ea019ea0000600000), c2274t⟩
theorem c2274tll_closed : every (GhostNGram.checkLocal c2274M c2274S 3) c2274tll.values = true := by
  decide +kernel
theorem c2274tlr_closed : every (GhostNGram.checkLocal c2274M c2274S 3) c2274tlr.values = true := by
  decide +kernel
theorem c2274tl_closed : every (GhostNGram.checkLocal c2274M c2274S 3) c2274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12929) c2274tll c2274tlr (by decide +kernel) c2274tll_closed c2274tlr_closed
theorem c2274trl_closed : every (GhostNGram.checkLocal c2274M c2274S 3) c2274trl.values = true := by
  decide +kernel
theorem c2274trr_closed : every (GhostNGram.checkLocal c2274M c2274S 3) c2274trr.values = true := by
  decide +kernel
theorem c2274tr_closed : every (GhostNGram.checkLocal c2274M c2274S 3) c2274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1498973651077927) c2274trl c2274trr (by decide +kernel) c2274trl_closed c2274trr_closed
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 3) c2274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 914036877663530) c2274tl c2274tr (by decide +kernel) c2274tl_closed c2274tr_closed
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 6262567497
noncomputable def c2275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c2cf0b3f133c43f13fc73fc03c70fc00c00fc0ff30f1
noncomputable def c2275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf033f0cf0f3c00fc03c0330ffb3fec0ccc0f
noncomputable def c2275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2275tl c2275tr
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2275t⟩
theorem c2275tl_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tl.values = true := by
  decide +kernel
theorem c2275tr_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tr.values = true := by
  decide +kernel
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2275tl c2275tr (by decide +kernel) c2275tl_closed c2275tr_closed
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 6265767497
noncomputable def c2276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f083fe33c43c2cf0b3fc03c70fc00c00fc0ff30f1
noncomputable def c2276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3f0cf333c3cfc03cc0f00cf033003c0cf
noncomputable def c2276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c2276tl c2276tr
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2276t⟩
theorem c2276tl_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tl.values = true := by
  decide +kernel
theorem c2276tr_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tr.values = true := by
  decide +kernel
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c2276tl c2276tr (by decide +kernel) c2276tl_closed c2276tr_closed
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 6268967497
noncomputable def c2277tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xcf00009ca97e9fa4e5b37e40000000003281000004e5b32817da9a000097e400000000001800000600003794000064e5b3794019fa4e5b37e4
noncomputable def c2277tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xd3ed400139d4200006001396be7da9a001396be33ed400139d4200000000653027e9f64e5b3cd1b534f00009cd97da9000009cd900000cb665302
noncomputable def c2277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 28545667251409) c2277tll c2277tlr
noncomputable def c2277trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x7da9000000b27000cf0000050f000000272d99bb534f00000b27a69f60000048333f4fcb679d5ad3f4fcb679d5a019ea00000483b521600000483
noncomputable def c2277trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xd3ed40272d9ebd3ed40000986733ed40272d9ebd3f4f0272db4f7e9f600139a37000cf0272db4f33f4f0272db4f33ed400009867
noncomputable def c2277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 28544353933879) c2277trl c2277trr
noncomputable def c2277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 892470795610) c2277tl c2277tr
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 5 0x1394e5b30272d000090000300000), (unpackWindows 14 4 5 0x7da9a7e9fa019fa7e9f6019f6d3ed433ed47da90b534fd3f4f33f4f000cf0000600000), c2277t⟩
theorem c2277tll_closed : every (GhostNGram.checkLocal c2277M c2277S 3) c2277tll.values = true := by
  decide +kernel
theorem c2277tlr_closed : every (GhostNGram.checkLocal c2277M c2277S 3) c2277tlr.values = true := by
  decide +kernel
theorem c2277tl_closed : every (GhostNGram.checkLocal c2277M c2277S 3) c2277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 28545667251409) c2277tll c2277tlr (by decide +kernel) c2277tll_closed c2277tlr_closed
theorem c2277trl_closed : every (GhostNGram.checkLocal c2277M c2277S 3) c2277trl.values = true := by
  decide +kernel
theorem c2277trr_closed : every (GhostNGram.checkLocal c2277M c2277S 3) c2277trr.values = true := by
  decide +kernel
theorem c2277tr_closed : every (GhostNGram.checkLocal c2277M c2277S 3) c2277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 28544353933879) c2277trl c2277trr (by decide +kernel) c2277trl_closed c2277trr_closed
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 3) c2277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 892470795610) c2277tl c2277tr (by decide +kernel) c2277tl_closed c2277tr_closed
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 6294567497
noncomputable def c2278tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f310ff33fc0cc733c03f303c00c003c0cf30fc
noncomputable def c2278tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cecf38fc2033b0ce33083c2c3c40c2c30b3c2
noncomputable def c2278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2278tll c2278tlr
noncomputable def c2278trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcf0f333cc3f3ccccf33c0ccc330ccc0f3
noncomputable def c2278trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3f0cf333c3cfcc3cf0fc03cc0f0c3c0cf
noncomputable def c2278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2278trl c2278trr
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2278t⟩
theorem c2278tll_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tll.values = true := by
  decide +kernel
theorem c2278tlr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tlr.values = true := by
  decide +kernel
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2278tll c2278tlr (by decide +kernel) c2278tll_closed c2278tlr_closed
theorem c2278trl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278trl.values = true := by
  decide +kernel
theorem c2278trr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278trr.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2278trl c2278trr (by decide +kernel) c2278trl_closed c2278trr_closed
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 6326567497
noncomputable def c2279tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43fccff00fc00c003cc0f30fc
noncomputable def c2279tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf08cc20f080c20fc73f13fc70c2
noncomputable def c2279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2279tll c2279tlr
noncomputable def c2279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3cfcf3f0cf303c0cf333c00fc0ccc33cff80fec3f83fe00cf00f
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2279t⟩
theorem c2279tll_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tll.values = true := by
  decide +kernel
theorem c2279tlr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tlr.values = true := by
  decide +kernel
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2279tll c2279tlr (by decide +kernel) c2279tll_closed c2279tlr_closed
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tr.values = true := by
  decide +kernel
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 7756967497
noncomputable def c2280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c73fc03c70fcccf00fc0ff303ccfc003cccc0030c0c0330c3c033c
noncomputable def c2280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cccf0f3cf0f3f0cc0f033cf03cf38c033f08ff10f0b3c20f38cc3
noncomputable def c2280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2280tl c2280tr
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2280t⟩
theorem c2280tl_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tl.values = true := by
  decide +kernel
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tr.values = true := by
  decide +kernel
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 7763367497
noncomputable def c2281tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c40c3c003f00cfc30fc0cff0000c0c03003cc0003c
noncomputable def c2281tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f0c00c3f030c03c03ce033c43ff100f080fce
noncomputable def c2281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c2281tl c2281tr
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2281t⟩
theorem c2281tl_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281tl.values = true := by
  decide +kernel
theorem c2281tr_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281tr.values = true := by
  decide +kernel
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 2) c2281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c2281tl c2281tr (by decide +kernel) c2281tl_closed c2281tr_closed
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 7766567497
noncomputable def c2282tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c00f303c0cf30f000c3030ccc33f0
noncomputable def c2282tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13cc40f1c3c4331c3f03fccff3331
noncomputable def c2282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2282tll c2282tlr
noncomputable def c2282trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ce3f080cec3383c2030b0c2330b3c2
noncomputable def c2282trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333cfc3300cf03330cc0f
noncomputable def c2282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c2282trl c2282trr
noncomputable def c2282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2282tl c2282tr
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2282t⟩
theorem c2282tll_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tll.values = true := by
  decide +kernel
theorem c2282tlr_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tlr.values = true := by
  decide +kernel
theorem c2282tl_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2282tll c2282tlr (by decide +kernel) c2282tll_closed c2282tlr_closed
theorem c2282trl_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282trl.values = true := by
  decide +kernel
theorem c2282trr_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282trr.values = true := by
  decide +kernel
theorem c2282tr_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c2282trl c2282trr (by decide +kernel) c2282trl_closed c2282trr_closed
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2282tl c2282tr (by decide +kernel) c2282tl_closed c2282tr_closed
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 7772967497
noncomputable def c2283tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f33f000f30f000c303003c03f0
noncomputable def c2283tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c43fcccf00fcc3f33fc
noncomputable def c2283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c2283tll c2283tlr
noncomputable def c2283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333ccc3cc0cf033f0cc030f3b3cecf0b3f13fc43c23f08303
noncomputable def c2283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2283tl c2283tr
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2283t⟩
theorem c2283tll_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tll.values = true := by
  decide +kernel
theorem c2283tlr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tlr.values = true := by
  decide +kernel
theorem c2283tl_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c2283tll c2283tlr (by decide +kernel) c2283tll_closed c2283tlr_closed
theorem c2283tr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tr.values = true := by
  decide +kernel
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2283tl c2283tr (by decide +kernel) c2283tl_closed c2283tr_closed
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 7798567497
noncomputable def c2284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f133c73fcc3f03fc03c433cccf003c00c3030c0f00fc
noncomputable def c2284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cfc3300ccc3303cfc20ff83c2cfc4ff1cf0b3fe
noncomputable def c2284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2284tl c2284tr
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2284t⟩
theorem c2284tl_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tl.values = true := by
  decide +kernel
theorem c2284tr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tr.values = true := by
  decide +kernel
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2284tl c2284tr (by decide +kernel) c2284tl_closed c2284tr_closed
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 7804967497
noncomputable def c2285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f133c73fcc3f03fc03c433cccf003c00c3030c0f00fc
noncomputable def c2285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfcf0cfc3303cc03330c3fecf08fc2cff83c3
noncomputable def c2285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2285tl c2285tr
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2285t⟩
theorem c2285tl_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tl.values = true := by
  decide +kernel
theorem c2285tr_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tr.values = true := by
  decide +kernel
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2285tl c2285tr (by decide +kernel) c2285tl_closed c2285tr_closed
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 7808167497
noncomputable def c2286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc0fcf08cc20f08fc203c70fcc0c703c00c003c03f30f1
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2286t⟩
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286t.values = true := by
  decide +kernel
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 7872167497
noncomputable def c2287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03303f3c2c0083c23f0b0fc03c703c00c003c03f30f1
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2287t⟩
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287t.values = true := by
  decide +kernel
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 7936167497
noncomputable def c2288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc0f000f3c23f0b003c3c70fc03c703c00c003c03f03c2
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2288t⟩
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288t.values = true := by
  decide +kernel
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 8384199497
noncomputable def c2289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300f303cc3333343c2003c0fc03c7c3000c0c3000f00cd
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2289t⟩
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  decide +kernel
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 8384215497
noncomputable def c2290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3c00c3c3000f033c
noncomputable def c2290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303ccf3f3ccc333337ccd0f0bc33
noncomputable def c2290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2290tl c2290tr
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2290t⟩
theorem c2290tl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tl.values = true := by
  decide +kernel
theorem c2290tr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tr.values = true := by
  decide +kernel
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2290tl c2290tr (by decide +kernel) c2290tl_closed c2290tr_closed
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 8384223497
noncomputable def c2291tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf0c3cf0f033cf3c3ff000c3c30fcc003c
noncomputable def c2291tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34c0df03430d00c40f1f3f03fcfff000d
noncomputable def c2291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2291tll c2291tlr
noncomputable def c2291trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333ccc33f0ccf33ff340c23337ccd3f343c2
noncomputable def c2291trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff03cf0f3fcfff3303ff0f
noncomputable def c2291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2291trl c2291trr
noncomputable def c2291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2291tl c2291tr
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2291t⟩
theorem c2291tll_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tll.values = true := by
  decide +kernel
theorem c2291tlr_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tlr.values = true := by
  decide +kernel
theorem c2291tl_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2291tll c2291tlr (by decide +kernel) c2291tll_closed c2291tlr_closed
theorem c2291trl_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291trl.values = true := by
  decide +kernel
theorem c2291trr_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291trr.values = true := by
  decide +kernel
theorem c2291tr_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2291trl c2291trr (by decide +kernel) c2291trl_closed c2291trr_closed
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2291tl c2291tr (by decide +kernel) c2291tl_closed c2291tr_closed
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 8384239497
noncomputable def c2292tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c00f0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c2292tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd03c4ccdf3343fcfcf00fcf3f3ffc
noncomputable def c2292tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2292tll c2292tlr
noncomputable def c2292trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccf330f08c33f0cff33
noncomputable def c2292trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c2292tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2292trl c2292trr
noncomputable def c2292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2292tl c2292tr
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2292t⟩
theorem c2292tll_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tll.values = true := by
  decide +kernel
theorem c2292tlr_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tlr.values = true := by
  decide +kernel
theorem c2292tl_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2292tll c2292tlr (by decide +kernel) c2292tll_closed c2292tlr_closed
theorem c2292trl_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292trl.values = true := by
  decide +kernel
theorem c2292trr_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292trr.values = true := by
  decide +kernel
theorem c2292tr_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2292trl c2292trr (by decide +kernel) c2292trl_closed c2292trr_closed
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2292tl c2292tr (by decide +kernel) c2292tl_closed c2292tr_closed
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 8384295497
noncomputable def c2293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3f3c03f03fcf0f033c00c3c3000f0f3c
noncomputable def c2293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcf3303cccf30cfc3333f7cfd0f08cf3
noncomputable def c2293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2293tl c2293tr
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2293t⟩
theorem c2293tl_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tl.values = true := by
  decide +kernel
theorem c2293tr_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tr.values = true := by
  decide +kernel
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2293tl c2293tr (by decide +kernel) c2293tl_closed c2293tr_closed
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 8384303497
noncomputable def c2294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f43f133f7ffcf3f03fc03c7f3c0cf0f3c30f0030f0c003cf0f00fc
noncomputable def c2294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03fff3303cccff3cfc3333cc3c23ff7ffd30ccff3
noncomputable def c2294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2294tl c2294tr
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2294t⟩
theorem c2294tl_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294tl.values = true := by
  decide +kernel
theorem c2294tr_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294tr.values = true := by
  decide +kernel
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2294tl c2294tr (by decide +kernel) c2294tl_closed c2294tr_closed
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 8384319497
noncomputable def c2295tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cffc003c30f3f3000c3c300cc3cf0
noncomputable def c2295tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfff00f133f7cfc3cf3f3c03f03fc
noncomputable def c2295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c2295tll c2295tlr
noncomputable def c2295trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fccccf3f3cfc33fff43c230ccf33
noncomputable def c2295trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3ff0f303fc0f3c3cccf
noncomputable def c2295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2295trl c2295trr
noncomputable def c2295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2295tl c2295tr
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2295t⟩
theorem c2295tll_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tll.values = true := by
  decide +kernel
theorem c2295tlr_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tlr.values = true := by
  decide +kernel
theorem c2295tl_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c2295tll c2295tlr (by decide +kernel) c2295tll_closed c2295tlr_closed
theorem c2295trl_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295trl.values = true := by
  decide +kernel
theorem c2295trr_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295trr.values = true := by
  decide +kernel
theorem c2295tr_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2295trl c2295trr (by decide +kernel) c2295trl_closed c2295trr_closed
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2295tl c2295tr (by decide +kernel) c2295tl_closed c2295tr_closed
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 8451367497
noncomputable def c2296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0f3f083c2cf08cce03c70fcf0c703c00c003c03f30f1
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2296t⟩
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  decide +kernel
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 8457767497
noncomputable def c2297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303ccce30ccfc20f0b3c2c03b0f1f0c40f103f003000f303cc3f0002
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2297t⟩
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297t.values = true := by
  decide +kernel
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 8473767497
noncomputable def c2298tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf13cfc4f0f13c0c400f1033c40c3c003f00f30000c00330000f00cfc
noncomputable def c2298tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0fc3c3f330c0cc33330c03c30ce0cf38030e0300803c203c383fce
noncomputable def c2298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2298tl c2298tr
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2298t⟩
theorem c2298tl_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tl.values = true := by
  decide +kernel
theorem c2298tr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tr.values = true := by
  decide +kernel
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2298tl c2298tr (by decide +kernel) c2298tl_closed c2298tr_closed
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 8476967497
noncomputable def c2299tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff13f3c4f3f1003c4f3313fcc4f0f13c0c400fc033f0003c000c00c30030f0fc31
noncomputable def c2299tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3c3f0f00c3c300f0f03c330f0cccc30330f0cc33ce0c3383cce0ff383f33
noncomputable def c2299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2299tl c2299tr
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2299t⟩
theorem c2299tl_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tl.values = true := by
  decide +kernel
theorem c2299tr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tr.values = true := by
  decide +kernel
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2299tl c2299tr (by decide +kernel) c2299tl_closed c2299tr_closed
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 8483367497
noncomputable def c2300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0ccc0f33fbcfe30cfc3103c7c3c00c003c03f03c2
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2300t⟩
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  decide +kernel
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 8489767497
noncomputable def c2301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203c4cf1f3c40fc00c303000f3c31
noncomputable def c2301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fffe30cc3fef0f8cfef3f8ffe
noncomputable def c2301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2301tl c2301tr
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2301t⟩
theorem c2301tl_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tl.values = true := by
  decide +kernel
theorem c2301tr_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tr.values = true := by
  decide +kernel
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2301tl c2301tr (by decide +kernel) c2301tl_closed c2301tr_closed
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 8492967497
noncomputable def c2302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f30cccfef3fbc3303c40fcf0c4c3c00c003cf0f03c2
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2302t⟩
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  decide +kernel
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 8508967497
noncomputable def c2303tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc4f031003c40cf1030f000fc000c00f30000f00cfc
noncomputable def c2303tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0c03c3f0f00f3c303300f0830fe0fff83f33
noncomputable def c2303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2303tl c2303tr
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2303t⟩
theorem c2303tl_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303tl.values = true := by
  decide +kernel
theorem c2303tr_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303tr.values = true := by
  decide +kernel
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2303tl c2303tr (by decide +kernel) c2303tl_closed c2303tr_closed
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 8531367497
noncomputable def c2304tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c400f13c3c7ff3c0fcf0ff3c003f3f33c0ccf0f33c3c0f00030f00c0003cfc0f00f3c
noncomputable def c2304tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03cf3f3fcfcff0f3fc0ccf0f30cfcff3ce0cf38f3ce3c33bf00200f0bf00efc3383033
noncomputable def c2304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c2304tl c2304tr
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2304t⟩
theorem c2304tl_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304tl.values = true := by
  decide +kernel
theorem c2304tr_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304tr.values = true := by
  decide +kernel
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c2304tl c2304tr (by decide +kernel) c2304tl_closed c2304tr_closed
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 8540967497
noncomputable def c2305tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcbd800399932f639d678400000032815ef001ceb617bc4eb3ad800016644a040004ecc898000c00216f00030003794000000006017b30000180000d6645e5000359885bc
noncomputable def c2305tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3567662f019f3b3111c065ceccda3019e000103c0658000da3000c39d98bccbdd676c32019601cedb8000322530232f60000c08000006530232f639db0c8065ceb3b6e
noncomputable def c2305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 875592899041) c2305tl c2305tr
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b3b0e76acea39d67598073b3233b300018000), (unpackWindows 4 3 5 0x32f6032c0030000), c2305t⟩
theorem c2305tl_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tl.values = true := by
  decide +kernel
theorem c2305tr_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tr.values = true := by
  decide +kernel
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 875592899041) c2305tl c2305tr (by decide +kernel) c2305tl_closed c2305tr_closed
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 8547367497
noncomputable def c2306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4cfcf3f00f130f3c3c00c303000f00fc
noncomputable def c2306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30cfc33303cffef0083c20ffbffe
noncomputable def c2306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2306tl c2306tr
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2306t⟩
theorem c2306tl_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306tl.values = true := by
  decide +kernel
theorem c2306tr_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306tr.values = true := by
  decide +kernel
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2306tl c2306tr (by decide +kernel) c2306tl_closed c2306tr_closed
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 8563367497
noncomputable def c2307tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cf0f033c3cf003c00c30300fc0c3c
noncomputable def c2307tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f103c4cf1f3c4ffc33f3cfc0ff3ffc
noncomputable def c2307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2307tll c2307tlr
noncomputable def c2307trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3fff8c33f0cc3fe0f0bc3ef3f8ffe
noncomputable def c2307trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f3fcfff3303cccf
noncomputable def c2307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2307trl c2307trr
noncomputable def c2307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2307tl c2307tr
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2307t⟩
theorem c2307tll_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tll.values = true := by
  decide +kernel
theorem c2307tlr_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tlr.values = true := by
  decide +kernel
theorem c2307tl_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2307tll c2307tlr (by decide +kernel) c2307tll_closed c2307tlr_closed
theorem c2307trl_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307trl.values = true := by
  decide +kernel
theorem c2307trr_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307trr.values = true := by
  decide +kernel
theorem c2307tr_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2307trl c2307trr (by decide +kernel) c2307trl_closed c2307trr_closed
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2307tl c2307tr (by decide +kernel) c2307tl_closed c2307tr_closed
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 8572967497
noncomputable def c2308tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0xc5180863630000d71918d8c0000180800000000c5013638000d23590d8e00035d97400001d3951404000600028d4436380025e34d0d8e001b78d3400019d39544500000000003003631800000c0000060000d11400001774e5460000674e28d44
noncomputable def c2308tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x8e034001b7a3e380d0006e37b8e03400097a3e38190000d25f8e03400038d2c01915dd38a578e03400098dec018d5dd3a32b006440000283c018d0000232b80d8c00006dba03630000090e80d8c00006c9863630d77603a0063400d7763800060d774e37
noncomputable def c2308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 961627650) c2308tl c2308tr
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0xd774001b0035dd3955dd3800090000c0000), (unpackWindows 6 3 6 0x18d8cd8e08e034018d000180000), c2308t⟩
theorem c2308tl_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tl.values = true := by
  decide +kernel
theorem c2308tr_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tr.values = true := by
  decide +kernel
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 961627650) c2308tl c2308tr (by decide +kernel) c2308tl_closed c2308tr_closed
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 8960175497
noncomputable def c2309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf08c0f03c403003f000d
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2309t⟩
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  decide +kernel
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 9152183497
noncomputable def c2310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340f1c3c70fc00c003c03f0031
noncomputable def c2310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cfc2300c3c2c0080c2c30b3c2
noncomputable def c2310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2310tl c2310tr
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2310t⟩
theorem c2310tl_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tl.values = true := by
  decide +kernel
theorem c2310tr_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tr.values = true := by
  decide +kernel
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2310tl c2310tr (by decide +kernel) c2310tl_closed c2310tr_closed
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 9216183497
noncomputable def c2311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d03c70f100370fc00c003c03f0031
noncomputable def c2311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f003300cfc2c3083c2cf08003
noncomputable def c2311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2311tl c2311tr
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2311t⟩
theorem c2311tl_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tl.values = true := by
  decide +kernel
theorem c2311tr_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tr.values = true := by
  decide +kernel
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2311tl c2311tr (by decide +kernel) c2311tl_closed c2311tr_closed
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 8960191497
noncomputable def c2312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00083c203c403003f000d
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2312t⟩
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312t.values = true := by
  decide +kernel
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 9024199497
noncomputable def c2313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0f0800303c403003f000d
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2313t⟩
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313t.values = true := by
  decide +kernel
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 9088199497
noncomputable def c2314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3703103c70f103f30fc00c003cc0f0031
noncomputable def c2314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3f08003300c3c2030b0c2330b3c2
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2314t⟩
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tl.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tr.values = true := by
  decide +kernel
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 9152199497
noncomputable def c2315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c2000c00d00c00fc03c4002
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2315t⟩
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315t.values = true := by
  decide +kernel
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 9216199497
noncomputable def c2316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0f0800303c403003f000d
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2316t⟩
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316t.values = true := by
  decide +kernel
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 9472199497
noncomputable def c2317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c2000c00d00c00fc03c4002
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2317t⟩
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317t.values = true := by
  decide +kernel
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 8960215497
noncomputable def c2318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf08c0f03c403003f000d
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2318t⟩
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318t.values = true := by
  decide +kernel
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 9088223497
noncomputable def c2319t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f0c00f3003cc30800c20c30803c2003c40031300c4c03c000c0003c003f0000d
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c2319t⟩
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319t.values = true := by
  decide +kernel
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 9216223497
noncomputable def c2320tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xdc003400f1c00c4c031c03c400fcc03f3003c000c0003c300f00031
noncomputable def c2320tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330030c03cc0030000f00030c00c03c2c0f0830c2c0308c0c2cc308c3c2
noncomputable def c2320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c2320tl c2320tr
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c2320t⟩
theorem c2320tl_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tl.values = true := by
  decide +kernel
theorem c2320tr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tr.values = true := by
  decide +kernel
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c2320tl c2320tr (by decide +kernel) c2320tl_closed c2320tr_closed
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 9664223497
noncomputable def c2321tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c0cf3f3cf3c3ff000c3c30fcc003c
noncomputable def c2321tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37c0d0c34f0d03c400d0ff3ffc00c4c0d
noncomputable def c2321tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2321tll c2321tlr
noncomputable def c2321trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfc333ccff3303083c2f334fcdff34c33
noncomputable def c2321trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff03cf0f3fcfff3303ff0f
noncomputable def c2321tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2321trl c2321trr
noncomputable def c2321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2321tl c2321tr
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2321t⟩
theorem c2321tll_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tll.values = true := by
  decide +kernel
theorem c2321tlr_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tlr.values = true := by
  decide +kernel
theorem c2321tl_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2321tll c2321tlr (by decide +kernel) c2321tll_closed c2321tlr_closed
theorem c2321trl_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321trl.values = true := by
  decide +kernel
theorem c2321trr_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321trr.values = true := by
  decide +kernel
theorem c2321tr_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2321trl c2321trr (by decide +kernel) c2321trl_closed c2321trr_closed
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2321tl c2321tr (by decide +kernel) c2321tl_closed c2321tr_closed
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 9856223497
noncomputable def c2322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33303c0c20f08c3300c40f100c003c03f000d
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2322t⟩
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322t.values = true := by
  decide +kernel
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 8960231497
noncomputable def c2323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00083c203c403003f000d
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2323t⟩
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323t.values = true := by
  decide +kernel
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 9024239497
noncomputable def c2324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0f0800303c403003f000d
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2324t⟩
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324t.values = true := by
  decide +kernel
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 9088239497
noncomputable def c2325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3703103c70f103f30fc00c003cc0f0031
noncomputable def c2325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c003c00cc030f0b3c2030b0c23308fc2
noncomputable def c2325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2325tl c2325tr
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2325t⟩
theorem c2325tl_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325tl.values = true := by
  decide +kernel
theorem c2325tr_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325tr.values = true := by
  decide +kernel
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2325tl c2325tr (by decide +kernel) c2325tl_closed c2325tr_closed
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 9152239497
noncomputable def c2326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c2000c00d00c00fc03c4002
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2326t⟩
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326t.values = true := by
  decide +kernel
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 9216239497
noncomputable def c2327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0f0800303c403003f000d
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2327t⟩
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  decide +kernel
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 9472239497
noncomputable def c2328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c2000c00d00c00fc03c4002
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2328t⟩
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  decide +kernel
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 9664239497
noncomputable def c2329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd03f03fc03c4cf000c0c303cc0ff0
noncomputable def c2329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333c03303343cd0f08333
noncomputable def c2329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2329tl c2329tr
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2329t⟩
theorem c2329tl_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tl.values = true := by
  decide +kernel
theorem c2329tr_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tr.values = true := by
  decide +kernel
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2329tl c2329tr (by decide +kernel) c2329tl_closed c2329tr_closed
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 9856239497
noncomputable def c2330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00ccc33f0cc00d00c00fc03c43c2
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2330t⟩
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  decide +kernel
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 9152255497
noncomputable def c2331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f40fc00c0c3030f30fc
noncomputable def c2331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303ffc2f00f3c2c3f70020f08fc2
noncomputable def c2331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2331tl c2331tr
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2331t⟩
theorem c2331tl_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tl.values = true := by
  decide +kernel
theorem c2331tr_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tr.values = true := by
  decide +kernel
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2331tl c2331tr (by decide +kernel) c2331tl_closed c2331tr_closed
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 9216255497
noncomputable def c2332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f40fc00c0c3030f30fc
noncomputable def c2332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f000f003f00cfc2c3f43c2cf0bfc2
noncomputable def c2332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2332tl c2332tr
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2332t⟩
theorem c2332tl_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tl.values = true := by
  decide +kernel
theorem c2332tr_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tr.values = true := by
  decide +kernel
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2332tl c2332tr (by decide +kernel) c2332tl_closed c2332tr_closed
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 9536255497
noncomputable def c2333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fd0f0bc0303f00f100c0c3030f003d
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2333t⟩
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  decide +kernel
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 10176255497
noncomputable def c2334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d03c4cfcf3f003df0f3cf030f3c3000c0c3033c00fc
noncomputable def c2334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303c3c2f0cfc0f3ff7cfd0ff40fd3cf7f3d33f7ffd
noncomputable def c2334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2334tl c2334tr
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2334t⟩
theorem c2334tl_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tl.values = true := by
  decide +kernel
theorem c2334tr_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tr.values = true := by
  decide +kernel
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2334tl c2334tr (by decide +kernel) c2334tl_closed c2334tr_closed
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 8966663497
noncomputable def c2335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c203380f100c00fc30c403d
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2335t⟩
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  decide +kernel
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 8969863497
noncomputable def c2336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3c200380ce03c403d00c00fc30c4002
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2336t⟩
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  decide +kernel
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 8979463497
noncomputable def c2337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3c03d0f080ce30c4f3100c033003f00f1
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2337t⟩
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  decide +kernel
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 8985863497
noncomputable def c2338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f130c40f133c40fc00c00f00fc03fc
noncomputable def c2338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0f38c0f333c3c200f433d0c080ce
noncomputable def c2338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2338tl c2338tr
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2338t⟩
theorem c2338tl_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tl.values = true := by
  decide +kernel
theorem c2338tr_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tr.values = true := by
  decide +kernel
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2338tl c2338tr (by decide +kernel) c2338tl_closed c2338tr_closed
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 8998663497
noncomputable def c2339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe303c0fef0f43c233f80f100f4c3100c00fcf0c4c3d
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2339t⟩
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  decide +kernel
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 9001863497
noncomputable def c2340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0233c7cf100f4c3100c303003f00f1
noncomputable def c2340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0ff8ffefff8cfe30fbc3e03fbcfe
noncomputable def c2340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2340tl c2340tr
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2340t⟩
theorem c2340tl_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tl.values = true := by
  decide +kernel
theorem c2340tr_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tr.values = true := by
  decide +kernel
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2340tl c2340tr (by decide +kernel) c2340tl_closed c2340tr_closed
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 9005063497
noncomputable def c2341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c203f80f100c00fc30c403d
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2341t⟩
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341t.values = true := by
  decide +kernel
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 9011463497
noncomputable def c2342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f133c43fc00c03f003f0c31
noncomputable def c2342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c0fe00f433d0f083fe
noncomputable def c2342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2342tl c2342tr
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2342t⟩
theorem c2342tl_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tl.values = true := by
  decide +kernel
theorem c2342tr_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tr.values = true := by
  decide +kernel
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2342tl c2342tr (by decide +kernel) c2342tl_closed c2342tr_closed
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 9014663497
noncomputable def c2343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333c0fe0cf43c20ff8ff133c43f130c403003f03fc03c403d
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2343t⟩
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343t.values = true := by
  decide +kernel
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 9017863497
noncomputable def c2344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c203f80f100c00fc30c403d
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2344t⟩
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344t.values = true := by
  decide +kernel
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 8963471497
noncomputable def c2345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc020f083ce03c4cf100c303003f003d
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2345t⟩
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  decide +kernel
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 8969871497
noncomputable def c2346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce303c00e30083c20338cf100f40fc00c303003c4002
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2346t⟩
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  decide +kernel
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 8979471497
noncomputable def c2347tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c40cfc003c430f130fc0cff0000c0c03003cc000fc
noncomputable def c2347tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f00f380fce0c03c3f02000f40c3d0c00803c2
noncomputable def c2347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2347tl c2347tr
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2347t⟩
theorem c2347tl_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347tl.values = true := by
  decide +kernel
theorem c2347tr_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347tr.values = true := by
  decide +kernel
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2347tl c2347tr (by decide +kernel) c2347tl_closed c2347tr_closed
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 8985871497
noncomputable def c2348tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2cbb0e356c4000c38d5b10cbb0e356c432ec000db10cb946b1ab8b2e51ac6ae2cbb00036c4b2e401c6ae00090071ab832e401c6ae2cbb000018000000000600cbb0000180000c000da5000946b1ab8
noncomputable def c2348tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x17658e358c9000038d63240658e358c932ed58a16d6cbb0e285b5000d58a16d6cbb56285b5000c38a16d4cbb00085b5b2ec00216d4000000328132ed58d5b12cbb56356c4000c00216d4cbb0e285b5
noncomputable def c2348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 895702724) c2348tll c2348tlr
noncomputable def c2348trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3007172e01971ac6c89765c6b1b22019601c6c880658000b225d960002c897658071b22000038ba468000006530200011ac4c0806580038d9019758d6325765d6358c95d96000e364000562e91a
noncomputable def c2348trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x19b1ac515d766c6b1457019a01c515c066800040f5d9a000103d7668071457019758ba5680658e2e95a5d9638ba568cbb46b172eb2ec01c5cb800346b172eb2ed1ac5cb9765d62e95a
noncomputable def c2348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 874831615790) c2348trl c2348trr
noncomputable def c2348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90396873) c2348tl c2348tr
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b1a8e358d6201c40018000), (unpackWindows 6 3 5 0x2cbb19765d96032c0030000), c2348t⟩
theorem c2348tll_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tll.values = true := by
  decide +kernel
theorem c2348tlr_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tlr.values = true := by
  decide +kernel
theorem c2348tl_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 895702724) c2348tll c2348tlr (by decide +kernel) c2348tll_closed c2348tlr_closed
theorem c2348trl_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348trl.values = true := by
  decide +kernel
theorem c2348trr_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348trr.values = true := by
  decide +kernel
theorem c2348tr_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 874831615790) c2348trl c2348trr (by decide +kernel) c2348trl_closed c2348trr_closed
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90396873) c2348tl c2348tr (by decide +kernel) c2348tl_closed c2348tr_closed
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 8995471497
noncomputable def c2349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d03c4cf1f3c4cfc00c303003f3cfc
noncomputable def c2349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3ffbffe303c3c2f0f4c02f0083fe
noncomputable def c2349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2349tl c2349tr
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2349t⟩
theorem c2349tl_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349tl.values = true := by
  decide +kernel
theorem c2349tr_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349tr.values = true := by
  decide +kernel
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2349tl c2349tr (by decide +kernel) c2349tl_closed c2349tr_closed
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 8998671497
noncomputable def c2350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7cf100f7c3df0c40f100c303003f0cf1
noncomputable def c2350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3fe3ffbffef0f8cfe300bc020f0bcfe
noncomputable def c2350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2350tl c2350tr
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2350t⟩
theorem c2350tl_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tl.values = true := by
  decide +kernel
theorem c2350tr_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tr.values = true := by
  decide +kernel
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2350tl c2350tr (by decide +kernel) c2350tl_closed c2350tr_closed
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 9001871497
noncomputable def c2351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300bcf100f40f100c303003f0cf1
noncomputable def c2351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cffefffbcfe0f0bc3e33f83fe
noncomputable def c2351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2351tl c2351tr
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2351t⟩
theorem c2351tl_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tl.values = true := by
  decide +kernel
theorem c2351tr_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tr.values = true := by
  decide +kernel
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2351tl c2351tr (by decide +kernel) c2351tl_closed c2351tr_closed
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 9014671497
noncomputable def c2352tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x32e8f8bdb128ba3e2f6c432e838bdb128ba0e2f6c4000cf8bdb10cba00036c4a2e8000db128ba000018000000000600cba0000180000c000da500030e2f6c4
noncomputable def c2352tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa2e8f8c96d406580038d1a2e838c96d40033e325b532e8f8c96d68ba00085b5000c38c96d400300085b5000038be2640003e2f89932e800216d4cba0e325b5
noncomputable def c2352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2352tll c2352tlr
noncomputable def c2352trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa2e801c5eb800345f17ae5d16000288800300717ae32e801c5eb80000065302000117c4c08065be2f8d1019638be3457458e2f8d15d16f8be3440658000a22
noncomputable def c2352trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x66c5f193f5d1b17c64fd746800040f019a01c64fd746807193f019717c6929745c5f1a4aa2e917c5eb80658071a4a5d1601c6928066800040f
noncomputable def c2352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 874636056494) c2352trl c2352trr
noncomputable def c2352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599204243665) c2352tl c2352tr
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22f880717c5e38bc0018000), (unpackWindows 6 3 5 0x28ba19745d16032c0030000), c2352t⟩
theorem c2352tll_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352tll.values = true := by
  decide +kernel
theorem c2352tlr_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352tlr.values = true := by
  decide +kernel
theorem c2352tl_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2352tll c2352tlr (by decide +kernel) c2352tll_closed c2352tlr_closed
theorem c2352trl_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352trl.values = true := by
  decide +kernel
theorem c2352trr_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352trr.values = true := by
  decide +kernel
theorem c2352tr_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 874636056494) c2352trl c2352trr (by decide +kernel) c2352trl_closed c2352trr_closed
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599204243665) c2352tl c2352tr (by decide +kernel) c2352tl_closed c2352tr_closed
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 9152279497
noncomputable def c2353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03303f3c2c0083c23f0b0f100f70fc00c00fc03c703d
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2353t⟩
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353t.values = true := by
  decide +kernel
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 9216279497
noncomputable def c2354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc0f000f3c23f0b003c0f70f100f70fc00c00fc03c43c2
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2354t⟩
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354t.values = true := by
  decide +kernel
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 8960295497
noncomputable def c2355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc0f0cf43c23c3c0f10fc40fc00c00f00ff003d
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2355t⟩
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355t.values = true := by
  decide +kernel
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 8960303497
noncomputable def c2356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf08c0f03c403003f003d
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2356t⟩
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356t.values = true := by
  decide +kernel
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 9088311497
noncomputable def c2357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc0c40f1c3c40fc00c003cc0f30fc
noncomputable def c2357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cfc2300c3c2030b0c2330b3c2
noncomputable def c2357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2357tl c2357tr
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2357t⟩
theorem c2357tl_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tl.values = true := by
  decide +kernel
theorem c2357tr_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tr.values = true := by
  decide +kernel
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2357tl c2357tr (by decide +kernel) c2357tl_closed c2357tr_closed
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 9152311497
noncomputable def c2358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f40fc00c003cc0f30fc
noncomputable def c2358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cfc2300c3c2030b0c2330b3c2
noncomputable def c2358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2358tl c2358tr
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2358t⟩
theorem c2358tl_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tl.values = true := by
  decide +kernel
theorem c2358tr_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tr.values = true := by
  decide +kernel
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2358tl c2358tr (by decide +kernel) c2358tl_closed c2358tr_closed
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 9216311497
noncomputable def c2359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f40fc00c003cc0f30fc
noncomputable def c2359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f000f003300f3c2c308cc20f08fc2
noncomputable def c2359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2359tl c2359tr
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2359t⟩
theorem c2359tl_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tl.values = true := by
  decide +kernel
theorem c2359tr_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tr.values = true := by
  decide +kernel
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2359tl c2359tr (by decide +kernel) c2359tl_closed c2359tr_closed
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 9856311497
noncomputable def c2360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3c230cfc3303c403d00c003c03f00c2
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2360t⟩
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360t.values = true := by
  decide +kernel
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 9088319497
noncomputable def c2361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0f080c303c403003f003d
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2361t⟩
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361t.values = true := by
  decide +kernel
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 9216319497
noncomputable def c2362tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3030800c2c0308003d003c700f1c00f70031c03f00031300f00030000f3003c003f0c031
noncomputable def c2362tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f0003f000fc030f30030030cc0c33000c0003c000f03c2cc30803c230f083003
noncomputable def c2362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c2362tl c2362tr
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c2362t⟩
theorem c2362tl_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tl.values = true := by
  decide +kernel
theorem c2362tr_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tr.values = true := by
  decide +kernel
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c2362tl c2362tr (by decide +kernel) c2362tl_closed c2362tr_closed
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 9472319497
noncomputable def c2363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf0f333c0c30c083c2303c03d03c43f103f003003c03f00ff033d
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2363t⟩
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363t.values = true := by
  decide +kernel
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 9664319497
noncomputable def c2364tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf00fcf0f033c3cf3ff000f3f3000c3c30f3c0c3c
noncomputable def c2364tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d33f7c3d0cf4f3d03c403d0ff3ffc0cc4c3d
noncomputable def c2364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2364tll c2364tlr
noncomputable def c2364trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccf33fccc0f30f08c333ff7ffd030bc33
noncomputable def c2364trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf3c3ff0fffccc0ff03c0cf
noncomputable def c2364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2364trl c2364trr
noncomputable def c2364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2364tl c2364tr
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2364t⟩
theorem c2364tll_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tll.values = true := by
  decide +kernel
theorem c2364tlr_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tlr.values = true := by
  decide +kernel
theorem c2364tl_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2364tll c2364tlr (by decide +kernel) c2364tll_closed c2364tlr_closed
theorem c2364trl_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364trl.values = true := by
  decide +kernel
theorem c2364trr_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364trr.values = true := by
  decide +kernel
theorem c2364tr_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2364trl c2364trr (by decide +kernel) c2364trl_closed c2364trr_closed
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2364tl c2364tr (by decide +kernel) c2364tl_closed c2364tr_closed
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 9728319497
noncomputable def c2365tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf4333d0f0f4f03d030f4fc3d000f40331003c400fc000c0033c033f0303d
noncomputable def c2365tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf0f33c00cf0f03c330f0c33c0cf30f3cc00f30330803c20c3cc300f
noncomputable def c2365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c2365tl c2365tr
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c2365t⟩
theorem c2365tl_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tl.values = true := by
  decide +kernel
theorem c2365tr_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tr.values = true := by
  decide +kernel
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c2365tl c2365tr (by decide +kernel) c2365tl_closed c2365tr_closed
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 9856319497
noncomputable def c2366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0f080f303c403003f003d
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2366t⟩
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366t.values = true := by
  decide +kernel
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 10112319497
noncomputable def c2367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0f080f303c403003f003d
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2367t⟩
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367t.values = true := by
  decide +kernel
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 10243367497
noncomputable def c2368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x38c0f03c403003f03c2
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2368t⟩
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368t.values = true := by
  decide +kernel
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 10374567497
noncomputable def c2369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c40fc00c003cc0f30fc
noncomputable def c2369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f003b00e300f3c2c308cc20f08fc2
noncomputable def c2369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2369tl c2369tr
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2369t⟩
theorem c2369tl_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tl.values = true := by
  decide +kernel
theorem c2369tr_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tr.values = true := by
  decide +kernel
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2369tl c2369tr (by decide +kernel) c2369tl_closed c2369tr_closed
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 10438567497
noncomputable def c2370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080f1c3c70fc00c003c03f0031
noncomputable def c2370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f00e300cfc2c3083c2cf0800e
noncomputable def c2370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2370tl c2370tr
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2370t⟩
theorem c2370tl_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tl.values = true := by
  decide +kernel
theorem c2370tr_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tr.values = true := by
  decide +kernel
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2370tl c2370tr (by decide +kernel) c2370tl_closed c2370tr_closed
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 10502567497
noncomputable def c2371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c203c70f1030b0fc00c003c03f0031
noncomputable def c2371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f003300f00ecf08fc20038003
noncomputable def c2371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2371tl c2371tr
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2371t⟩
theorem c2371tl_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371tl.values = true := by
  decide +kernel
theorem c2371tr_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371tr.values = true := by
  decide +kernel
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2371tl c2371tr (by decide +kernel) c2371tl_closed c2371tr_closed
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 10249767497
noncomputable def c2372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0f0800e03c403003f0002
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2372t⟩
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372t.values = true := by
  decide +kernel
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 10380967497
noncomputable def c2373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b03103c70f103f30fc00c003cc0f0031
noncomputable def c2373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc038003300cfc233083c2cf0800e
noncomputable def c2373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2373tl c2373tr
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2373t⟩
theorem c2373tl_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tl.values = true := by
  decide +kernel
theorem c2373tr_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tr.values = true := by
  decide +kernel
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2373tl c2373tr (by decide +kernel) c2373tl_closed c2373tr_closed
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 11020967497
noncomputable def c2374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c00e033803303c400200c00fc30c43c2
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2374t⟩
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374t.values = true := by
  decide +kernel
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 11340967497
noncomputable def c2375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f003803303c403003f03c2
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2375t⟩
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375t.values = true := by
  decide +kernel
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 10259367497
noncomputable def c2376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x38c0f03c403003f03c2
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2376t⟩
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376t.values = true := by
  decide +kernel
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 10326567497
noncomputable def c2377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c2377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4f3103c70f130c4331cff0031c0c7331
noncomputable def c2377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2377tll c2377tlr
noncomputable def c2377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e033800ec03830e0f0b3c2030b0c23308fc2
noncomputable def c2377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf3c0ccc30f3b3ce300cfc3
noncomputable def c2377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2377trl c2377trr
noncomputable def c2377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2377tl c2377tr
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2377t⟩
theorem c2377tll_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tll.values = true := by
  decide +kernel
theorem c2377tlr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tlr.values = true := by
  decide +kernel
theorem c2377tl_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2377tll c2377tlr (by decide +kernel) c2377tll_closed c2377tlr_closed
theorem c2377trl_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377trl.values = true := by
  decide +kernel
theorem c2377trr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377trr.values = true := by
  decide +kernel
theorem c2377tr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2377trl c2377trr (by decide +kernel) c2377trl_closed c2377trr_closed
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2377tl c2377tr (by decide +kernel) c2377tl_closed c2377tr_closed
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 10390567497
noncomputable def c2378t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f0c00f300300f0830c2cc308000e003c40031300c4c03c000c0003c003f000c2
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c2378t⟩
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378t.values = true := by
  decide +kernel
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 10454567497
noncomputable def c2379tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fc0ff033cccf00fc0fc003c00c033003c303c
noncomputable def c2379tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f10cc733100c703130c4f31
noncomputable def c2379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2379tll c2379tlr
noncomputable def c2379trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc38fc2003b00e33083c2cc080c2c30b3c2
noncomputable def c2379trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf3c0ccc3c33b3ce300cfc3
noncomputable def c2379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2379trl c2379trr
noncomputable def c2379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2379tl c2379tr
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2379t⟩
theorem c2379tll_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tll.values = true := by
  decide +kernel
theorem c2379tlr_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tlr.values = true := by
  decide +kernel
theorem c2379tl_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2379tll c2379tlr (by decide +kernel) c2379tll_closed c2379tlr_closed
theorem c2379trl_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379trl.values = true := by
  decide +kernel
theorem c2379trr_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379trr.values = true := by
  decide +kernel
theorem c2379tr_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2379trl c2379trr (by decide +kernel) c2379trl_closed c2379trr_closed
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2379tl c2379tr (by decide +kernel) c2379tl_closed c2379tr_closed
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 10518567497
noncomputable def c2380tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3c03f0cfc333000c30300cc00f0
noncomputable def c2380tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c73fc00c70fc0cf333c03f03fc
noncomputable def c2380tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c2380tlll c2380tllr
noncomputable def c2380tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc4cf10fc40f10cc73313cc70f1
noncomputable def c2380tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc308f020308302000b002300b302
noncomputable def c2380tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2380tlrl c2380tlrr
noncomputable def c2380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2380tll c2380tlr
noncomputable def c2380trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33830ecc3800e0f0b3c23f0b00e
noncomputable def c2380trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0f0030f3b3ce000cc03
noncomputable def c2380trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2380trll c2380trlr
noncomputable def c2380trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00fc03f3c3c30ccc30f0cfc3
noncomputable def c2380trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfcc3cf0f033cccf
noncomputable def c2380trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 783) c2380trrl c2380trrr
noncomputable def c2380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c2380trl c2380trr
noncomputable def c2380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2380tl c2380tr
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2380t⟩
theorem c2380tlll_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tlll.values = true := by
  decide +kernel
theorem c2380tllr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tllr.values = true := by
  decide +kernel
theorem c2380tll_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c2380tlll c2380tllr (by decide +kernel) c2380tlll_closed c2380tllr_closed
theorem c2380tlrl_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tlrl.values = true := by
  decide +kernel
theorem c2380tlrr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tlrr.values = true := by
  decide +kernel
theorem c2380tlr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2380tlrl c2380tlrr (by decide +kernel) c2380tlrl_closed c2380tlrr_closed
theorem c2380tl_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2380tll c2380tlr (by decide +kernel) c2380tll_closed c2380tlr_closed
theorem c2380trll_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380trll.values = true := by
  decide +kernel
theorem c2380trlr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380trlr.values = true := by
  decide +kernel
theorem c2380trl_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2380trll c2380trlr (by decide +kernel) c2380trll_closed c2380trlr_closed
theorem c2380trrl_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380trrl.values = true := by
  decide +kernel
theorem c2380trrr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380trrr.values = true := by
  decide +kernel
theorem c2380trr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 783) c2380trrl c2380trrr (by decide +kernel) c2380trrl_closed c2380trrr_closed
theorem c2380tr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c2380trl c2380trr (by decide +kernel) c2380trl_closed c2380trr_closed
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2380tl c2380tr (by decide +kernel) c2380tl_closed c2380tr_closed
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 11158567497
noncomputable def c2381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33303c3c20038c3300c40f100c003c03f00c2
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2381t⟩
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381t.values = true := by
  decide +kernel
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 10265767497
noncomputable def c2382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0f0800e03c403003f0002
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2382t⟩
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382t.values = true := by
  decide +kernel
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 10396967497
noncomputable def c2383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b03103c70f103f30fc00c003cc0f0031
noncomputable def c2383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c003c00cc033f0800e33083c2cf0b00e
noncomputable def c2383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2383tl c2383tr
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2383t⟩
theorem c2383tl_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tl.values = true := by
  decide +kernel
theorem c2383tr_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tr.values = true := by
  decide +kernel
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2383tl c2383tr (by decide +kernel) c2383tl_closed c2383tr_closed
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 11036967497
noncomputable def c2384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203c4cf13fc4c3100c00fc0ff0f31
noncomputable def c2384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333c0330c380ce0f38333
noncomputable def c2384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2384tl c2384tr
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2384t⟩
theorem c2384tl_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tl.values = true := by
  decide +kernel
theorem c2384tr_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tr.values = true := by
  decide +kernel
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2384tl c2384tr (by decide +kernel) c2384tl_closed c2384tr_closed
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 11356967497
noncomputable def c2385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f003803303c403003f03c2
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2385t⟩
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385t.values = true := by
  decide +kernel
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 10275391497
noncomputable def c2386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c200f80f100c0c3003f00cd
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2386t⟩
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386t.values = true := by
  decide +kernel
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 10275399497
noncomputable def c2387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3c200f800f03c40cd00c0c3003f0002
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2387t⟩
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387t.values = true := by
  decide +kernel
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 10275415497
noncomputable def c2388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3c0cd0f0803e3cc00fc00c0c300cc00f1
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2388t⟩
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388t.values = true := by
  decide +kernel
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 10275431497
noncomputable def c2389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13fc00fc0ff0cf000c0c3003c03f0
noncomputable def c2389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0cf8c0f333c3c203343cd0c0803e
noncomputable def c2389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2389tl c2389tr
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2389t⟩
theorem c2389tl_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tl.values = true := by
  decide +kernel
theorem c2389tr_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tr.values = true := by
  decide +kernel
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2389tl c2389tr (by decide +kernel) c2389tl_closed c2389tr_closed
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 10275471497
noncomputable def c2390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e303c03ef3f43c230f80f103f7c3000c0c3003f0cfd
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2390t⟩
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390t.values = true := by
  decide +kernel
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 10275479497
noncomputable def c2391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c200f80f100c0c3003f00fd
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2391t⟩
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391t.values = true := by
  decide +kernel
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 10275495497
noncomputable def c2392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c40fc0ff03f000c0c3033c0ff0
noncomputable def c2392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c03e03f43fd0f0833e
noncomputable def c2392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2392tl c2392tr
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2392t⟩
theorem c2392tl_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tl.values = true := by
  decide +kernel
theorem c2392tr_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tr.values = true := by
  decide +kernel
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2392tl c2392tr (by decide +kernel) c2392tl_closed c2392tr_closed
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 10275503497
noncomputable def c2393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333c03e0ff43c20cf83f10ff00f13fc003030c0cf003f00fd
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2393t⟩
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393t.values = true := by
  decide +kernel
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 10275511497
noncomputable def c2394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c200f80f100c0c3003f00fd
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2394t⟩
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394t.values = true := by
  decide +kernel
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 10278591497
noncomputable def c2395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c0fec3f803ecf08fc2c0fb002c3c4c0d30c403003f30fc03c43c2
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2395t⟩
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395t.values = true := by
  decide +kernel
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 10278631497
noncomputable def c2396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f0803e03f80f100c00fc30c4c0d
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2396t⟩
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396t.values = true := by
  decide +kernel
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 10278639497
noncomputable def c2397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c3c200f80fe03c4c0d00c00fc30c4002
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2397t⟩
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397t.values = true := by
  decide +kernel
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 10278663497
noncomputable def c2398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe303c0fe0f0803e33f80f130f4c3100c00fcf0c7c3d
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2398t⟩
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398t.values = true := by
  decide +kernel
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 10278671497
noncomputable def c2399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f4cf1f3c4c3d30c7c3100c303003f00f1
noncomputable def c2399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe303fcfe0ff8ffef0f80fef0083c200f8cfe
noncomputable def c2399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2399tl c2399tr
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2399t⟩
theorem c2399tl_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399tl.values = true := by
  decide +kernel
theorem c2399tr_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399tr.values = true := by
  decide +kernel
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2399tl c2399tr (by decide +kernel) c2399tl_closed c2399tr_closed
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 10278695497
noncomputable def c2400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f0803e03f80f100c00fc30c4c3d
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2400t⟩
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400t.values = true := by
  decide +kernel
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 10278703497
noncomputable def c2401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43f13fc4c3d30c40f100c00fc0ff0cf1
noncomputable def c2401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3fe303cccf00f833e0ff4ffd0f080fe
noncomputable def c2401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2401tl c2401tr
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2401t⟩
theorem c2401tl_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tl.values = true := by
  decide +kernel
theorem c2401tr_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tr.values = true := by
  decide +kernel
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2401tl c2401tr (by decide +kernel) c2401tl_closed c2401tr_closed
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 10278711497
noncomputable def c2402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f0803e03f80f100c00fc30c4c3d
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2402t⟩
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402t.values = true := by
  decide +kernel
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 10278719497
noncomputable def c2403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4cfd33c43f13fc43fc30c43f000c00f003f00f1
noncomputable def c2403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cc0f033cccf0cf80fe0c083c200f83fe
noncomputable def c2403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2403tl c2403tr
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2403t⟩
theorem c2403tl_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tl.values = true := by
  decide +kernel
theorem c2403tr_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tr.values = true := by
  decide +kernel
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2403tl c2403tr (by decide +kernel) c2403tl_closed c2403tr_closed
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 10281767497
noncomputable def c2404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00bcf130080f100c303003f0cf1
noncomputable def c2404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cffefffbcfe00fbc3e33f83fe
noncomputable def c2404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2404tl c2404tr
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2404t⟩
theorem c2404tl_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404tl.values = true := by
  decide +kernel
theorem c2404tr_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404tr.values = true := by
  decide +kernel
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2404tl c2404tr (by decide +kernel) c2404tl_closed c2404tr_closed
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 10412967497
noncomputable def c2405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc0f8c033f083c2cf0803ec3c703103c40fc00c303cc3f0cc2
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2405t⟩
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405t.values = true := by
  decide +kernel
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 11052967497
noncomputable def c2406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f30cccfef3fbc3330f83c200fbc3100c00fc03c7c3e
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2406t⟩
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406t.values = true := by
  decide +kernel
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 10291367497
noncomputable def c2407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc0f00f833e3c3c0f10fc40fc00c00f00ff03c2
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2407t⟩
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407t.values = true := by
  decide +kernel
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 10294567497
noncomputable def c2408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf8c0f03c403003f03c2
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2408t⟩
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408t.values = true := by
  decide +kernel
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 10425767497
noncomputable def c2409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c0c40f1c3c40fc00c003cc0f30fc
noncomputable def c2409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f03e300cfc233083c2cf0803e
noncomputable def c2409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2409tl c2409tr
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2409t⟩
theorem c2409tl_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tl.values = true := by
  decide +kernel
theorem c2409tr_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tr.values = true := by
  decide +kernel
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2409tl c2409tr (by decide +kernel) c2409tl_closed c2409tr_closed
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 11388967497
noncomputable def c2410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc0f0cf80f33c3c3f10f083fc00c00fc03c403e
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2410t⟩
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410t.values = true := by
  decide +kernel
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 11584167497
noncomputable def c2411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f000c00f03c403003f03c2
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2411t⟩
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411t.values = true := by
  decide +kernel
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 11648167497
noncomputable def c2412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b03103c70f103f30fc00c003cc0f0031
noncomputable def c2412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc03003f00f3f0800333083c2cf0b003
noncomputable def c2412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2412tl c2412tr
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2412t⟩
theorem c2412tl_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tl.values = true := by
  decide +kernel
theorem c2412tr_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tr.values = true := by
  decide +kernel
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2412tl c2412tr (by decide +kernel) c2412tl_closed c2412tr_closed
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 11712167497
noncomputable def c2413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003003c00200c00fc03c43c2
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2413t⟩
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413t.values = true := by
  decide +kernel
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 11968255497
noncomputable def c2414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f40fc00c40f100f0c3c00c0c30f0c3c3c
noncomputable def c2414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc03f00c00f03083c203f4cfdf3f4003
noncomputable def c2414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2414tl c2414tr
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2414t⟩
theorem c2414tl_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tl.values = true := by
  decide +kernel
theorem c2414tr_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tr.values = true := by
  decide +kernel
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2414tl c2414tr (by decide +kernel) c2414tl_closed c2414tr_closed
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 12032167497
noncomputable def c2415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003003c00200c00fc03c43c2
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2415t⟩
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415t.values = true := by
  decide +kernel
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 12224215497
noncomputable def c2416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f0f08033003c0fc03c433000c0c303cc00cd
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2416t⟩
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416t.values = true := by
  decide +kernel
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 12224223497
noncomputable def c2417tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf00fc00f3c3c0cf3f30f3c3c3000c0c303cc3ff0
noncomputable def c2417tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc340cdf03430d3c340f100340310ff3ffc0cc4c0d
noncomputable def c2417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2417tll c2417tlr
noncomputable def c2417trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f0ccf33fccc3c200cffcdf334fcd0308c33
noncomputable def c2417trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff03c30fffcc00f303cf0f
noncomputable def c2417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2417trl c2417trr
noncomputable def c2417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2417tl c2417tr
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2417t⟩
theorem c2417tll_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tll.values = true := by
  decide +kernel
theorem c2417tlr_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tlr.values = true := by
  decide +kernel
theorem c2417tl_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2417tll c2417tlr (by decide +kernel) c2417tll_closed c2417tlr_closed
theorem c2417trl_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417trl.values = true := by
  decide +kernel
theorem c2417trr_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417trr.values = true := by
  decide +kernel
theorem c2417tr_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2417trl c2417trr (by decide +kernel) c2417trl_closed c2417trr_closed
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2417tl c2417tr (by decide +kernel) c2417tl_closed c2417tr_closed
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 12224231497
noncomputable def c2418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f103f03fc03c40f000c0c303cc03f0
noncomputable def c2418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0c3cf0f333c00f0c083c200ccc0f
noncomputable def c2418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2418tl c2418tr
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2418t⟩
theorem c2418tl_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418tl.values = true := by
  decide +kernel
theorem c2418tr_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418tr.values = true := by
  decide +kernel
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2418tl c2418tr (by decide +kernel) c2418tl_closed c2418tr_closed
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 12224295497
noncomputable def c2419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc43fc03c43f000c0c303cc00fc
noncomputable def c2419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333cc0f0f08033003c30f
noncomputable def c2419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2419tl c2419tr
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2419t⟩
theorem c2419tl_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tl.values = true := by
  decide +kernel
theorem c2419tr_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tr.values = true := by
  decide +kernel
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2419tl c2419tr (by decide +kernel) c2419tl_closed c2419tr_closed
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 12224303497
noncomputable def c2420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf0f333cc0f00cc00f0c3c0fd03c43f103f003030c0f300ff03c2
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2420t⟩
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420t.values = true := by
  decide +kernel
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 12224311497
noncomputable def c2421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f08033003c0f100c0c3003f00fd
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2421t⟩
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421t.values = true := by
  decide +kernel
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 12291367497
noncomputable def c2422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0bc3103c70f103f30fc00c003cc0f0c31
noncomputable def c2422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc33003f00f33380333f080cec33b033
noncomputable def c2422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2422tl c2422tr
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2422t⟩
theorem c2422tl_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422tl.values = true := by
  decide +kernel
theorem c2422tr_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422tr.values = true := by
  decide +kernel
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2422tl c2422tr (by decide +kernel) c2422tl_closed c2422tr_closed
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 12297767497
noncomputable def c2423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c00e033803303c400200c00fc30c43c2
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2423t⟩
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423t.values = true := by
  decide +kernel
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 12300967497
noncomputable def c2424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0338033003c0f100c00fc30c43c2
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2424t⟩
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 1) c2424t.values = true := by
  decide +kernel
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 12307367497
noncomputable def c2425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f0338033003cf3103c40fc00c033030c43c2
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2425t⟩
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425t.values = true := by
  decide +kernel
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 12313767497
noncomputable def c2426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f130c4f3103c40fc00c00f00fc03fc
noncomputable def c2426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0c3cf0f333c00f0f080ce00ccc0f
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2426t⟩
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tl.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tr.values = true := by
  decide +kernel
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 12316967497
noncomputable def c2427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203c4cf13fc4c3100c00fc0ff0f31
noncomputable def c2427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0c3cf0f333c00f0f380330cccc0f
noncomputable def c2427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2427tl c2427tr
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2427t⟩
theorem c2427tl_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tl.values = true := by
  decide +kernel
theorem c2427tr_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tr.values = true := by
  decide +kernel
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2427tl c2427tr (by decide +kernel) c2427tl_closed c2427tr_closed
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 12323367497
noncomputable def c2428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0ff0cc00ff3f80fe33f803303c4c31f0c7c3c00c0c3c03f03c2
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2428t⟩
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428t.values = true := by
  decide +kernel
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 12329767497
noncomputable def c2429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcf1f0083c230c40f100c303003f0cf1
noncomputable def c2429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ffff8033003c3fe03f8cfef3f8ffe
noncomputable def c2429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2429tl c2429tr
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2429t⟩
theorem c2429tl_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tl.values = true := by
  decide +kernel
theorem c2429tr_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tr.values = true := by
  decide +kernel
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2429tl c2429tr (by decide +kernel) c2429tl_closed c2429tr_closed
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 12332967497
noncomputable def c2430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f8033003c0f100c00fc30c43c2
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2430t⟩
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430t.values = true := by
  decide +kernel
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 12339367497
noncomputable def c2431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4f3103c43fc00c03f003f0c31
noncomputable def c2431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333cc0f03f8033003c30f
noncomputable def c2431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2431tl c2431tr
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2431t⟩
theorem c2431tl_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431tl.values = true := by
  decide +kernel
theorem c2431tr_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431tr.values = true := by
  decide +kernel
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2431tl c2431tr (by decide +kernel) c2431tl_closed c2431tr_closed
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 12342567497
noncomputable def c2432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf0f333cc0f00cc00f0c3c3c203c43f130c403003f03fc3cc40fe
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2432t⟩
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432t.values = true := by
  decide +kernel
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 12345767497
noncomputable def c2433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f8033003c0f100c00fc30c43c2
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2433t⟩
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433t.values = true := by
  decide +kernel
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 12371367497
noncomputable def c2434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf13fc40fc0ff00f1ccc30f000c30300cc33f0
noncomputable def c2434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c30f3c3cccf00cc00f3c083c20f38c0f
noncomputable def c2434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2434tl c2434tr
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2434t⟩
theorem c2434tl_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tl.values = true := by
  decide +kernel
theorem c2434tr_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tr.values = true := by
  decide +kernel
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2434tl c2434tr (by decide +kernel) c2434tl_closed c2434tr_closed
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 12387367497
noncomputable def c2435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c0330f083fe003c0f133c40fc00c303033f0c02
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2435t⟩
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435t.values = true := by
  decide +kernel
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185
