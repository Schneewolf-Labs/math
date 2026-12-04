import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def c1244M : Machine 4 := unpackMachine4 5871181207
noncomputable def c1244tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf100c70310000c00f0000f1
noncomputable def c1244tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c1244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1244tll c1244tlr
noncomputable def c1244trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcfe3ffbffe30fbc3e3ff7ffd30c8cfe
noncomputable def c1244trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3f3cff03c0cff0cc00fc03f0cf
noncomputable def c1244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1244trl c1244trr
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1244t⟩
theorem c1244tll_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tll.values = true := by
  decide +kernel
theorem c1244tlr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tlr.values = true := by
  decide +kernel
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1244tll c1244tlr (by decide +kernel) c1244tll_closed c1244tlr_closed
theorem c1244trl_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244trl.values = true := by
  decide +kernel
theorem c1244trr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244trr.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1244trl c1244trr (by decide +kernel) c1244trl_closed c1244trr_closed
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 9711181207
noncomputable def c1245tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f4333d3ccf43c3d0c0f4f03d3f0f403f1ff3000031fcc000000fc003fc00fc3000ff1
noncomputable def c1245tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f33cf30f3c33cf00f3f0ccf3333f03c33fe0c3f83cfe0c0c80cfd0f3f403fd0f0c8f033
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1245t⟩
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tl.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tr.values = true := by
  decide +kernel
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 12271181207
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33d3c0f4fc3d03fc40031003c4003dfc303fc00fcc03f0000000030000f003fcc0
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfccf0cc3cf0cf3ccccf0333f0cc0c0f0cff8303e0f0f830320f3f403fd0f0c80033
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 16111181207
noncomputable def c1247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfdf0c43f10003c0000c4c3d
noncomputable def c1247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcfff0c8cfe3ff7ffd30c8ffe
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1247t⟩
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tl.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tr.values = true := by
  decide +kernel
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 17391181207
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff40fd33f7cfd0fc4c3d0003c0000c7c3d
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffffef0cfc3f33fbcfe30cbc32f0f8ffe
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 18671181207
noncomputable def c1249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f40fd33f43f10003c0000c4c3d
noncomputable def c1249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fccfe3ff7ffd30c8ffe
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1249t⟩
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tl.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tr.values = true := by
  decide +kernel
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 22511181207
noncomputable def c1250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f40fd33f43f10003c0000c4c3d
noncomputable def c1250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fccfe3ff7ffd30c8ffe
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1250t⟩
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tl.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tr.values = true := by
  decide +kernel
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 23791181207
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0fc4c3d0003c0000c7c3d
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcfff3f8ffefff4c3233fbffe
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 757581227
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d00c43f130f40cc0003c0000303cc
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330c8cfe3ff8ffd33f7cfd0ff7ffd
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 757581327
noncomputable def c1253tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3033fc00033f000003c000c03cc0
noncomputable def c1253tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40310fc43cc3c33f0cf333fcc
noncomputable def c1253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c1253tll c1253tlr
noncomputable def c1253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccffe3cc8cfef0cfffd0ff4ffd33f4f3dfcf40fdf3f4c32
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1253t⟩
theorem c1253tll_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tll.values = true := by
  decide +kernel
theorem c1253tlr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tlr.values = true := by
  decide +kernel
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c1253tll c1253tlr (by decide +kernel) c1253tll_closed c1253tlr_closed
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  decide +kernel
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 757581367
noncomputable def c1254tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00c3f033fcc0fcf03ffc0fcc03ff0000003f000ff003f0c0
noncomputable def c1254tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff13c0f40fcc3ff30003103330fccc3fc3000cc3c330f3cc
noncomputable def c1254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c1254tll c1254tlr
noncomputable def c1254trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e0f0f83c3200cc80f320f3f403fd3ccf4ff3d0c3f43032
noncomputable def c1254trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30ffccff330c3cc3cf33c0ccfc330fcf833fe0fff8f333
noncomputable def c1254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1254trl c1254trr
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1254t⟩
theorem c1254tll_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tll.values = true := by
  decide +kernel
theorem c1254tlr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tlr.values = true := by
  decide +kernel
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c1254tll c1254tlr (by decide +kernel) c1254tll_closed c1254tlr_closed
theorem c1254trl_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254trl.values = true := by
  decide +kernel
theorem c1254trr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254trr.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1254trl c1254trr (by decide +kernel) c1254trl_closed c1254trr_closed
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 757581387
noncomputable def c1255tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4f03d03f300031033c433c00ff0030c000003f0000f3000ccc
noncomputable def c1255tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33303ccc33fe0fff8f0330c0c8333e03cf430fd00ff43f3e
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1255t⟩
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tl.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tr.values = true := by
  decide +kernel
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 3323981207
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfdf0f703d30f40fd3fc7cf10fc40310003c0033c7ff1
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcffff83fe3ffbc3333f83f2f0fbffdcff4ffd30cbcfe
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 4603981207
noncomputable def c1257tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4ff1ffc4c3dc0c43f10003c0000c73f1
noncomputable def c1257tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323ff7ffdc0c83fdc3f4cfdf3f73fd
noncomputable def c1257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1257tll c1257tlr
noncomputable def c1257trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffb0fe33fbcfe3fcbff2f3c83f2cfcb03e
noncomputable def c1257trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fc333ffbffe30cfc0f
noncomputable def c1257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1257trl c1257trr
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1257t⟩
theorem c1257tll_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tll.values = true := by
  decide +kernel
theorem c1257tlr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tlr.values = true := by
  decide +kernel
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1257tll c1257tlr (by decide +kernel) c1257tll_closed c1257tlr_closed
theorem c1257trl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257trl.values = true := by
  decide +kernel
theorem c1257trr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257trr.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1257trl c1257trr (by decide +kernel) c1257trl_closed c1257trr_closed
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 5883981207
noncomputable def c1258tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f133c7cf1cfc703103c7c000000c0000c70f1
noncomputable def c1258tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff4c320ff73fd3ff70fd33f7c3dc0f4c3d03f7cfd
noncomputable def c1258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1258tll c1258tlr
noncomputable def c1258trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8ffe33fbcfe0ffbc3e03fbff2cfc8ff230fb0fe
noncomputable def c1258trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33c00f00cfc33c03cccf
noncomputable def c1258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1258trl c1258trr
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1258t⟩
theorem c1258tll_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tll.values = true := by
  decide +kernel
theorem c1258tlr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tlr.values = true := by
  decide +kernel
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1258tll c1258tlr (by decide +kernel) c1258tll_closed c1258tlr_closed
theorem c1258trl_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258trl.values = true := by
  decide +kernel
theorem c1258trr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258trr.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1258trl c1258trr (by decide +kernel) c1258trl_closed c1258trr_closed
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 16123981207
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0fc4c3d0003c0000c7c3d
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ffbc3333fccfefff4c320fc83fe
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 17403981207
noncomputable def c1260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff40fd33f7cfd0fc4c3d0003c0000c7c3d
noncomputable def c1260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffefffbc3333fbcfe30c83f2f0f83fe
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1260t⟩
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  decide +kernel
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 18683981207
noncomputable def c1261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff40fd33f7cfd0fc4c3d0003c0000c7c3d
noncomputable def c1261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff0ff8ffe30c83f233fbc33
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1261t⟩
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tl.values = true := by
  decide +kernel
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tr.values = true := by
  decide +kernel
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 5887181207
noncomputable def c1262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f40f10fc7c000000c0000c403d
noncomputable def c1262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c033f0cc00f30f8cfe3ff7ffd30c8ffe
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1262t⟩
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tl.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tr.values = true := by
  decide +kernel
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 9727181207
noncomputable def c1263tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd0c0c830fd0ccf43f3d033f403f103fc4003100003f00003cc4f03d
noncomputable def c1263tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cffcf3f33c03cf3cf3c3ffe3c0cc3cfe0ffc830fe0cff8f0cf
noncomputable def c1263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1263tl c1263tr
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1263t⟩
theorem c1263tl_closed : every (GhostNGram.checkLocal c1263M c1263S 2) c1263tl.values = true := by
  decide +kernel
theorem c1263tr_closed : every (GhostNGram.checkLocal c1263M c1263S 2) c1263tr.values = true := by
  decide +kernel
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 2) c1263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1263tl c1263tr (by decide +kernel) c1263tl_closed c1263tr_closed
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 18687181207
noncomputable def c1264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff40fd33f7cfd0fc4c3d0003c0000c7c3d
noncomputable def c1264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cfc3f30c8cfe3ff8cff
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1264t⟩
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tl.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tr.values = true := by
  decide +kernel
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 709589227
noncomputable def c1265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33bc33c338c320338cce30f4031c0c400c0003c00c033c3d
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1265t⟩
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  decide +kernel
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 709589247
noncomputable def c1266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33bc33c338c320338cce30f4031c0c400c0003c00c033c3d
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1266t⟩
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  decide +kernel
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 709589267
noncomputable def c1267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcce30cf0ce30c80ce333bc3dc0c4c3dc030000f00000c00c4032
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1267t⟩
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  decide +kernel
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 709589347
noncomputable def c1268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33333bccef0cbc3d30c80cef0c403130c400c0003c00c030c3d
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1268t⟩
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  decide +kernel
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 709589367
noncomputable def c1269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f338c330338c32f0c8ccef0f403130f400c0003c00c030032
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1269t⟩
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  decide +kernel
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 709589447
noncomputable def c1270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccccef3380ce30cbc32c338c3dc0c4c31c0f0000f00003c00c7c3d
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1270t⟩
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  decide +kernel
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 709589467
noncomputable def c1271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33bc33c338c320338cce30f4031c0c403c0003c00c0f3c3d
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1271t⟩
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  decide +kernel
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 709589487
noncomputable def c1272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f338c33c338c320338cce30f4031c0c403c0003c00c0f3c3d
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1272t⟩
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  decide +kernel
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 709589547
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c31f0c40f100f303c0003000f000031
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0ce333bccef0c8c0e30f7c3d30cbc0e
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 715989207
noncomputable def c1274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcce30cf0cec0380ce3338c32f0f4032c0c4000f00003130f400e
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1274t⟩
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  decide +kernel
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 22479189207
noncomputable def c1275tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc403dcfc7cf10fc4ff1c3c703103c7c000000c0000c4cf1
noncomputable def c1275tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c8cf230c8ffdfff40f20ff4cfdf3f40fd30f7c3dc3f73fd
noncomputable def c1275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1275tll c1275tlr
noncomputable def c1275trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3bfce0f38ccef33b3ce0338c0ef038ff20fcb3f2ffcb0ce
noncomputable def c1275trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3f03ff03ff0cc03f30ff0ff
noncomputable def c1275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1275trl c1275trr
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1275t⟩
theorem c1275tll_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tll.values = true := by
  decide +kernel
theorem c1275tlr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tlr.values = true := by
  decide +kernel
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1275tll c1275tlr (by decide +kernel) c1275tll_closed c1275tlr_closed
theorem c1275trl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275trl.values = true := by
  decide +kernel
theorem c1275trr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275trr.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1275trl c1275trr (by decide +kernel) c1275trl_closed c1275trr_closed
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 725589247
noncomputable def c1276t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce3c0ccf03d0c0c8300e00c30003100003f0000003000f1
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1276t⟩
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276t.values = true := by
  decide +kernel
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 725589327
noncomputable def c1277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc30031f03030c3c33cc000303000003c00fc00c0c
noncomputable def c1277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33f3ccccef33bc3330c8f32f0f4f3dfcf40ce
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1277t⟩
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tl.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tr.values = true := by
  decide +kernel
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 725589347
noncomputable def c1278t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0ccf0f30c0c833320c3380031030c7f00c00003f00000c30f03d
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1278t⟩
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278t.values = true := by
  decide +kernel
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 725589367
noncomputable def c1279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3d30f7c3dfc3030c3c300313033cc000303000003c00fc03c0c
noncomputable def c1279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccfcf3f0cfcce30ccf330338c0ef038f3200c8c320038cce
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1279t⟩
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tl.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tr.values = true := by
  decide +kernel
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 725589447
noncomputable def c1280tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0310c3c400313ccf3f33c3c0c7f03c00cf0303c00003f0003c0f0333c
noncomputable def c1280tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cff0330c338f0cefc33bf0323c03bf03dfc3c4f03d0c0cbf00e
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1280t⟩
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tl.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tr.values = true := by
  decide +kernel
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 725589487
noncomputable def c1281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130f433c3cf3f3cfc03cc00003c000c03c3c
noncomputable def c1281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfccef0cff333cc80ce3cf7f3d30c8cce
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1281t⟩
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tl.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tr.values = true := by
  decide +kernel
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 725589547
noncomputable def c1282tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40cf1030f0033c000c7f0c0ff303fc0000003f000fcc00003c
noncomputable def c1282tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0ccf3330c3383cce3c0cc300e0f03830323f0f4f33d0f0c8330e
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1282t⟩
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tl.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tr.values = true := by
  decide +kernel
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 2008789207
noncomputable def c1283tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c7ccc0000c4f03130303c0c000003c000fc000ccc0
noncomputable def c1283tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c8333d3ccf7f33d3c0f7f03d0ccc4f331fccc4033d
noncomputable def c1283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1283tll c1283tlr
noncomputable def c1283trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33bfcf20c338f0ce033c83cf20c3c8f0f2fc3c8fcf2
noncomputable def c1283trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc3ff00f0cc3cf30f3c0cff0330f338fcceff338f00f
noncomputable def c1283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c1283trl c1283trr
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1283t⟩
theorem c1283tll_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tll.values = true := by
  decide +kernel
theorem c1283tlr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tlr.values = true := by
  decide +kernel
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1283tll c1283tlr (by decide +kernel) c1283tll_closed c1283tlr_closed
theorem c1283trl_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283trl.values = true := by
  decide +kernel
theorem c1283trr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283trr.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c1283trl c1283trr (by decide +kernel) c1283trl_closed c1283trr_closed
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 3288789207
noncomputable def c1284tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x33980002ab90156000ae961558002ba53e60000aae4000000228100000000400ab48000100aad200004000000af2695
noncomputable def c1284tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x330a800058ace602bc9b540005e4d382000a000162b398004e6d5ce60015eb24078004e6d53e600139b54f980af26d5
noncomputable def c1284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32212613833) c1284tll c1284tlr
noncomputable def c1284trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf0a800275e01f37937308f9cde4dcc2ce737937308f9c89cdcc2cc2a015e4b800389cdcc201f2273730b39c89cdcc2
noncomputable def c1284trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xce722bca0dc0038af28373e722bca0dcf9c804e8370156000120e155800048301f2013a0df39c804e837
noncomputable def c1284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3507511895902) c1284trl c1284trr
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671447342) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x5715e401380010000), (unpackWindows 12 3 5 0xce727ce407ce615ce607cc007842ab0156001c0028000), c1284t⟩
theorem c1284tll_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284tll.values = true := by
  decide +kernel
theorem c1284tlr_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284tlr.values = true := by
  decide +kernel
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32212613833) c1284tll c1284tlr (by decide +kernel) c1284tll_closed c1284tlr_closed
theorem c1284trl_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284trl.values = true := by
  decide +kernel
theorem c1284trr_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284trr.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3507511895902) c1284trl c1284trr (by decide +kernel) c1284trl_closed c1284trr_closed
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671447342) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 4568789207
noncomputable def c1285tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0f4033dcc0f7f3310c0f4f03dcccc403310ccc7f00000000f000000c4f331
noncomputable def c1285tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c80cf20c3c8c0f2f03c8f0f2f00cbf33d300cb333df0cf4333d3ccf43032
noncomputable def c1285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c1285tll c1285tlr
noncomputable def c1285trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3338ccce3c33830cecc33bf0ce3033bfcf20033b3cf2f33c83cf23f3cbc0ce
noncomputable def c1285trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30ffcc3c330f3c03ff00fccc3f30333c0ccfcce0f33b3cceff33b300f
noncomputable def c1285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249038) c1285trl c1285trr
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1285t⟩
theorem c1285tll_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tll.values = true := by
  decide +kernel
theorem c1285tlr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tlr.values = true := by
  decide +kernel
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c1285tll c1285tlr (by decide +kernel) c1285tll_closed c1285tlr_closed
theorem c1285trl_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285trl.values = true := by
  decide +kernel
theorem c1285trr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285trr.values = true := by
  decide +kernel
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249038) c1285trl c1285trr (by decide +kernel) c1285trl_closed c1285trr_closed
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 9688789207
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0f4033d000f4f03d030f7f0c0ff303fc0000003f000fcc000031
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03c330f3f0ccf3330c03c30ce0f33800f20c0c83c32033c8f033
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 10968789207
noncomputable def c1287tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf400313c0f4fc3dfcc03f0c000003f000ff003fcc0
noncomputable def c1287tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cf0333f0ccf3330303830ce0c0c83c32033c83cce
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1287t⟩
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287tl.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287tr.values = true := by
  decide +kernel
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 12248789207
noncomputable def c1288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf4f33d3c0f40031000f4fc3dfc303fc00fcc03f0000000030000f003fcc0
noncomputable def c1288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03c330f0c03cf3330003c0c0f3c0cc3cce000cc0cf20f0c800f20c338fc33
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1288t⟩
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tl.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tr.values = true := by
  decide +kernel
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 14808789207
noncomputable def c1289tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33d0ccf4003100cc4f03dfc300fcc000003f0003c303fcc0
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f3ccfc3cce3c0ccf03f0f3c830ce0c0c830f2033c80cce
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1289t⟩
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289tl.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 16088789207
noncomputable def c1290t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cc333f033cbf00e0c338f03d00cf4003100003f0003c3c43032
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1290t⟩
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290t.values = true := by
  decide +kernel
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 17368789207
noncomputable def c1291tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c8f0f2fc3cbf032fccf430320c3c8333dfc0f4033d00cc40000fc00000313c0f4f33d
noncomputable def c1291tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccfc333f3ccfcf03f3c0cff033fc0fcfcce033383cce3c338fcf2ff3c830cefc33bfcce
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1291t⟩
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tl.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tr.values = true := by
  decide +kernel
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 22488789207
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3032033f403fd03ff4f03d00003f000000c4033d
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0c3fc3cff0cffcf03300fc80ff20c338333f
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 2) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 2) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 2) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 23768789207
noncomputable def c1293tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c8033d0c0c8033100003f000000c4f03d
noncomputable def c1293tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccfcf03f0ccfc3cce0f3c830ce03338f033
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1293t⟩
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tl.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tr.values = true := by
  decide +kernel
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 731989327
noncomputable def c1294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc803230c8f3d30f7c3dfcf7f0c3033c0cf300000f003f000030031
noncomputable def c1294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fccccf3f0cfcce30ccf330338f0efc3bc0e0038c0e0c38cce
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1294t⟩
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  decide +kernel
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 731989347
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3230c8332fcf7c3d3cf403200c7c0cfc33f000003c00f300c3d
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33cccc33f0cff33333bf0e033830e303bc0e3c3bcce
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 731989367
noncomputable def c1296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3230c8332fcf7c3d3cf403200c7c0cfc33f000003c00f300c3d
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33cccc33f0cff33333bf0e033830e303bc0e3c3bcce
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1296t⟩
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 731989427
noncomputable def c1297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3230c8332fcf7c3d3cf403200c7c3cfcf3f000003c00f300c3d
noncomputable def c1297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33cccc33f0cff33333bf0e033830e303bc0e3c3bcce
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1297t⟩
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tl.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tr.values = true := by
  decide +kernel
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 731989447
noncomputable def c1298tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x77400027d8584cb6dd6187d8614132db75f61f618504cb6dd0027d8614132db7427d8618504cb6dd61f618614132db74261f618504cb6dd618618614132db740098618504cb6dd098618614132db740000098500000000000000800014d240000002004cb6dd000098614132db75f61861850
noncomputable def c1298tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x1dd61440e6200000775f590398800001dd7d87d84df0000774261f6137c0001dd6187d84df00007742510398800001dd5903984df132db7587d87d8580001dd5103984df132db75f6187d8584cb6dd09861f616132db7586187d8584cb6dd09f61f6160000774009f6137c
noncomputable def c1298tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1381962146338297944) c1298tlll c1298tllr
noncomputable def c1298tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1d4cb6c009861f750000075103987dd400001d640e61f7500775361f61f2d8401dd4df6187cb6100775309f61f2d85d4cb6c000261f7500775309861f2d8401dd4c00027cb6100775300261f2d8401dd4d851038b6100014d0000027c9401dd4c251038b610077537d640e2d8401dd4d86187cb61
noncomputable def c1298tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x50000003428000000009f590160000007d87d61c0800000027d6407020000003987d61c0800000103a0587027532db6187d87dd400001c009f61f757532db0987d87dd5d4cb6c27d861f757532db6186187dd5d4cb6df61861f757532db61f6187dd5d4cb6df61f61f75
noncomputable def c1298tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2111263271306010485) c1298tlrl c1298tlrr
noncomputable def c1298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 34049) c1298tll c1298tlr
noncomputable def c1298trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x77532c009441b3a0077537d87d640b800001400027d6360077530987d640b801dd4c27d85102e00775361f61440b801dd4d861f5902e00775361861440b801dd4c00985102e00775309861440b8000001640e8161e00000009f61f5878000001440e8161e00775300009440b801dd4df6185102e
noncomputable def c1298trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x1dd4cb61f61f59b800001c25103a0761dd4cb61861f59b877532c00987d66e1dd4cb09861f59b877532df6187d66e0001dd7d85103938000774261440e4e0001dd618510393877532d87d641b3a1dd4cb6185106ce877532df61441b3a0001dd002510393800077587d640e4e
noncomputable def c1298trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 537391540977539898) c1298trll c1298trlr
noncomputable def c1298trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1d4cb6c000251d431dd4cb7d87d851f80005340000009031dd4cb0987d851f877532d87d86147e1dd4cb0027d851f877532d861f6147e1dd4cb7d861851f877532c26186147e1dd4cb61861851f877532c00026147e0000077d640e81d877532c00000947e1dd4cb00261851f877532c27d86147e
noncomputable def c1298trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x75103a0756c00001d640e81d5b00000709f61f756dd4cb6df61f59d4300000740e61f756c00001d87d87dd5b7532db0987d6750dd4cb6d87d851d430000070027d6750dd4cb6df61851d437532db098614750dd4cb6d861851d437532db09f614750dd4cb6d861f59d43
noncomputable def c1298trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2111263261239614787) c1298trrl c1298trrr
noncomputable def c1298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2028583755894) c1298trl c1298trr
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 69684680222) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 44 4 6 0x5903a05103a061f61f09f61f7d861f61861f09861f40e61f00261f00009f7d87d86187d80987d80027d861f61809f6187d86186186180986180026185903985103980000987d87d66187d60987d60027d661f61409f6147d861461861409861400261400009461f5907d85106185100985100025107d640e61440e09440e000002000000), (unpackWindows 8 4 6 0x1dd7532db00775300014d1dd4cb000007000005000000), c1298t⟩
theorem c1298tlll_closed : every (GhostNGram.checkLocal c1298M c1298S 3) c1298tlll.values = true := by
  decide +kernel
theorem c1298tllr_closed : every (GhostNGram.checkLocal c1298M c1298S 3) c1298tllr.values = true := by
  decide +kernel
theorem c1298tll_closed : every (GhostNGram.checkLocal c1298M c1298S 3) c1298tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1381962146338297944) c1298tlll c1298tllr (by decide +kernel) c1298tlll_closed c1298tllr_closed
theorem c1298tlrl_closed : every (GhostNGram.checkLocal c1298M c1298S 3) c1298tlrl.values = true := by
  decide +kernel
theorem c1298tlrr_closed : every (GhostNGram.checkLocal c1298M c1298S 3) c1298tlrr.values = true := by
  decide +kernel
theorem c1298tlr_closed : every (GhostNGram.checkLocal c1298M c1298S 3) c1298tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2111263271306010485) c1298tlrl c1298tlrr (by decide +kernel) c1298tlrl_closed c1298tlrr_closed
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 3) c1298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 34049) c1298tll c1298tlr (by decide +kernel) c1298tll_closed c1298tlr_closed
theorem c1298trll_closed : every (GhostNGram.checkLocal c1298M c1298S 3) c1298trll.values = true := by
  decide +kernel
theorem c1298trlr_closed : every (GhostNGram.checkLocal c1298M c1298S 3) c1298trlr.values = true := by
  decide +kernel
theorem c1298trl_closed : every (GhostNGram.checkLocal c1298M c1298S 3) c1298trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 537391540977539898) c1298trll c1298trlr (by decide +kernel) c1298trll_closed c1298trlr_closed
theorem c1298trrl_closed : every (GhostNGram.checkLocal c1298M c1298S 3) c1298trrl.values = true := by
  decide +kernel
theorem c1298trrr_closed : every (GhostNGram.checkLocal c1298M c1298S 3) c1298trrr.values = true := by
  decide +kernel
theorem c1298trr_closed : every (GhostNGram.checkLocal c1298M c1298S 3) c1298trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2111263261239614787) c1298trrl c1298trrr (by decide +kernel) c1298trrl_closed c1298trrr_closed
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 3) c1298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2028583755894) c1298trl c1298trr (by decide +kernel) c1298trl_closed c1298trr_closed
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 3) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 69684680222) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 731989487
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3230c8332fcf7c3d3cf403200c7c3cfcf3f000003c00f300c3d
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33cccc33f0cff33333bf0e033830e303bc0e3c3bcce
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part061
