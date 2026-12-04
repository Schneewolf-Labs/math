import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c429M : Machine 4 := unpackMachine4 4405495207
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c8c032330c8c3320f3000031000000c000c300030d
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fcc30f3cc30c03f3c03330f8c33ecc00f3303
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 2) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 4405503207
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c8c032330c8c332000c40c310000030c00f300030d
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fcc30f3cc30c03f3c03330f8c33ecc00f3303
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 4405519207
noncomputable def c431tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30dcf300003100cc730c00000000c00c3003cc0
noncomputable def c431tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c8c0f2033c8c332000c8c032330c800f2
noncomputable def c431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c431tll c431tlr
noncomputable def c431trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf00c0c030f00c3003300f8cc3e30cfb3003
noncomputable def c431trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3f3c0f0cc3f300fcc30f3cc30c03c3c0f
noncomputable def c431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209667) c431trl c431trr
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c431t⟩
theorem c431tll_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tll.values = true := by
  decide +kernel
theorem c431tlr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tlr.values = true := by
  decide +kernel
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c431tll c431tlr (by decide +kernel) c431tll_closed c431tlr_closed
theorem c431trl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431trl.values = true := by
  decide +kernel
theorem c431trr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431trr.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209667) c431trl c431trr (by decide +kernel) c431trl_closed c431trr_closed
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 2) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 4405535207
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f003c8c03ecc00c033d0000030c0000c4c032
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 2) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 4405543207
noncomputable def c433tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3103f003fc0cff0033c00000030c0cc30333c0
noncomputable def c433tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf73ff100cf733f10c3c730f10cfc43ff1
noncomputable def c433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c433tll c433tlr
noncomputable def c433trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fe33fc8c03e303f80cf233cf4c032003c8c3f2
noncomputable def c433trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f30cfccf3c300f03ff8cffecc00c3f0f
noncomputable def c433tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c433trl c433trr
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c433t⟩
theorem c433tll_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tll.values = true := by
  decide +kernel
theorem c433tlr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tlr.values = true := by
  decide +kernel
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c433tll c433tlr (by decide +kernel) c433tll_closed c433tlr_closed
theorem c433trl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433trl.values = true := by
  decide +kernel
theorem c433trr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433trr.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c433trl c433trr (by decide +kernel) c433trl_closed c433trr_closed
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 2) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 4405551207
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8333d3ccf7f33dfc30000310000030c03c300033d
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03f30030c03cf00ffc3c8c03e003c830f23c3cbc03e
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 2) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 4405559207
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf2303c8c33d00cc4033d300c83cc0cf30330c00000030c0033000031
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fccc3c300f0f30f3cc3cc03f30030c30c033e333c8c03e30cfb30c3
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 2) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 4405575207
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cf4003100cc4033d033003cc00000030c0cc3033cc0
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330f333c8c03e003c8c0f2033cb3003
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 2) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 4405583207
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf0c03c30cf30cf803f2300fb3003300c80cf100cf43cc00000030c0000c400f2
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 2) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 4405591207
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3cf11dba72e80002e8807600089ae00013c44e0b7b722788ad00000114e08076000058a01dc89e22b40000002281000089e2274ee58113c50000000004000038113c30db96044f140fb722788ad
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x36e58008a4fdef689e1d1cee58008a4f01f689e1d1c0038002617000e89e1d1cfbda2787473b16000100cfb701135e2dedc044d789cba00089de3ef73c476eb7bdcf11dba01dc044d78974b8000403
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33771560378) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2278022600200010000), (unpackWindows 12 3 5 0xdef67dec07db974dedc7db807700ecdb96772c0038000), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 2) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33771560378) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 4405599207
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c8c0f2300c8033d30cf40332000c43cc0cf30330c00000030c0033000331
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fccc3c300f0f30f3cc3cc03f30030c30c033e333c8c03e30cf80cc3
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 2) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 4408647207
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff20ffc4c032003c833f10000000310c3c40ff1
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcfcc00c300f0cf3c0ffe303f803fe30ff8cffe
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 2) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 4568655207
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc034c0320ccc733310c0343031cc0c4f00000000c000000c40331
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f330fcc0cc300fcc03cc0ce03338ccf2303c80cf200338ccce
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 2) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 2) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 2) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 4575055207
noncomputable def c442tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc00c300f0c00330000c000000c0003c000c0c0
noncomputable def c442tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300d0ccc733310c03730313f30000310c0c40331
noncomputable def c442tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15552) c442tll c442tlr
noncomputable def c442trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ce033c8ccf20033800f20cc37330d300c8c0f2
noncomputable def c442trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0c03f300f0cc3c33333333b303300ccf3333
noncomputable def c442tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c442trl c442trr
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c442t⟩
theorem c442tll_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tll.values = true := by
  decide +kernel
theorem c442tlr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tlr.values = true := by
  decide +kernel
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15552) c442tll c442tlr (by decide +kernel) c442tll_closed c442tlr_closed
theorem c442trl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442trl.values = true := by
  decide +kernel
theorem c442trr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442trr.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c442trl c442trr (by decide +kernel) c442trl_closed c442trr_closed
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 4597455207
noncomputable def c443tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xffe0d0014fe600000702a77e4001e0d0014fe603fe0d0014fe603c1ba0000050800000000001003c1a9000001006e1a9000001006e1ba00000508
noncomputable def c443tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x54efca1d3fe1402a77570ffe1402a775700000000002281ffe140014f570ffe0d02a77e6001e140014f5703fe140014f5700001402a77570
noncomputable def c443tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1123756762693216) c443tlll c443tllr
noncomputable def c443tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xf0029ea9d101ff054efca353fff054efca35ffff054efca353fff0029fca358370d00002d25000f0029fca3501ff0029fca35ffff0029fca35
noncomputable def c443tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8370d0000a9e9ffff054eea9d101e0d0000a9e901ff054eea9d13fff0029ea9d1ffff0029ea9d10000054eea9d13fff054eea9d1
noncomputable def c443tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 35115696564689) c443tlrl c443tlrr
noncomputable def c443tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 33041183419685) c443tll c443tlr
noncomputable def c443trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xffff002a776aaffff00014f6aa000f002a776aa3fff002a776aa01ff00014f6aa000009dd53382000f00000068afc1b8000006aa3fff00014f6aa
noncomputable def c443trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1fff9dd53fc2fffff53d53fc2000ff9dd53fc201fff53d53fc2fc1b800153bb60000753d53fc2000ff53d53fc23ffff53d53fc2
noncomputable def c443trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1030793542582) c443trll c443trlr
noncomputable def c443trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xff029ea84f00007000028173fe0d0000ac3fffe0d0000ac3f01e0d00000483fffff9dd53fc23c1b80000a7cefc1b80000a7ce8370d00000483
noncomputable def c443trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xffe0d00153c5ffffff54eea84f01e0d00153c5f01fff54eea84f3ffff029ea84ffffff029ea84f0000754eea84f3ffff54eea84f
noncomputable def c443trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 35180121073743) c443trrl c443trrr
noncomputable def c443tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1125898259873730) c443trl c443trr
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 283522) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x2a77001530014f54eea029ea0000a0000200000), (unpackWindows 15 4 5 0xfffff3ffff01fff000fffc1b8ffff03fff001ff0000f08370dffe0d3fe0d01e0d0000700000), c443t⟩
theorem c443tlll_closed : every (GhostNGram.checkLocal c443M c443S 3) c443tlll.values = true := by
  decide +kernel
theorem c443tllr_closed : every (GhostNGram.checkLocal c443M c443S 3) c443tllr.values = true := by
  decide +kernel
theorem c443tll_closed : every (GhostNGram.checkLocal c443M c443S 3) c443tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1123756762693216) c443tlll c443tllr (by decide +kernel) c443tlll_closed c443tllr_closed
theorem c443tlrl_closed : every (GhostNGram.checkLocal c443M c443S 3) c443tlrl.values = true := by
  decide +kernel
theorem c443tlrr_closed : every (GhostNGram.checkLocal c443M c443S 3) c443tlrr.values = true := by
  decide +kernel
theorem c443tlr_closed : every (GhostNGram.checkLocal c443M c443S 3) c443tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 35115696564689) c443tlrl c443tlrr (by decide +kernel) c443tlrl_closed c443tlrr_closed
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 3) c443tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 33041183419685) c443tll c443tlr (by decide +kernel) c443tll_closed c443tlr_closed
theorem c443trll_closed : every (GhostNGram.checkLocal c443M c443S 3) c443trll.values = true := by
  decide +kernel
theorem c443trlr_closed : every (GhostNGram.checkLocal c443M c443S 3) c443trlr.values = true := by
  decide +kernel
theorem c443trl_closed : every (GhostNGram.checkLocal c443M c443S 3) c443trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1030793542582) c443trll c443trlr (by decide +kernel) c443trll_closed c443trlr_closed
theorem c443trrl_closed : every (GhostNGram.checkLocal c443M c443S 3) c443trrl.values = true := by
  decide +kernel
theorem c443trrr_closed : every (GhostNGram.checkLocal c443M c443S 3) c443trrr.values = true := by
  decide +kernel
theorem c443trr_closed : every (GhostNGram.checkLocal c443M c443S 3) c443trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 35180121073743) c443trrl c443trrr (by decide +kernel) c443trrl_closed c443trrr_closed
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 3) c443tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1125898259873730) c443trl c443trr (by decide +kernel) c443trl_closed c443trr_closed
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 3) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 283522) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 4600655207
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff10c0340ff10cfc733f10ffc43031cc0c4f00000000c000000c403f1
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf33ffb30330c03cc0fe30ff80ff2300c800f2003f80ffe
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 2) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 4603855207
noncomputable def c445tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034c31f0c40310003000f003031
noncomputable def c445tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8cf2c0c80f2c3cbcf2
noncomputable def c445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c445tll c445tlr
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0f30ccc0f333cffe0ffb3fe33fb03e03fb0fef3fbffe
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c445t⟩
theorem c445tll_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tll.values = true := by
  decide +kernel
theorem c445tlr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tlr.values = true := by
  decide +kernel
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c445tll c445tlr (by decide +kernel) c445tll_closed c445tlr_closed
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 4546295227
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300dcc0340031300c7c03100030c00c0000300003c003c00c
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03f30330c03cf00fcc3c8f0f2f00c800f20c3cbf0f2
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 2) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 4546295247
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df030031c0c700c0003c000030c0c
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33303ccf2c0c80f2c3cbcf2
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 4546295267
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df030031c0c700c0003c000030c0c
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3c8c33303f0f200cb03203c8cf2
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 4546295327
noncomputable def c449t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f003cb3033cc034c00d0c034c032000c4000c3003330000000030003c000000d
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c449t⟩
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 2) c449t.values = true := by
  decide +kernel
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 4546295387
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f0c0cf3033003cb300d300c8003300034c00c000c4f00000000300000030300d
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 2) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 4546295427
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f003cb3033cc034c00d0c034c032000c4003c300f330000000030003c000000d
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 4546295467
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034031c0c4c0dc0f0c3c0003c0000f3c3c
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc33f0ccc0fc3c8cf230cbc3203cbcf2
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 4546295487
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df0f0031c0c703c0003c0000f0c3c
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30cfc33303ccf2c0c80f2c3cbcf2
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 4546295527
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x228100018a08a04003aad3c3873622b4d581cd8aad356001dc015a6d00774d569b400000000401cd4800010000013c504000038ad3c38
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b9b69e234cee68000483000e0009c5c003e28271700014114e08077000068a3b9a000ac94ee6da6ab4500000114e080774f1468a
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94865949) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d3c4d5600ad3c515698ad3b4d58a080010000), (unpackWindows 4 3 5 0x1dc77340038000), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94865949) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 4546295567
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032000c4300dcc034c03c00000f000000f3c03c
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00fcc0cc300f3c03cf0f2003c830f2cc3cbf0f2
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 4568703207
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300d300c8c00dcccc4000d0c037303100cc4003100000f0000c0c43331
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f330fcc0cc300fcc03cc0ce03338ccf2303c80cf200338ccce
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 4597503207
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe2b436e4003b710db93b96000ac94077005682d01dd06e20b4ee5e20dc5000000008a04000437310000000000401cb480001003b9768371400006e62281
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b97686e93cee5e21ba4f3b96000120c0038002717000fb989c5c000621b99e72e82b41bb8077437358a00013114e08077000058a0001686e679cba37106ee
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xc437686e0dc005686e6dc40568620db41bb9880010000), (unpackWindows 4 3 5 0x1dc772c0038000), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 4600703207
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xd300343ff1ccfc40ff1cffc7303100fc4003100000f0000c0c433f1
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3f303303ff8cffe0c03c00fe303f800f2cc034c03203fc8c3fe
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 2) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 4603903207
noncomputable def c459tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc037c3100370310003c0000c4c31
noncomputable def c459tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbcf20fcb0f2f03703203c8cf2
noncomputable def c459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c459tll c459tlr
noncomputable def c459trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffbcfe0ffb0feffcb03e03f8cfe
noncomputable def c459trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0ffff8c33303cccf
noncomputable def c459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c459trl c459trr
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c459t⟩
theorem c459tll_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tll.values = true := by
  decide +kernel
theorem c459tlr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tlr.values = true := by
  decide +kernel
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c459tll c459tlr (by decide +kernel) c459tll_closed c459tlr_closed
theorem c459trl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459trl.values = true := by
  decide +kernel
theorem c459trr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459trr.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c459trl c459trr (by decide +kernel) c459trl_closed c459trr_closed
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 4549511207
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c032003c8300dcc034c032000c4c0310000300003c003c031
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03f30330c03cf00f00038c00ecc3c8f0f2fc3cbc00e
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 2) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 4565511207
noncomputable def c461tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cdc8a108687372a8421a1cdceaca868737201421a1cdcd950868000e2d5b8e0003c356e3800000000401cd480001000000ad58401cdc8002868
noncomputable def c461tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xee6d950d653b9a2843594ee68002d25000fab2b534ee68050d6500000008a040006ac228101e62d595c0079ab5657001e70d595c00006adca1d
noncomputable def c461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1983404640360) c461tll c461tlr
noncomputable def c461trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x77005ab3601dc286acd80772b5668a01dd0d59a28000595ab1e00016e50e08077000068a3b9b0843594000004538200016114e080770b5668a
noncomputable def c461trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b9b086b36cee6d95acdb3b9a286b36cee6aa1acdb000fab09c5c003eadc9d301dd086acd8ee68000483000e0009c5cee6805acdb
noncomputable def c461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31987968822) c461trl c461trr
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023991156069) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x356e421a5434286acad005a86acad585ab421054202842ca80050d595ab080010000), (unpackWindows 4 3 5 0x1dc77340038000), c461t⟩
theorem c461tll_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tll.values = true := by
  decide +kernel
theorem c461tlr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tlr.values = true := by
  decide +kernel
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1983404640360) c461tll c461tlr (by decide +kernel) c461tll_closed c461tlr_closed
theorem c461trl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461trl.values = true := by
  decide +kernel
theorem c461trr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461trr.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31987968822) c461trl c461trr (by decide +kernel) c461trl_closed c461trr_closed
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023991156069) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 4568711207
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf2303cb300dcccc4300d300cb303100cc4003100000f0000c0c43331
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f330fcc0cc300fcc03cc0ce03338c00e333c8000e00338ccce
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 4600711207
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc034c032cffc40ff10ffc4300d0cfc430f1cc3c4003100000f000003c733f1
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf0c03ccffecc0cc30cf30ff8c0fe00ff8003e00fc80ff2300f80ffe
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 4603911207
noncomputable def c464tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbc0dc0cb0310003c0000c4c0d
noncomputable def c464tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fbff200fb3f233cbcf20fc8ff2
noncomputable def c464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c464tll c464tlr
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0f30ccc0f333cffe0ffb3fe33fbc3e03fb0fef3fbffe
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c464t⟩
theorem c464tll_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tll.values = true := by
  decide +kernel
theorem c464tlr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tlr.values = true := by
  decide +kernel
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c464tll c464tlr (by decide +kernel) c464tll_closed c464tlr_closed
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 4568743207
noncomputable def c465tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf068002ea500016fd8a060de800058986fa00016240000002281000000004020d4800010086d200004000004bf6281
noncomputable def c465tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xeefdbf04f0daf32fc1dc36bccbf0770d800efc1dc36000ba940780172ab53c36003bf04003af32fc1
noncomputable def c465tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1034416041637) c465tlll c465tllr
noncomputable def c465tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c2a002f324f0ddbf6fc1dc376fdbf0770dcbf6fc1dc36efdbf04003cbf6fc13c372fdbf04003dbf6fc1
noncomputable def c465tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x86e00001cb8000665fb1e0001fb7ec780007ec538201e005cabb61b80172aed00000114e08078000068a
noncomputable def c465tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3782389841097) c465tlrl c465tlrr
noncomputable def c465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1034478907329) c465tll c465tlr
noncomputable def c465trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e1fb7f768078665fdda86e1997f76807801dfdda86e005e7728078017995686e005e655a1b801dfdda
noncomputable def c465trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c36002e5da1b87edfb6e3c1a002e5da1b8665fb6e01e0077edba1b801dfb6e01e1997edb80787edfb6e
noncomputable def c465trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2317267893722) c465trll c465trlr
noncomputable def c465trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c36003a1fc003dbf6817dc36002e19c003bbf68173c1a000120f70d8000483000e000a05c003cbf6817
noncomputable def c465trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdc376fda1ff70dcbf687f3c376fda1ff70dbbf687f3c36bcca1ff70daf3287f3c36efda1fcf0dcbf687f
noncomputable def c465trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3783195158655) c465trrl c465trrr
noncomputable def c465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3783195146614) c465trl c465trr
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2317134859706) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xfdbf997c0ef8179b7ed2fd9dfb2f32001c002c0010000), (unpackWindows 7 3 5 0x1b86cf0dc37001e078340038000), c465t⟩
theorem c465tlll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlll.values = true := by
  decide +kernel
theorem c465tllr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tllr.values = true := by
  decide +kernel
theorem c465tll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1034416041637) c465tlll c465tllr (by decide +kernel) c465tlll_closed c465tllr_closed
theorem c465tlrl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlrl.values = true := by
  decide +kernel
theorem c465tlrr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlrr.values = true := by
  decide +kernel
theorem c465tlr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3782389841097) c465tlrl c465tlrr (by decide +kernel) c465tlrl_closed c465tlrr_closed
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1034478907329) c465tll c465tlr (by decide +kernel) c465tll_closed c465tlr_closed
theorem c465trll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trll.values = true := by
  decide +kernel
theorem c465trlr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trlr.values = true := by
  decide +kernel
theorem c465trl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2317267893722) c465trll c465trlr (by decide +kernel) c465trll_closed c465trlr_closed
theorem c465trrl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trrl.values = true := by
  decide +kernel
theorem c465trrr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trrr.values = true := by
  decide +kernel
theorem c465trr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3783195158655) c465trrl c465trrr (by decide +kernel) c465trrl_closed c465trrr_closed
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3783195146614) c465trl c465trr (by decide +kernel) c465trl_closed c465trr_closed
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2317134859706) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 4571943207
noncomputable def c466tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8a0407bad70a4801ef05c2920fbbae0ba403eef05ae90007bae0ba4001ee05c2920fbbad6ba403eee05ae90007bad6ba403eee002e90000000001007352000040007b800ba4001ee05ae90007bc16ba40
noncomputable def c466tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x38174cdd01f2b5c174407cc1705d13ef2b82d744fbcc16b5d101f2b82d74407c81705d13ef2b5ad744fbc816b5d101f2b5ad744fbc800b5d13b9a000b29407c800b5d101f205ad74407cc16b5d1
noncomputable def c466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1983335368073) c466tll c466tlr
noncomputable def c466trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe05ae198003ae12dba3b9a002e1980002e1291e0000b5c2478000417091e01dc05c24d8000425238200000114e080002e1238201f705d3374003ad74cdd01f6b5d3374003c174cdd000eb853374077000068a
noncomputable def c466trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3ae12bcb000f05c2f2c07dc170bcb000eb5c2f2c0038170bcb01f605c2f2c07dad70bcb3b9a000120c003ae0b866000eb5c25b8003c16b866000eb5ae19807dad6b86601f705ae1980038002717
noncomputable def c466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33690138726) c466trl c466trr
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33690176733) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb84a0b82d7002e0b82e0b5ad6b02d6002c0010000), (unpackWindows 5 3 5 0xfb01dc77340038000), c466t⟩
theorem c466tll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tll.values = true := by
  decide +kernel
theorem c466tlr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlr.values = true := by
  decide +kernel
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1983335368073) c466tll c466tlr (by decide +kernel) c466tll_closed c466tlr_closed
theorem c466trl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trl.values = true := by
  decide +kernel
theorem c466trr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trr.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33690138726) c466trl c466trr (by decide +kernel) c466trl_closed c466trr_closed
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33690176733) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 4575143207
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cbc3dc0c80f2c0c7c310003c0000c4c3d
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0f30ccc0ff3c8ccef33bc0f
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 4600743207
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff7c3d33f7cfdc0c7c310003c0000c4c3d
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03ccfef3f8c33c3c8cf2fff703203cbcf2
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 4603943207
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f233c80f2c3cbcf2f0f7c3130f40310003c00c0c7032
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc33303cccf3ff83fecff8cfec0fb0fef3fbffe
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 4546375227
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4cccf330031c0300cc0003c0000330cc
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3c8c33303f0f2f0f703203c8cf2
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 4546375287
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4031c0c4c3dc330ccc0003c000333ccc
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0f33cbcf2c0c80f2c3c8c33
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 4546375327
noncomputable def c472tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc03c3000cc00c300f3000030330c00cc00fc0000c0330000000030003c0033300
noncomputable def c472tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3103330cccc00330fc0c3cc30c0cc0f033300c3c030c00c3f300000c0c0333c0c
noncomputable def c472tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212160) c472tll c472tlr
noncomputable def c472trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc32cccf4c03230cf73c3d00cf4333d330f7303d030f4c03d00cc4003d0c0f43c3d
noncomputable def c472trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330fcf03c330fcc03f3cf30c03c3c0fccccf3033cf0cc0cf2003c8c0f2333cb30f3
noncomputable def c472tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c472trl c472trr
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c472t⟩
theorem c472tll_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tll.values = true := by
  decide +kernel
theorem c472tlr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlr.values = true := by
  decide +kernel
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212160) c472tll c472tlr (by decide +kernel) c472tll_closed c472tlr_closed
theorem c472trl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trl.values = true := by
  decide +kernel
theorem c472trr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trr.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c472trl c472trr (by decide +kernel) c472trl_closed c472trr_closed
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 2) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 4546375387
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3303d00cc4303d33330c0cc0333000313f3000cc00f30030c000000f0003c30000cc
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330fcc03c330fccccc03330cccc300f333c8c0f2033c8c0320ccf7333d003cb3033
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 2) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 4546375427
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4cfcf3f0031f0f00fc0003c0030f30fc
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3c8c33303f0f2f0f703203c8cf2
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 4546375447
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df3f0031c0c70fc0003c0003f0cfc
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33303ccf2c0c80f2c3cbcf2
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 4546375487
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df3f0031c0c70fc0003c0003f0cfc
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33303ccf2c0c80f2c3cbcf2
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 4552783207
noncomputable def c477tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c40f10003c0000c70f1
noncomputable def c477tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffdc3f4cfd30f7c3d03f7cfd
noncomputable def c477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c477tll c477tlr
noncomputable def c477trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc338ff2ffcb00ef3c83f203cb0f233cb3f2
noncomputable def c477trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf30ccc0fcf38fceff3bc0f
noncomputable def c477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c477trl c477trr
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c477t⟩
theorem c477tll_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tll.values = true := by
  decide +kernel
theorem c477tlr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tlr.values = true := by
  decide +kernel
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c477tll c477tlr (by decide +kernel) c477tll_closed c477tlr_closed
theorem c477trl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477trl.values = true := by
  decide +kernel
theorem c477trr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477trr.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c477trl c477trr (by decide +kernel) c477trl_closed c477trr_closed
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 4555983207
noncomputable def c478tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4ff1ffc4c3dc0c43f10003c0000c73f1
noncomputable def c478tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbffd00cb0320ff73fdc3f4cfdf3f4ffd
noncomputable def c478tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c478tll c478tlr
noncomputable def c478trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33800ec0380cecfc8ff233cbcf20fcbff2
noncomputable def c478trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf30ccc0fcf38fceff3bc0f
noncomputable def c478tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c478trl c478trr
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c478t⟩
theorem c478tll_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tll.values = true := by
  decide +kernel
theorem c478tlr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tlr.values = true := by
  decide +kernel
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c478tll c478tlr (by decide +kernel) c478tll_closed c478tlr_closed
theorem c478trl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478trl.values = true := by
  decide +kernel
theorem c478trr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478trr.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c478trl c478trr (by decide +kernel) c478trl_closed c478trr_closed
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 4559183207
noncomputable def c479tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc403dcfc7cf10fc4ff1c3c703103c7c000000c0000c4cf1
noncomputable def c479tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303203cbffdcff4ffd00c8cfdf3f40fd30f7c3dc3f43fd
noncomputable def c479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c479tll c479tlr
noncomputable def c479trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce3f3b0cec0380ce0f38ff2ffc83f233cbcf2cfc800e
noncomputable def c479trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3fc0f033c00f00ccc33303f0cf
noncomputable def c479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c479trl c479trr
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c479t⟩
theorem c479tll_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tll.values = true := by
  decide +kernel
theorem c479tlr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tlr.values = true := by
  decide +kernel
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c479tll c479tlr (by decide +kernel) c479tll_closed c479tlr_closed
theorem c479trl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479trl.values = true := by
  decide +kernel
theorem c479trr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479trr.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c479trl c479trr (by decide +kernel) c479trl_closed c479trr_closed
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 4568783207
noncomputable def c480tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xecbbb74db1000e2ccf6c4003bb74db13b2e2cbb6c407600599ad65e001666b6ecb8b2edb13b16000b2940004f7428100014dd0a060b48000100000000004018b4800010000000008a06f058002ca5
noncomputable def c480tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x199ee8780006e9ba1e01d8000162800000453820001ba14e09978000058a3b2e2ccf704ecbd374db1bb2f4dd36c6ecbcf74db1000f3dd36c4ecbcf74db1000f4dd36c6ecb8b33dc1
noncomputable def c480tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3215784889777) c480tll c480tlr
noncomputable def c480trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f05800048365d9ba6e978ec5800048365d999ee97997665dba5e01d999ee9780766e9ba5e65d9ba6ef49976667bbd201d9ba6ef4997665dbbd265d80165d3807665dbbd201d999eef4807665dba5e
noncomputable def c480trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b2f4dd19beecbd37466f3b2f3dd19bcecbbb7466fbb2eedd19beecbcf7466f3b2e2ccd9bcecb8b2e66fbb2e2cb99bc003d374617000eedd185c003cf74617bb2e000a19eecb8b3366f
noncomputable def c480tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939533847) c480trl c480trr
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749662669754) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1ba6f33de5db00b34dd27ba3b7416662cb80010000), (unpackWindows 9 3 5 0x5d973b2ecbc197600ecbc16762c0038000), c480t⟩
theorem c480tll_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tll.values = true := by
  decide +kernel
theorem c480tlr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tlr.values = true := by
  decide +kernel
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3215784889777) c480tll c480tlr (by decide +kernel) c480tll_closed c480tlr_closed
theorem c480trl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480trl.values = true := by
  decide +kernel
theorem c480trr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480trr.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939533847) c480trl c480trr (by decide +kernel) c480trl_closed c480trr_closed
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 2) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749662669754) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 4575183207
noncomputable def c481tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7de697a38001378e692007dd297a3801f71cd28e007d8057a3801f77a5e8e007de694a3801f62bd28e007dd294a38000000004018b4800010001f77a528e007dd2f4a38
noncomputable def c481tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38af4bed000f4bd2fb4003de94bed000e2bc72c4003d294bed000f9a52fb4ec58002ba500011cd2e94000529789d00014bc4a04000669728100017a5e27407600578ad
noncomputable def c481tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c481tll c481tlr
noncomputable def c481trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x760af475e01d94bd1d780765e9475e01d99a5dd18076529475e01d99a51d78076005774601d94a5dd18076000058a00017894e0800052e5382000178e64780765e97746
noncomputable def c481trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38aeedb3000f4bbb6cc003de8edb3000f9a5d85c003d28edb3000f9a3b6cc003d2f1617000f4a5d85c00380026173b16000120c0004732483000e2bc585c003de97617
noncomputable def c481tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31750047582) c481trl c481trr
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x178e734bde97a52e015e39a52f415e99a52f4a5294a5e22bc40010000), (unpackWindows 4 3 5 0x1d8762c0038000), c481t⟩
theorem c481tll_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tll.values = true := by
  decide +kernel
theorem c481tlr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tlr.values = true := by
  decide +kernel
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c481tll c481tlr (by decide +kernel) c481tll_closed c481tlr_closed
theorem c481trl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trl.values = true := by
  decide +kernel
theorem c481trr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trr.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31750047582) c481trl c481trr (by decide +kernel) c481trl_closed c481trr_closed
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 2) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 4584783207
noncomputable def c482tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f73f13fc7ff1c0c4c310003c0000c43f1
noncomputable def c482tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ffdfff7032f3f43fd03f70fd33f73fd
noncomputable def c482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c482tll c482tlr
noncomputable def c482trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffb03e03fb0fecfc8ff233cbcf20fcbff2
noncomputable def c482trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0f3ffbffe30cfc0f
noncomputable def c482tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c482trl c482trr
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c482t⟩
theorem c482tll_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tll.values = true := by
  decide +kernel
theorem c482tlr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tlr.values = true := by
  decide +kernel
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c482tll c482tlr (by decide +kernel) c482tll_closed c482tlr_closed
theorem c482trl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482trl.values = true := by
  decide +kernel
theorem c482trr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482trr.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c482trl c482trr (by decide +kernel) c482trl_closed c482trr_closed
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 4587983207
noncomputable def c483tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f4ff1ffc4c3dc0c43f10003c0000c73f1
noncomputable def c483tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb03230cbc32cff4ffd33f7cfd0ff7ffd
noncomputable def c483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c483tll c483tlr
noncomputable def c483trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3f8c3ef0fb0fe3fcbff2f3c83f2cfcb03e
noncomputable def c483trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccf30cfc33cff8ffefff8c0f
noncomputable def c483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c483trl c483trr
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c483t⟩
theorem c483tll_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tll.values = true := by
  decide +kernel
theorem c483tlr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tlr.values = true := by
  decide +kernel
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c483tll c483tlr (by decide +kernel) c483tll_closed c483tlr_closed
theorem c483trl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483trl.values = true := by
  decide +kernel
theorem c483trr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483trr.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c483trl c483trr (by decide +kernel) c483trl_closed c483trr_closed
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
