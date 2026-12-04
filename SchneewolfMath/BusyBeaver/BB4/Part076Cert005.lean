import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c434M : Machine 4 := unpackMachine4 1099439267
noncomputable def c434tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1491700a622440007d162149d12917002622445245c00988911291700a622440001c000248500007458252140000000000800748d000002005e25c00002821789700000a28
noncomputable def c434tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1a5242984585d0000000851c0a45e20002985d1d290a6116175f4a42984585d0001d16213d24001f45884f49000011609140400000984581d00748000260d4001a45885d51
noncomputable def c434tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 34049) c434tll c434tlr
noncomputable def c434trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x74a4298457627d290a6115d8874a4098457627d29026115d89a5240984576200069162150fa45e200009762007480000342800006213da1e007498458909a45e200029762
noncomputable def c434trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x7d26116219301a518458864d291700a6118b5245c0298462c01d26116219301a518458921800006116090300001885d7da800006213da7e01f498458921800070026114b
noncomputable def c434tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 463049710655330) c434trl c434trr
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1620133634) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x45885845800a600098298442611000291609000080000), (unpackWindows 13 3 6 0x1a5247d29074a491788001f0006949174a45c069401f4801d20001c0000), c434t⟩
theorem c434tll_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tll.values = true := by
  decide +kernel
theorem c434tlr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tlr.values = true := by
  decide +kernel
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 34049) c434tll c434tlr (by decide +kernel) c434tll_closed c434tlr_closed
theorem c434trl_closed : every (GhostNGram.checkLocal c434M c434S 2) c434trl.values = true := by
  decide +kernel
theorem c434trr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434trr.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 463049710655330) c434trl c434trr (by decide +kernel) c434trl_closed c434trr_closed
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 2) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1620133634) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 1109039267
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3400f1033c43ccc0f03030cc000c73cc0ccc0330c00f00000000c0033000cf000300c
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330c0cc3c3330c38c00e330380033003c8cc3230cc800cd33034c30d300c803f2
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 2) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 1112239267
noncomputable def c436tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3330c0c3333c0ccc0303c0c0cc3330c0cf3033c00000033000ccc00300c
noncomputable def c436tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33034c30dcccc40cf1300373c3100cc73031000c430310f0c43331
noncomputable def c436tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c436tll c436tlr
noncomputable def c436trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc8c00e303c80cf2333c8cc3230cc8cccd303340ccd300c800f2
noncomputable def c436trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccf33330f0cf3c3300cccccce0c0ccc0ce30c3800ce0333b3033
noncomputable def c436tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c436trl c436trr
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c436t⟩
theorem c436tll_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tll.values = true := by
  decide +kernel
theorem c436tlr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tlr.values = true := by
  decide +kernel
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c436tll c436tlr (by decide +kernel) c436tll_closed c436tlr_closed
theorem c436trl_closed : every (GhostNGram.checkLocal c436M c436S 2) c436trl.values = true := by
  decide +kernel
theorem c436trr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436trr.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c436trl c436trr (by decide +kernel) c436trl_closed c436trr_closed
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 2) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 1118639267
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf1300343ccc0f03030cc000c730c0cf3033c00000033000ccc00300c
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3300cccc30e30038cc0e0c0ccc332003c8c03230c3400cd330c803f2
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 2) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 1125039267
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf1300343ccc0f03030cc000c730c0cf3033c00000033000ccc00300c
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3300cccc33e300f8cc3e0c0ccc332003c8c03230c3400cd330c803f2
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 2) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 1134639267
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f34c0320333400cd30334c3cd033c43ccc000c4300c0000330000c330c00d
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f3cffcf30f30cccc3f33cf3cc3033cc0ccc33e00fc8c03e33cf80333
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 2) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 1141039267
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3003400f1033c43ccc0f03030cc000c73cc0cc3003cc0ccc000000cc0033c000c300300c
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333030cc3c3330cf8c03e330f83033003c8cc3230cc800cd00c34c30d300c803f2
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 2) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 1144239267
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00d03fc43ff10f3c430f1033c433f10ff303ccc0cf30300c0000330000c3300031
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc033303ff803fe30ff8cffe303f8c03e30cf803f2300c800f203fc8ccfe
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 2) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 2) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 2) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 1150639267
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf340cf13003400cd0c3303ccc0000330000c0300031
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cc033303ccc30f330cf8cf3e003c803f2300f83033
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 1157039267
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032c0c400dc034c0cf03000c0000c00c030031
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cfcce00cf033033b0cec3c8cf2f3c8cce
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 1160239267
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c800dc037032f0300310000c003033031
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc33c338cce33cbcf2033bcce
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 1163439267
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c034032c0c8031c0c4c0c0000c00f03000d
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cfcce00cf033033b0cef3c800ec038cce
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 1173039267
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c4300c0f030003100c033300000033000cf00330c0
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33003c800ce0c0cccc3233034c30d300c8c332
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 2) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 1176239267
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333130034003100cc43331cc030330c0000330000c033330c
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cc0cce333383033333c800ce003c8c0f2033c8c0ce
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 2) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 1179439267
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00d33034300c0f0300031ccc0030c0000033000cf00330c0
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc00ce0c0cc0c3300cc8c33230c34c032330c800f2
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 2) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 1182639267
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf2303c8003130034c032cc030330c0000330000c033330c
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccf303300ccc333303338ccce333c800ce303383033
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 2) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 1189039267
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c800dc037032f0300310000c003033031
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc33c3f8cfe33cbcf203fbcfe
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 1205039267
noncomputable def c451tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf0330c000f0033c0ccc033f00000033000cf00030c0
noncomputable def c451tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33034003103cc4c00d0cc303f0ccc0303c0ccf03330cc
noncomputable def c451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c451tll c451tlr
noncomputable def c451trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c8cf32003c8c0f2300c8cc3230c340f0d33c34c332
noncomputable def c451trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c33cc0cc0c330f0ccc0fe300f8cc3e003f83033
noncomputable def c451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c451trl c451trr
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 4 3 2 0xcc3300), c451t⟩
theorem c451tll_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tll.values = true := by
  decide +kernel
theorem c451tlr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tlr.values = true := by
  decide +kernel
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c451tll c451tlr (by decide +kernel) c451tll_closed c451tlr_closed
theorem c451trl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451trl.values = true := by
  decide +kernel
theorem c451trr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451trr.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c451trl c451trr (by decide +kernel) c451trl_closed c451trr_closed
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 1208239267
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc403f10cfc40ff10cf303fcc0000330000c0300031
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303330ff80ffe33ff800fe300c800f203fc8c0fe
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 2) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 1211439267
noncomputable def c453tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff33ccc3f33c0c0000c003030ccc
noncomputable def c453tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cb0f233cb032c0c400dc0340f2
noncomputable def c453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c453tll c453tlr
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03330cfffecff8ffe00cfcfec3f8cfec0fb3f23fcbff203f83fe
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c453t⟩
theorem c453tll_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tll.values = true := by
  decide +kernel
theorem c453tlr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tlr.values = true := by
  decide +kernel
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c453tll c453tlr (by decide +kernel) c453tll_closed c453tlr_closed
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 1214639267
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc8c00d300c800f20cf303fcc0000330000c0300031
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff300fcc33f303fcccffe303f8c3fe03ff83033
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 2497839267
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30034003100034000c000003000cc000300c
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c03f303fcc3033300c800f2000cc00f3
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 8897839267
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c4300c0f030003100c033300000033000cf00330c0
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf003c830330f0cccc3233034c30d300c8c332
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 11457839267
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33034030d0f03000313003430c0cc3033c00000033000ccc00300c
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc00cf0f0cc00f300fcc00f20c0cc0332300c8cc3230cc80c33
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0ccc00), (unpackWindows 3 3 2 0x3300), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 15297839267
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300c800f20c0cc00310000330000c030c00d
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 2) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 20494663267
noncomputable def c459tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3310ccc400310cc33330ccc0c4ccc00c030c0c000003300003303300c
noncomputable def c459tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff033f03338cccec00fc0cf2333c800f2300f4c032303c8c0ce
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c459t⟩
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tl.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tr.values = true := by
  decide +kernel
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 2) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 94663267
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303100cc7330ccc030330c000c40cc03330000c000003300030300300c
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303ccc0cccce303380cce00c0cc0f2033c8c032cccc4c03d003c8ccf2
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 2) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 158663267
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf2c0f7032c3c4c3103c403d00c4cccf330c0c0000c00f033031
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03cc0cf03f00f0ce300c303c038ff2ffc83f233cbcf2cfc80ce
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 222663267
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8c3100f703df0300310000c003033031
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0c0cec3c8cf2f3cb0ce
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 414663267
noncomputable def c463tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c00ff033cc0cc3003cc00cf033300cfc000c00000033000cf00030c0
noncomputable def c463tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c73cf1cfcc430f1cc3c73031cf0c43c0c0c0300c0c000c73331
noncomputable def c463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212928) c463tll c463tlr
noncomputable def c463trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c8033203cf4cf3d300c8cc3d00cf73ff1ccfc43ff1300f4c33d
noncomputable def c463trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c3f0303f38cfce0cc0cccce00f3800f203cc8cf3230338c3ce
noncomputable def c463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c463trl c463trr
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c463t⟩
theorem c463tll_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tll.values = true := by
  decide +kernel
theorem c463tlr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tlr.values = true := by
  decide +kernel
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212928) c463tll c463tlr (by decide +kernel) c463tll_closed c463tlr_closed
theorem c463trl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trl.values = true := by
  decide +kernel
theorem c463trr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trr.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c463trl c463trr (by decide +kernel) c463trl_closed c463trr_closed
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 478663267
noncomputable def c464tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0333cc0ccf033fc0ccc033f00000033000cf00330c0
noncomputable def c464tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f1cccc43f31cfcc73c31000c73031030c43331
noncomputable def c464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c464tll c464tlr
noncomputable def c464trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc8cf3d300c8cc32030f4cc3dccfc73ff1300f4c33d
noncomputable def c464trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0333f3803030cc0cccce003c8c0ce03338c3ce
noncomputable def c464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c464trl c464trr
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c464t⟩
theorem c464tll_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tll.values = true := by
  decide +kernel
theorem c464tlr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tlr.values = true := by
  decide +kernel
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c464tll c464tlr (by decide +kernel) c464tll_closed c464tlr_closed
theorem c464trl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trl.values = true := by
  decide +kernel
theorem c464trr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trr.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c464trl c464trr (by decide +kernel) c464trl_closed c464trr_closed
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 2) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 542663267
noncomputable def c465tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c0cff0330c00fc033f00cf3033c000cc0330000000030000f0033300
noncomputable def c465tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c73cf1cccc43f31cfcc43c31cf0c430310f0300031cc0c43331
noncomputable def c465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c465tll c465tlr
noncomputable def c465trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c8c332000c8c032030c8cc3d30cf4c03dcffc4003d030f4cf3d
noncomputable def c465trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c3f0333f38000300c0c0cce3333800ce003c80c0e30338c3ce
noncomputable def c465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c465trl c465trr
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c465t⟩
theorem c465tll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tll.values = true := by
  decide +kernel
theorem c465tlr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlr.values = true := by
  decide +kernel
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c465tll c465tlr (by decide +kernel) c465tll_closed c465tlr_closed
theorem c465trl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trl.values = true := by
  decide +kernel
theorem c465trr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trr.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c465trl c465trr (by decide +kernel) c465trl_closed c465trr_closed
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 862663267
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8c3100f703df0300310000c003033031
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccc0cec3c8cf2f3cb0ce
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 1054663267
noncomputable def c467tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf30030c0cc3000cc0ccc033f00000033000cf00000c0
noncomputable def c467tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333330c0fc333f0c0f0333c0ccff00300ccc030330c
noncomputable def c467tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209856) c467tlll c467tllr
noncomputable def c467tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc40031cc0c73c31cf33333cccc3300ccc333333fcc
noncomputable def c467tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3dccfc73ff1300f43cf1cfcc430f1cc3c73cf1
noncomputable def c467tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c467tlrl c467tlrr
noncomputable def c467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49356) c467tll c467tlr
noncomputable def c467trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c800f2303c80cf2330c8c33230cf4cf3d300c8cf32
noncomputable def c467trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c38cc0e00c3b030e300380c0e33fc8000ec003b0c0e
noncomputable def c467trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c467trll c467trlr
noncomputable def c467trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cccfce000ccc0333333803cec3c38cf0e30338c3ce
noncomputable def c467trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f33ccccc0f330fccf3c33030cccc330f0cc3333
noncomputable def c467trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c467trrl c467trrr
noncomputable def c467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c467trl c467trr
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c467t⟩
theorem c467tlll_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tlll.values = true := by
  decide +kernel
theorem c467tllr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tllr.values = true := by
  decide +kernel
theorem c467tll_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209856) c467tlll c467tllr (by decide +kernel) c467tlll_closed c467tllr_closed
theorem c467tlrl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tlrl.values = true := by
  decide +kernel
theorem c467tlrr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tlrr.values = true := by
  decide +kernel
theorem c467tlr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c467tlrl c467tlrr (by decide +kernel) c467tlrl_closed c467tlrr_closed
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49356) c467tll c467tlr (by decide +kernel) c467tll_closed c467tlr_closed
theorem c467trll_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trll.values = true := by
  decide +kernel
theorem c467trlr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trlr.values = true := by
  decide +kernel
theorem c467trl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c467trll c467trlr (by decide +kernel) c467trll_closed c467trlr_closed
theorem c467trrl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trrl.values = true := by
  decide +kernel
theorem c467trrr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trrr.values = true := by
  decide +kernel
theorem c467trr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c467trrl c467trrr (by decide +kernel) c467trrl_closed c467trrr_closed
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c467trl c467trr (by decide +kernel) c467trl_closed c467trr_closed
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 2) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 1182663267
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c80031cc0c4c03dcc030330c0000330000c033330c
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333333333803330ccccc0ce303c80cf2333c80cce
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 2) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 126663267
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303d00c8c3100c703100f7c0c033000c0000c0030330cc
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0c3c3030f0c3cf0c03e03f8cf203cb0f2f3cb0fe
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 254663267
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8c3100f703df0300310000c003033031
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0c0fec3c8cf2f3cb0fe
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 446663267
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf0cc0fe0c30c03f2300c800f2300fb30310c330003100c300000cc000300c03c30c03d
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 2) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 510663267
noncomputable def c472tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33031ccf333fcc000c43f0c0000330000c03330cc
noncomputable def c472tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33dcffc4c03d00cf733f10c3c730f10cfc43ff1
noncomputable def c472tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c472tll c472tlr
noncomputable def c472trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fe33fc8c03e303f80cf233cf4c032003c8c3f2
noncomputable def c472trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc3ccf0c0fc30ff0f30c303ff8cffe0c30c33c3
noncomputable def c472tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c472trl c472trr
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c472t⟩
theorem c472tll_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tll.values = true := by
  decide +kernel
theorem c472tlr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlr.values = true := by
  decide +kernel
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c472tll c472tlr (by decide +kernel) c472tll_closed c472tlr_closed
theorem c472trl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trl.values = true := by
  decide +kernel
theorem c472trr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trr.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c472trl c472trr (by decide +kernel) c472trl_closed c472trr_closed
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 2) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 574663267
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f10ffc430f1000c730310f3c433c00ff0030c00000330000f300300c
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c303f0c0ffe303f803fe0330c0f32003c8c03200cf40f3d00cc80f3e
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 2) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 766663267
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f7032c0c4c3100f4cccf330c0c0000c00f030031
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f3cc3f3cfcc0fec3fbcf2c3c8cf2c0f8cf3
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 1086663267
noncomputable def c475tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf300fcccc33003cc30f333fc00c0300fc00000330000ff003f0c
noncomputable def c475tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3d33cf43ff1cffc4c03d03cc433f1cff300031cc0c733f1
noncomputable def c475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c475tll c475tlr
noncomputable def c475trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff80ffe303f803fec0ff8c03e003f8c3f2003c80cf233fcb00fe
noncomputable def c475trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3cffcf33f303fcccff300fccc3f333ff830f3cc3cc33f3
noncomputable def c475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200702) c475trl c475trr
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c475t⟩
theorem c475tll_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tll.values = true := by
  decide +kernel
theorem c475tlr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tlr.values = true := by
  decide +kernel
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c475tll c475tlr (by decide +kernel) c475tll_closed c475tlr_closed
theorem c475trl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trl.values = true := by
  decide +kernel
theorem c475trr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trr.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200702) c475trl c475trr (by decide +kernel) c475trl_closed c475trr_closed
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 2) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 1214663267
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032000c73031300f433cc0000330000c0303fcc
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc0ffe03fc8c0fe30ff8cffe
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 2) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 94679267
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3310c0c73031ccc33300c0cc30003133300c0c003303300000000c00000300300c
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330300c0c330333338c0ce0333b3003333c8c0f2033c8c032cccc4c03d003c800ce
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 2) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 120279267
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc733f10c0c7303100fc433cc0ff33300000000c0000c0300031
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ffb3003303f8c3fe03ff800f203fc8c03d0ffc73ff1300c800fe
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 2) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 126679267
noncomputable def c479tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc0030300ccc033300000000c0000c000000c
noncomputable def c479tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x32000f7003d300f43031303300031c00c73031
noncomputable def c479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196812) c479tll c479tlr
noncomputable def c479trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003003fb00fe303f8003e003cb00f2303cb003e
noncomputable def c479trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0cc3c30cf0c03c30030f00c33030f03c3
noncomputable def c479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c479trl c479trr
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c479t⟩
theorem c479tll_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tll.values = true := by
  decide +kernel
theorem c479tlr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tlr.values = true := by
  decide +kernel
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196812) c479tll c479tlr (by decide +kernel) c479tll_closed c479tlr_closed
theorem c479trl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479trl.values = true := by
  decide +kernel
theorem c479trr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479trr.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c479trl c479trr (by decide +kernel) c479trl_closed c479trr_closed
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 2) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 542679267
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330030000c300300038c032003c8c00e300f40031000f730000000030000c0300032
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 2) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 568279267
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc430f10cfc40ff10cf303fcc0000330000c0300031
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00cc3fe03ff8cffe300f8c0fe300c800f203fc803fe
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 2) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 574679267
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf40031300f43cc00000330000c300300c
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30c30c30330c033e00cc800f2300fb3003
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 2) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 1857879267
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc03003ccf203cb0f2f3cb03dc0c403df0300003000c0c00c7032
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 8257879267
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3003c3003300c800f2cc00c0031000f730000000030000c030c03d
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 2) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 21057879267
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc4c03dccc33300c0cc300031cf3000cc00f30030c0000033000cc300300c
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc33fcf30f30c30f30cc03fcc00c0cf2333c800f230cf4c032303c830c3
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 2) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 23617879267
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc0300fccf203cb0f2f3cb03dc0c403df0300003000c0c00c7032
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 789079267
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0cfc30031f03030c0000c00303330c
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cfcf2333bcce03cb0f200f703dc0c8cf2
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 792279267
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf733d00f703df0f4031c0c4c0c0000c00f033c31
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f338c33f0cccf2f3c80f2fcf7032c3c8cce
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 795479267
noncomputable def c489tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22810001a85a674003eb3ab40000f9d42d41d35800028101da02ead00003973ab4000000000400ee48000100000e0009c50003e73ab40
noncomputable def c489tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4d7ace73a413580b9ce904d65ce73a4135e739ce904d79ceb304135eb3acc101dc000a69400397569b504d65ceb304f358005ce9
noncomputable def c489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 108358045) c489tll c489tlr
noncomputable def c489trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9eb39d2e00279d674b807980b9d2e00265ce74b8009e739d2e01dc00012280006750a1e00000114e0800067503820001a850e08ee98005d2e
noncomputable def c489trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x27ace976c07980ba5db00265ce976c009e73a5db0001acea138ee9800058b01dc02ea138003973a84e00019cea138009e7505db
noncomputable def c489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 963970746) c489trl c489trr
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83189144809) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6b3ace745ce805d6759d6739ce4b9c80b9cea000140010000), (unpackWindows 6 3 5 0xee980f3002603b80038000), c489t⟩
theorem c489tll_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tll.values = true := by
  decide +kernel
theorem c489tlr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tlr.values = true := by
  decide +kernel
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 108358045) c489tll c489tlr (by decide +kernel) c489tll_closed c489tlr_closed
theorem c489trl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trl.values = true := by
  decide +kernel
theorem c489trr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trr.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 963970746) c489trl c489trr (by decide +kernel) c489trl_closed c489trr_closed
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 2) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83189144809) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 827479267
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf2c0f7032f0c4031c0c403d3f30cccf330c0c0000c00f033fcc
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc333ffbffe0ff8cfef3fb3fec0f8ff2ffc83f233cbcf2cfcb0fe
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 1038679267
noncomputable def c491tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30ccc030330cccc3300c000003300000300300c
noncomputable def c491tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cc7033130cc7003130333c0cc000c40331
noncomputable def c491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c491tll c491tlr
noncomputable def c491trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33cbc0f2033cb00f2f00f4c032003c8c0f2
noncomputable def c491trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cf000e000ccfcf2f33c83cf2cf3cbfcf2
noncomputable def c491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c491trl c491trr
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c491t⟩
theorem c491tll_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tll.values = true := by
  decide +kernel
theorem c491tlr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tlr.values = true := by
  decide +kernel
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c491tll c491tlr (by decide +kernel) c491tll_closed c491tlr_closed
theorem c491trl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trl.values = true := by
  decide +kernel
theorem c491trr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trr.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c491trl c491trr (by decide +kernel) c491trl_closed c491trr_closed
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 2) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 1054679267
noncomputable def c492tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300c0f3033cc00c03330c00000330000c3000cc0
noncomputable def c492tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf40331300f4c3ccccc30c0cc00f300031
noncomputable def c492tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c492tll c492tlr
noncomputable def c492trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccec003800cec03380cf2300c800f2303c8ccf2
noncomputable def c492trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cf30f30f3ccc333300cf303300ccc30f3
noncomputable def c492tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199886) c492trl c492trr
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c492t⟩
theorem c492tll_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tll.values = true := by
  decide +kernel
theorem c492tlr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tlr.values = true := by
  decide +kernel
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c492tll c492tlr (by decide +kernel) c492tll_closed c492tlr_closed
theorem c492trl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492trl.values = true := by
  decide +kernel
theorem c492trr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492trr.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199886) c492trl c492trr (by decide +kernel) c492trl_closed c492trr_closed
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 2) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 1086679267
noncomputable def c493tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc33003cc0c0303f0c303300fc00ff0033c0000033000ccf033fc0
noncomputable def c493tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c80cf203cf4cf3d300c8003103cc4cfccccf300fcccff30c03d
noncomputable def c493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c493tll c493tlr
noncomputable def c493trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ff8cffec0ff8c3fe03ffb00fe303f8c03e33fcb003e003f803fe
noncomputable def c493trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3cffcf33f303fcccff300fccc3f3303cc30f3cc3cc33f3
noncomputable def c493tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c493trl c493trr
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c493t⟩
theorem c493tll_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tll.values = true := by
  decide +kernel
theorem c493tlr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tlr.values = true := by
  decide +kernel
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c493tll c493tlr (by decide +kernel) c493tll_closed c493tlr_closed
theorem c493trl_closed : every (GhostNGram.checkLocal c493M c493S 2) c493trl.values = true := by
  decide +kernel
theorem c493trr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493trr.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c493trl c493trr (by decide +kernel) c493trl_closed c493trr_closed
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 2) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 1182679267
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c80031300f4c032cc030330c0000330000c033330c
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33333cc0cc03330cccc0cce033c8ccf230338ccce
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 2) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 1208279267
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff1000c433f103fc433cc0000330000c0303fcc
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cc0ffe33ff8c0fe300c800f203fc8c3fe
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 2) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 1214679267
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2000c4c03d300c833cc0000330000c0303fcc
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcccffe303f8c3fe03ffb3033
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 2) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 8897879267
noncomputable def c497tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3003f00cfc0330c000c003300000033000cf0033300
noncomputable def c497tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33d300f40c3d330f40031cff00300c0f0300c31
noncomputable def c497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209856) c497tll c497tlr
noncomputable def c497trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccf3c330cccf333333cc800f2300c8cc3230ccb3033
noncomputable def c497trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf0333ccccf30f3f3ff3cc3cf3cf3ccfccc0cf
noncomputable def c497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c497trl c497trr
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c497t⟩
theorem c497tll_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tll.values = true := by
  decide +kernel
theorem c497tlr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tlr.values = true := by
  decide +kernel
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209856) c497tll c497tlr (by decide +kernel) c497tll_closed c497tlr_closed
theorem c497trl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trl.values = true := by
  decide +kernel
theorem c497trr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trr.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c497trl c497trr (by decide +kernel) c497trl_closed c497trr_closed
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 2) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 1895267
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc333cc00c033300ccc3000cc00000330000c3003cc0
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c800f2303c80cf200cf4c33d000c40331300f4c032
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 2) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 7694703267
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x31030c73cc00c0303c0c00c033300000033000cf00330c0
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0333cc332003c803ce30cf4c0320f3c4c03d330f4cc32
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 2) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
