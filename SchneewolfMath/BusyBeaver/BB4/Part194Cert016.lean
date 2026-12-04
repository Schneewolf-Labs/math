import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c1431M : Machine 4 := unpackMachine4 20494815277
noncomputable def c1431tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x1de88ad6bce801de85ad6bce8002a85ad6bce8000158af31464000155af31464000ef8af31464000150473146401de800011cd8000008af31cc80000704731cc8000005af31cc80000000000180000ef0000040c000075af31cc8000ef5af31464
noncomputable def c1431tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x15045796a1000ef8ad796a1000158ad796a1000ef5ad796a1000005e639a9d000008e639a9d000155ad796a100007000037950000000003281000005e639281002a80022bce801de80456bce8002a80456bce83bd0700000281000075e639795
noncomputable def c1431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2922907090152) c1431tll c1431tlr
noncomputable def c1431trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x8af2d956002a800239d46000005af2d95601de804579d4601de88ad79d46002a88ad79d46002a804579d4601de85ad79d46000075af2d93e000070472d93e00000cc72538201de800000382000000006538201de800005b1e002a85ad79d46
noncomputable def c1431trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x551a000115e73bd1a0022b5e70551a0022b5e73bd1a0456b5e73bd1a8ad6b5e70551a8ad6b5e70551a0456b5e73bd1a5ad6b5e700012045798b7000f2002398b7000128ad798b7000125ad798b7000f25ad798b7000f28ad798b70551a5ad6b5e7
noncomputable def c1431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1052327117064343) c1431trl c1431trr
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1026499516065) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0x5e63900239045798ad795ad79047318af315af31000110022b0456b8ad6b5ad6b0000300000), (unpackWindows 6 4 5 0x15000ef002a801de80000700000), c1431t⟩
theorem c1431tll_closed : every (GhostNGram.checkLocal c1431M c1431S 3) c1431tll.values = true := by
  decide +kernel
theorem c1431tlr_closed : every (GhostNGram.checkLocal c1431M c1431S 3) c1431tlr.values = true := by
  decide +kernel
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 3) c1431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2922907090152) c1431tll c1431tlr (by decide +kernel) c1431tll_closed c1431tlr_closed
theorem c1431trl_closed : every (GhostNGram.checkLocal c1431M c1431S 3) c1431trl.values = true := by
  decide +kernel
theorem c1431trr_closed : every (GhostNGram.checkLocal c1431M c1431S 3) c1431trr.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 3) c1431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1052327117064343) c1431trl c1431trr (by decide +kernel) c1431trl_closed c1431trr_closed
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 3) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1026499516065) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 21774815277
noncomputable def c1432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f033b0ce3fc83f2cfcbff2f3f70f133f4c3100c3c0c03c7032
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1432t⟩
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  decide +kernel
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 23054815277
noncomputable def c1433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc3c4c3d33f4c3100c3c30f0300f1
noncomputable def c1433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffc80cec33b3f203cb0f20fc8ff2
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1433t⟩
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tl.values = true := by
  decide +kernel
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tr.values = true := by
  decide +kernel
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 158815277
noncomputable def c1434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f233f7cfdc0c80f100c3c0c30c70f1
noncomputable def c1434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0f0ce3fcbff20338303
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1434t⟩
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tl.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tr.values = true := by
  decide +kernel
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 222815277
noncomputable def c1435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303203c8c3d33f7cfd30c40f100c3c30f0330f1
noncomputable def c1435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03ffc80ce0fcb3f23fcb0ce
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1435t⟩
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tl.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tr.values = true := by
  decide +kernel
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 414815277
noncomputable def c1436tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4943281000e000da54003d64a7346a0e0000a04000000328101db5929030000564a81c00000000600000564a18001da0001030003964a734
noncomputable def c1436tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x42f5ad6b2410b96b5ac96a2f5ad6b24eebd6b5ac9042e02d6b25a8b96b5ac93bae0016b25a8b80b5ac93bae02d6b24eeb96b5ac9
noncomputable def c1436tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016346261) c1436tll c1436tlr
noncomputable def c1436trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x856b2baa01dc02d657800816b2baa3b515acaea807756b2baa01dc02caea8ed416b2baa00000194e0800028653823b50001647807716b2baa
noncomputable def c1436trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15ac950c076d6b2523000e5ac94ec003d6b253b01dd5ad657800856b595e01dc5ad657800816b595e3b515ad657807680b2523
noncomputable def c1436tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019004803422) c1436trl c1436trr
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1018980991874) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x15ad4b5a80b5ad645ac8059564a000b250c0018000), (unpackWindows 6 3 5 0x800ee01da76a00038000), c1436t⟩
theorem c1436tll_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436tll.values = true := by
  decide +kernel
theorem c1436tlr_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436tlr.values = true := by
  decide +kernel
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016346261) c1436tll c1436tlr (by decide +kernel) c1436tll_closed c1436tlr_closed
theorem c1436trl_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436trl.values = true := by
  decide +kernel
theorem c1436trr_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436trr.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019004803422) c1436trl c1436trr (by decide +kernel) c1436trl_closed c1436trr_closed
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1018980991874) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 478815277
noncomputable def c1437tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3dcc0c400f1cc0f4f00c000c0f0303ccc0f30c
noncomputable def c1437tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf303f03c803f2f033b3cfd0c3f730fd0f3f7c032
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212029) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c1437t⟩
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437tl.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437tr.values = true := by
  decide +kernel
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212029) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 734815277
noncomputable def c1438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd0ff73fd33f40f1c3c7cfdf333c0c3330cf000c3c30f3c0c31
noncomputable def c1438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330cccc33f0cf333033bff2c03b3f2c0c83f23fcb0ce
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1438t⟩
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tl.values = true := by
  decide +kernel
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tr.values = true := by
  decide +kernel
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 862815277
noncomputable def c1439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303233cbc3d33f7cfd30c40f100c3c30f0330f1
noncomputable def c1439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33ffc80ce0fcb3f23fcb0ce
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1439t⟩
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tl.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tr.values = true := by
  decide +kernel
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 1054815277
noncomputable def c1440tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc0f0f03f3c0f3f03ccc0ff30000c0f0303f0c000f0
noncomputable def c1440tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc0c33330cc3c33000cc3f030f30c3fc33c0cc
noncomputable def c1440tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c1440tlll c1440tllr
noncomputable def c1440tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c73f31003c730f1cc0c73c313f330f3cc3ff333331
noncomputable def c1440tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfdcfcf430fdcc3f73c3dccfc73ff1cc0f7333d
noncomputable def c1440tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1440tlrl c1440tlrr
noncomputable def c1440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c1440tll c1440tlr
noncomputable def c1440trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33cbc332f3ccbc0f2cfff7c0320cff733fd0fff7cc32
noncomputable def c1440trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c0e3003bc00e03038000ef0fc80ff2f3fcb000e
noncomputable def c1440trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1440trll c1440trlr
noncomputable def c1440trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfcef033bcccef0f38cf0ef3038c30ef0c3bcf0e
noncomputable def c1440trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff33cf0ccfc333ccccf033f00cc3033cc0cc3c33
noncomputable def c1440trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1440trrl c1440trrr
noncomputable def c1440tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c1440trl c1440trr
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212221) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3f00), c1440t⟩
theorem c1440tlll_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tlll.values = true := by
  decide +kernel
theorem c1440tllr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tllr.values = true := by
  decide +kernel
theorem c1440tll_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c1440tlll c1440tllr (by decide +kernel) c1440tlll_closed c1440tllr_closed
theorem c1440tlrl_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tlrl.values = true := by
  decide +kernel
theorem c1440tlrr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tlrr.values = true := by
  decide +kernel
theorem c1440tlr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1440tlrl c1440tlrr (by decide +kernel) c1440tlrl_closed c1440tlrr_closed
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c1440tll c1440tlr (by decide +kernel) c1440tll_closed c1440tlr_closed
theorem c1440trll_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440trll.values = true := by
  decide +kernel
theorem c1440trlr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440trlr.values = true := by
  decide +kernel
theorem c1440trl_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1440trll c1440trlr (by decide +kernel) c1440trll_closed c1440trlr_closed
theorem c1440trrl_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440trrl.values = true := by
  decide +kernel
theorem c1440trrr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440trrr.values = true := by
  decide +kernel
theorem c1440trr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1440trrl c1440trrr (by decide +kernel) c1440trrl_closed c1440trrr_closed
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c1440trl c1440trr (by decide +kernel) c1440trl_closed c1440trr_closed
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212221) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 1118815277
noncomputable def c1441t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cccc03f2f033bc0320f3f73cfdf03c830fd003c7303d3cc3000303c0c0f00ccc0c730fd
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c1441t⟩
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441t.values = true := by
  decide +kernel
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 1326815277
noncomputable def c1442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8cfd33c7cf1f3f4c3103c700c00c3030f0330f1
noncomputable def c1442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3ffbffe303f0fe0ffbff2cfc8ff203fb3fe
noncomputable def c1442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1442tl c1442tr
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1442t⟩
theorem c1442tl_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tl.values = true := by
  decide +kernel
theorem c1442tr_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tr.values = true := by
  decide +kernel
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1442tl c1442tr (by decide +kernel) c1442tl_closed c1442tr_closed
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 2606815277
noncomputable def c1443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f70f1f0f4cfdc0c4c3100c3c30f0300f1
noncomputable def c1443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fffc80fec3fb3f233cbcf20fc8ff2
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1443t⟩
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tl.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tr.values = true := by
  decide +kernel
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 3886815277
noncomputable def c1444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f03fb0fe3fc83f2cfcbff2f3f70f133f4c3100c3c0c03c7032
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1444t⟩
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  decide +kernel
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 7726815277
noncomputable def c1445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f7c0c00c000cc030c31
noncomputable def c1445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fec3f8ff2c0c83f2cfcbff2
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1445t⟩
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tl.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tr.values = true := by
  decide +kernel
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 9006815277
noncomputable def c1446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f70f100f703df030c3100c0c3030300f1
noncomputable def c1446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fff203fb0fe0fcb3f233f7cfdc0c8ff2
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1446t⟩
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tl.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tr.values = true := by
  decide +kernel
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 14126815277
noncomputable def c1447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0fec3f8ff20fcb3f2ffcbcfdc3c4cfd30c4030f0c3c0c03c7032
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1447t⟩
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  decide +kernel
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 15406815277
noncomputable def c1448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c4cfdf3f7c3100c3c0c30c40f1
noncomputable def c1448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30fc0fecfc8ff2ffcb0fe
noncomputable def c1448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1448tl c1448tr
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1448t⟩
theorem c1448tl_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tl.values = true := by
  decide +kernel
theorem c1448tr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tr.values = true := by
  decide +kernel
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1448tl c1448tr (by decide +kernel) c1448tl_closed c1448tr_closed
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 16686815277
noncomputable def c1449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8cfdf3f7032f0c40f100c3c0c30c70f1
noncomputable def c1449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30fc0fecfc8ff2ffcb0fe
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1449t⟩
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tl.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tr.values = true := by
  decide +kernel
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 21806815277
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c40fdc3f4c3100c0c0cf0300f1
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fec3f8ff2c0c83f2cfcbff2
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 23086815277
noncomputable def c1451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f03fb0fe3fc83f2cfcbff2f3f70f133f4c3100c3c0c03c7032
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1451t⟩
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  decide +kernel
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 126815277
noncomputable def c1452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032c3c4cfdf3f70cc30c7c0c00c000c03300f1
noncomputable def c1452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3c30c3c3cf0c0fec3fbff2cfc8ff200f80c3
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1452t⟩
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tl.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tr.values = true := by
  decide +kernel
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 190815277
noncomputable def c1453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfd30c40f100c0c0cf0330f1
noncomputable def c1453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c3cf0cfc3ffc80fe0fcb3f23fcb0fe
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1453t⟩
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tl.values = true := by
  decide +kernel
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tr.values = true := by
  decide +kernel
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 254815277
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f233f7cfdc0c80f100c3c0c30c70f1
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0f0fe3fcbff203f83c3
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 446815277
noncomputable def c1455tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1c03c43f0ccfc333031c3c30cf0c000c0f00c03c33cf0c
noncomputable def c1455tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c33cf0cc0fef03f833c3c0fc8c3f2cc3f7c03200fcbc3f2
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1455t⟩
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455tl.values = true := by
  decide +kernel
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455tr.values = true := by
  decide +kernel
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 510815277
noncomputable def c1456t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fe3cf0fc0320c3f43ffd00fcb3031003c4f00c000c0f3f03cf303f3d
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c1456t⟩
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456t.values = true := by
  decide +kernel
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 766815277
noncomputable def c1457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320fcb0f133f7cfdf330c3100c3c0c33300f1
noncomputable def c1457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f303fb0fe3fcbff2c0f8cf3
noncomputable def c1457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1457tl c1457tr
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1457t⟩
theorem c1457tl_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tl.values = true := by
  decide +kernel
theorem c1457tr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tr.values = true := by
  decide +kernel
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1457tl c1457tr (by decide +kernel) c1457tl_closed c1457tr_closed
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 830815277
noncomputable def c1458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f233f7cfdc0c80f100c3c0c30c70f1
noncomputable def c1458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf0fe3fcbff203f83f3
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1458t⟩
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tl.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tr.values = true := by
  decide +kernel
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 1086815277
noncomputable def c1459tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00c833fd0fff40ff1cc0c400f10c3f43fcc3cf300fcc3c330003003fc0f00c0cf30ffcc
noncomputable def c1459tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffcc0ff30ffcc33f3f3ff8f0f33cfcc0ffe30ffbc3fef03f80ff2f00f8c0fe00ff8cffe
noncomputable def c1459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1459tl c1459tr
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c1459t⟩
theorem c1459tl_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tl.values = true := by
  decide +kernel
theorem c1459tr_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tr.values = true := by
  decide +kernel
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1459tl c1459tr (by decide +kernel) c1459tl_closed c1459tr_closed
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 1150815277
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fe3cfcc3ffdf00c803f2cc0c400f1000c0f00c3cf3030fd
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 2) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 66015297
noncomputable def c1461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff2c00c3f2cfc8ff2c3c4cfd00c3c0c03c7cfd
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1461t⟩
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  decide +kernel
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 130015297
noncomputable def c1462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cff2ffc83f203cb0f2cfc8cfdc3c4c3d00c4030f0c3c0c03c7cfd
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1462t⟩
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  decide +kernel
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 197215297
noncomputable def c1463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f4c3100c000cf0300f1
noncomputable def c1463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00f0ce000fff20fcb3f23fc80ce
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1463t⟩
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tl.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tr.values = true := by
  decide +kernel
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 200415297
noncomputable def c1464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f100f40fdf030c3100c0c3030300f1
noncomputable def c1464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003ffc80cec33b3f2f3f40320fc8ff2
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1464t⟩
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tl.values = true := by
  decide +kernel
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tr.values = true := by
  decide +kernel
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 203615297
noncomputable def c1465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00c0cec33bff2cfc8ff2003803233f7cfd03c4030f030c31c3c43f2
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1465t⟩
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  decide +kernel
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 213215297
noncomputable def c1466tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb63b2ee83c558633ba0f15170cee8002ccecbba0f1500b8ea000000000600078800050c0001d7d2c70f15318cee8
noncomputable def c1466tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x765d7d901e38675ea4078971d7a9000fd9762f4003800389501e38ec95d148380002810000000ca04078b19d7a9
noncomputable def c1466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32400680308) c1466tll c1466tlr
noncomputable def c1466trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22ad318c67605b45c764f8003b3afa46000f8ebe91816d319d93e00000194e080004baf3828a90001707816d619d93e
noncomputable def c1466trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d8ebf54cf15171dd4b002ccebf54cf15319dd4b8ab45c319da2ad00b86763c54000100cf15619dd4b
noncomputable def c1466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2383003829878) c1466trl c1466trr
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2380485624706) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x5c77b2ee19d633a02e31d933b2c75ecebcb86618c631800140018000), (unpackWindows 6 3 5 0xb00f13c5515200038000), c1466t⟩
theorem c1466tll_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466tll.values = true := by
  decide +kernel
theorem c1466tlr_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466tlr.values = true := by
  decide +kernel
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32400680308) c1466tll c1466tlr (by decide +kernel) c1466tll_closed c1466tlr_closed
theorem c1466trl_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466trl.values = true := by
  decide +kernel
theorem c1466trr_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466trr.values = true := by
  decide +kernel
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2383003829878) c1466trl c1466trr (by decide +kernel) c1466trl_closed c1466trr_closed
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2380485624706) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 219615297
noncomputable def c1467tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7a900000e080000065382000f0ad6b24003ca15ac9000e5ad6b24003d6b5ac9000f5942b2400380037957aae0016b25483800028100000000600077800050c0000000ca04ef680b5ac9
noncomputable def c1467tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xef500b595e3bd4000100c07796b59363bd402cae8807796b26aa000f5aca0f80004a1591e00010ad6479ea4000591e00010ac8e0800056b23820001594247800056b591e
noncomputable def c1467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77669250) c1467tl c1467tr
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b5ac2b52d6b285405ad6b2aca000140018000), (unpackWindows 5 3 5 0xef3bd4f5200038000), c1467t⟩
theorem c1467tl_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467tl.values = true := by
  decide +kernel
theorem c1467tr_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467tr.values = true := by
  decide +kernel
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77669250) c1467tl c1467tr (by decide +kernel) c1467tl_closed c1467tr_closed
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 222815297
noncomputable def c1468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3203c8c3d33f7cfd30c40f100c3c30f0330f1
noncomputable def c1468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0f0030c0f303ffc80ce0fcb3f23fcb0ce
noncomputable def c1468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1468tl c1468tr
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1468t⟩
theorem c1468tl_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tl.values = true := by
  decide +kernel
theorem c1468tr_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tr.values = true := by
  decide +kernel
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1468tl c1468tr (by decide +kernel) c1468tl_closed c1468tr_closed
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 229215297
noncomputable def c1469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00c0fec3f8ff20fcb3f2ffcbcfdc3c4cfd30c40303033c0c03c4032
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1469t⟩
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  decide +kernel
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 232415297
noncomputable def c1470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f70f130f4c3100c3c30f0300f1
noncomputable def c1470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3f8ff200c83f2cfcbff2
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1470t⟩
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tl.values = true := by
  decide +kernel
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tr.values = true := by
  decide +kernel
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 235615297
noncomputable def c1471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8cfdf3f4032f0c40f100c3c0c30c70f1
noncomputable def c1471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00f0fe33fbcfe30fbc3ecfc8ff2ffc80fe
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1471t⟩
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tl.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tr.values = true := by
  decide +kernel
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 251615297
noncomputable def c1472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300303fb0fe3fc83f2cfcbff2f3f70f133f4c3100c3c0c03c4032
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1472t⟩
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  decide +kernel
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 254815297
noncomputable def c1473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f233f7cfd00c80f100c3c0c30c70f1
noncomputable def c1473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0f0fe3fcbff203fb003
noncomputable def c1473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1473tl c1473tr
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1473t⟩
theorem c1473tl_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tl.values = true := by
  decide +kernel
theorem c1473tr_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tr.values = true := by
  decide +kernel
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1473tl c1473tr (by decide +kernel) c1473tl_closed c1473tr_closed
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 258015297
noncomputable def c1474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf003cfc8ff2ffc8cfdf3f40f100c3c0cc3c43f2
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1474t⟩
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  decide +kernel
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 386015297
noncomputable def c1475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2c00c0fd33f7cfd3033c0c00c0c30f0c00f1
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1475t⟩
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  decide +kernel
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 453215297
noncomputable def c1476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4cfdc3c7c3103c4c3dc0c7c0c00c400c00c3c30c030c31
noncomputable def c1476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00333380cec33bcce3fc83f2cfc8cf203cb0f2f3cbff2
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1476t⟩
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tl.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tr.values = true := by
  decide +kernel
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 456415297
noncomputable def c1477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f40f1c3c403df030c3100c0c303033c31
noncomputable def c1477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccec00c0cec338ccecfc8ff233f7cfd0fcbff2
noncomputable def c1477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1477tl c1477tr
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1477t⟩
theorem c1477tl_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tl.values = true := by
  decide +kernel
theorem c1477tr_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tr.values = true := by
  decide +kernel
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1477tl c1477tr (by decide +kernel) c1477tl_closed c1477tr_closed
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 459615297
noncomputable def c1478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfdf3f4032f0c40f100c3c0c30c70f1
noncomputable def c1478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003c338ccef33b00e3fcbff200380ce
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1478t⟩
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tl.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tr.values = true := by
  decide +kernel
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 475615297
noncomputable def c1479tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fd0f3f433f10c3c43cf10ffc433313ccc4f30c000c0f00c3c0c400f1
noncomputable def c1479tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf030fccc300f380fcef000c30ce0333803f200cc80f3200c383cce
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1479t⟩
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tl.values = true := by
  decide +kernel
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tr.values = true := by
  decide +kernel
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 485215297
noncomputable def c1480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fb0030fc80fe33fbc3103c7c0c00c0c0c30c4cfd
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1480t⟩
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  decide +kernel
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 488415297
noncomputable def c1481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300333fbcfe0fc8cfdf3f40fe30f7c3103c7c0c00c3c3030c7c3d
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1481t⟩
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  decide +kernel
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 491615297
noncomputable def c1482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fb00303f8c3ef0f8cfef0c80f133f4c3100c3c0cf0c43f2
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1482t⟩
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  decide +kernel
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 517215297
noncomputable def c1483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032c3c4cfdf3f4c31f0c700c00c000cf0300f1
noncomputable def c1483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00f0ce333bcce3fcbff2f0c83f2cfc80ce
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1483t⟩
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tl.values = true := by
  decide +kernel
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tr.values = true := by
  decide +kernel
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 520415297
noncomputable def c1484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f1c0f40fdf033c3100c0c3030300f1
noncomputable def c1484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fff2333bcce0fcb3f2f3f4c32f0c8ff2
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1484t⟩
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tl.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tr.values = true := by
  decide +kernel
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 523615297
noncomputable def c1485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c8cfdf3f4032f0c40f100c3c0c30c70f1
noncomputable def c1485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00f0ce333bcce003b00ecfc8ff2ffc80ce
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1485t⟩
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tl.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tr.values = true := by
  decide +kernel
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 533215297
noncomputable def c1486tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c4ff0cfc0c400f10cc300f0c000c00f303c0303f0c
noncomputable def c1486tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfd3ffc7fff10c3f7f3f13f3c433f13cfc43ff1
noncomputable def c1486tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1486tll c1486tlr
noncomputable def c1486trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fce3c33833ce03f38ff320ccc80f320fcc803f2
noncomputable def c1486trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfc3f0f0c0fc333f0c03c3f000cc0c33330cc3c3
noncomputable def c1486tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c1486trl c1486trr
noncomputable def c1486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1486tl c1486tr
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1486t⟩
theorem c1486tll_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486tll.values = true := by
  decide +kernel
theorem c1486tlr_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486tlr.values = true := by
  decide +kernel
theorem c1486tl_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1486tll c1486tlr (by decide +kernel) c1486tll_closed c1486tlr_closed
theorem c1486trl_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486trl.values = true := by
  decide +kernel
theorem c1486trr_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486trr.values = true := by
  decide +kernel
theorem c1486tr_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c1486trl c1486trr (by decide +kernel) c1486trl_closed c1486trr_closed
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1486tl c1486tr (by decide +kernel) c1486tl_closed c1486tr_closed
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 539615297
noncomputable def c1487tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc400f10f0c7fc31fccc4ff0c0c0c4fc0c000c0f00c3cc33f031
noncomputable def c1487tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x323c0cbfff10c3f43cfd0cfc7f3f1fc3c43cf1ff3c43ff1
noncomputable def c1487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1487tll c1487tlr
noncomputable def c1487trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0ce3f338330e0fc3800ce3fcc803f200cc8f33203cc80c0e
noncomputable def c1487trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3c3f3f0fcf03f030fccc3f000fcc033cf380fce3ff3bc303
noncomputable def c1487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1487trl c1487trr
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1487t⟩
theorem c1487tll_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tll.values = true := by
  decide +kernel
theorem c1487tlr_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tlr.values = true := by
  decide +kernel
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1487tll c1487tlr (by decide +kernel) c1487tll_closed c1487tlr_closed
theorem c1487trl_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487trl.values = true := by
  decide +kernel
theorem c1487trr_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487trr.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1487trl c1487trr (by decide +kernel) c1487trl_closed c1487trr_closed
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 549215297
noncomputable def c1488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec00fc320fc8cfe03c4cfd00c3c0cf0c4c32
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1488t⟩
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  decide +kernel
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 552415297
noncomputable def c1489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fb0030fc8c32f0c8cfe33f40f1f0f7c0c00c3c30f0c7cfd
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1489t⟩
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  decide +kernel
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 555615297
noncomputable def c1490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fb0030fcbc3e33f8cfd30cbc3100c3c0c03c7c32
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1490t⟩
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  decide +kernel
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 8258015297
noncomputable def c1491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff00f003300c00f0fc80f133f4c0c00c000cf030003
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1491t⟩
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  decide +kernel
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 9538015297
noncomputable def c1492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40f100f4c3d3033c0c00c0c30f0c0031
noncomputable def c1492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc03003cc0f0fcb00333f7cfd03c8c03
noncomputable def c1492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1492tl c1492tr
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1492t⟩
theorem c1492tl_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tl.values = true := by
  decide +kernel
theorem c1492tr_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tr.values = true := by
  decide +kernel
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1492tl c1492tr (by decide +kernel) c1492tl_closed c1492tr_closed
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 21058015297
noncomputable def c1493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f13f30cccf333fccf030ff0ffc0cf000c00f0f3c00cc
noncomputable def c1493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffcc3f00ff03ff0ff003300fffd0ff4ffd0fcbc03
noncomputable def c1493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1493tl c1493tr
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1493t⟩
theorem c1493tl_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tl.values = true := by
  decide +kernel
theorem c1493tr_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tr.values = true := by
  decide +kernel
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1493tl c1493tr (by decide +kernel) c1493tl_closed c1493tr_closed
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 22338015297
noncomputable def c1494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff00f003300c03ff3f40fd33f7c0c00c0c0c03c43f2
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1494t⟩
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  decide +kernel
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 706015297
noncomputable def c1495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333fcbff20fc8cfdf3f73f203f40f1c3c4c0c00c0c30f0330fd
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1495t⟩
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  decide +kernel
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 773215297
noncomputable def c1496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cf0ce00cfff2cfc8ff2033bcfdc3c4cfd30c40300033c0c03c43f2
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1496t⟩
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  decide +kernel
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 776415297
noncomputable def c1497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f100f7c0c00c0c303030c31
noncomputable def c1497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033ffc80cec33b3f233f7cfd0fc8ff2
noncomputable def c1497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1497tl c1497tr
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1497t⟩
theorem c1497tl_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tl.values = true := by
  decide +kernel
theorem c1497tr_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tr.values = true := by
  decide +kernel
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1497tl c1497tr (by decide +kernel) c1497tl_closed c1497tr_closed
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 779615297
noncomputable def c1498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0cec33bff2cfc8ff2003803233f7cfd03c4030f030c31c3c43f2
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1498t⟩
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  decide +kernel
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 789215297
noncomputable def c1499t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03cfc0cef00cf3cfdcc3f43cfd00fcb303dcc0c400f13c03000303c0c0f3303cc3030fd
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c1499t⟩
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499t.values = true := by
  decide +kernel
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 795615297
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xef68005ad900000194e08003ca15ac9000f0ad6b24003d6b5ac90000000ca04003800379500000000600077800050c7a920000a04003d650ac9
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x396b283e3bd4000120cef50005b2601de02d9aa807780b59360001285647800042b591e00010ac8e0800056b23820001594247800056b591e
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77669250) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x56b5856b285405a96b2aca000140018000), (unpackWindows 4 3 5 0x1de77a80038000), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77669250) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 805215297
noncomputable def c1501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303303fb0fe3fc83f2cfcbff233f40f1c3c7c0c00c0c0c30c7cfd
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1501t⟩
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  decide +kernel
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 808415297
noncomputable def c1502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0fec3f8ff20fcb3f2ffc8cfdc3c4c3d30c4030f0c3c0c03c7cfd
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1502t⟩
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  decide +kernel
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 811615297
noncomputable def c1503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfdf3f7c32f0c40f100c3c0c30c70f1
noncomputable def c1503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c3f8cfef3fbc3e3fcbff230f80fe
noncomputable def c1503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1503tl c1503tr
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1503t⟩
theorem c1503tl_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tl.values = true := by
  decide +kernel
theorem c1503tr_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tr.values = true := by
  decide +kernel
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1503tl c1503tr (by decide +kernel) c1503tl_closed c1503tr_closed
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 827615297
noncomputable def c1504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fb033ffcb3f23fc80fef3f70f133f4c3100c3c0c03c43f2
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1504t⟩
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  decide +kernel
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 830815297
noncomputable def c1505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f233f7cfd0fc80f100c3c0c30c70f1
noncomputable def c1505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033ffc80fec3f83f3
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1505t⟩
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tl.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tr.values = true := by
  decide +kernel
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 837215297
noncomputable def c1506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7c3100c300cf0300f1
noncomputable def c1506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcce00cfff20fcb3f23fc8cce
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1506t⟩
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tl.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tr.values = true := by
  decide +kernel
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 840415297
noncomputable def c1507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f1c0f40fdf033c3100c0c3030300f1
noncomputable def c1507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033ffc8ccef33b3f2f3f4c320fc8ff2
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1507t⟩
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tl.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tr.values = true := by
  decide +kernel
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 843615297
noncomputable def c1508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cfdf3f4032f0c40f100c3c0c30c70f1
noncomputable def c1508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf0ce333bcce003b00ecfc8ff2ffc80ce
noncomputable def c1508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1508tl c1508tr
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1508t⟩
theorem c1508tl_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tl.values = true := by
  decide +kernel
theorem c1508tr_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tr.values = true := by
  decide +kernel
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1508tl c1508tr (by decide +kernel) c1508tl_closed c1508tr_closed
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 853215297
noncomputable def c1509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4cfdfc33c3103c430ccc3300c00c000cf030f0c
noncomputable def c1509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3f338033c0cfff2303b3f230c83f23fc8cce
noncomputable def c1509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1509tl c1509tr
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1509t⟩
theorem c1509tl_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tl.values = true := by
  decide +kernel
theorem c1509tr_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tr.values = true := by
  decide +kernel
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1509tl c1509tr (by decide +kernel) c1509tl_closed c1509tr_closed
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 859615297
noncomputable def c1510tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7a920000e080000065382000f0ad6b24003d6b5ac93bda02cab640038003795000f5942b25493800028100000000600077800050c0000000ca04003ca15ac9
noncomputable def c1510tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf2aca0f8ef500004833bd402cac9807796566aa01de59564d80004a1591e00010ad6479ea4800591e00010ac8e0800056b23820001594247800056b591e
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77669250) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b5ac2b52cab285655900b2aca000140018000), (unpackWindows 5 3 5 0xef3bd4f5240038000), c1510t⟩
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tl.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tr.values = true := by
  decide +kernel
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77669250) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 869215297
noncomputable def c1511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303333fbcfe3fc83f2cfcbff2f3f70f133f7c3100c3c0c03c4c32
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1511t⟩
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  decide +kernel
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 872415297
noncomputable def c1512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f70f1f0f7c3100c3c30f0300f1
noncomputable def c1512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3f8ff230c83f2cfcbff2
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1512t⟩
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tl.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tr.values = true := by
  decide +kernel
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 875615297
noncomputable def c1513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f40f100c3c0cf0c70f1
noncomputable def c1513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3fbff20fcb3f23fcbc3e
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1513t⟩
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tl.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tr.values = true := by
  decide +kernel
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 898015297
noncomputable def c1514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cfff2cfc8ff2c0cccfdf3f40f100c3c0cc3c43f2
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1514t⟩
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  decide +kernel
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 2306015297
noncomputable def c1515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1c3c4cfdf030ccc00c0cf0f3c3ccc
noncomputable def c1515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c0cc3f2cff4ffdfff73f2
noncomputable def c1515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1515tl c1515tr
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1515t⟩
theorem c1515tl_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tl.values = true := by
  decide +kernel
theorem c1515tr_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tr.values = true := by
  decide +kernel
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1515tl c1515tr (by decide +kernel) c1515tl_closed c1515tr_closed
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 3586015297
noncomputable def c1516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4cfd00c40f1c3c7c0c3330cf000c3c30f3c3ccc
noncomputable def c1516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00fcfc8ff2ffc80f2c3c8ffd0ff73fdfff43f2
noncomputable def c1516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1516tl c1516tr
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1516t⟩
theorem c1516tl_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tl.values = true := by
  decide +kernel
theorem c1516tr_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tr.values = true := by
  decide +kernel
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1516tl c1516tr (by decide +kernel) c1516tl_closed c1516tr_closed
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 8706015297
noncomputable def c1517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3033c0c3330cf000c0c30f0c3cf0
noncomputable def c1517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ffff43f2c0cc3fd03f4cfdf3f4ffd
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1517t⟩
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tl.values = true := by
  decide +kernel
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tr.values = true := by
  decide +kernel
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 12546015297
noncomputable def c1518tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc33ff0f033cf000c00f033c0ff0
noncomputable def c1518tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43f133f7fcc3333ccc3f300f1
noncomputable def c1518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1518tll c1518tlr
noncomputable def c1518trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccfc33cccf033fff43f200ccc33
noncomputable def c1518trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33f00fc3cf3f3003c30f
noncomputable def c1518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1518trl c1518trr
noncomputable def c1518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1518tl c1518tr
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1518t⟩
theorem c1518tll_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tll.values = true := by
  decide +kernel
theorem c1518tlr_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tlr.values = true := by
  decide +kernel
theorem c1518tl_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1518tll c1518tlr (by decide +kernel) c1518tll_closed c1518tlr_closed
theorem c1518trl_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518trl.values = true := by
  decide +kernel
theorem c1518trr_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518trr.values = true := by
  decide +kernel
theorem c1518tr_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1518trl c1518trr (by decide +kernel) c1518trl_closed c1518trr_closed
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1518tl c1518tr (by decide +kernel) c1518tl_closed c1518tr_closed
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 15106015297
noncomputable def c1519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdf3300f1c3c4c0cf030cf000c0c30f3c0ccc
noncomputable def c1519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0ff3f23fcbff23ff7ffdf3f43fdcff43f2
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1519t⟩
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tl.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tr.values = true := by
  decide +kernel
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 18946015297
noncomputable def c1520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf3300f1c3c40ccc333cf000c0cf0f030ccc
noncomputable def c1520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ffff2c0ccc330fcb3f2cff4ffdfff4ff2
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1520t⟩
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tl.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tr.values = true := by
  decide +kernel
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 21506015297
noncomputable def c1521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf03ffff43fd3ff43f203c4cccf333cf000c0cf0f030cfd
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1521t⟩
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  decide +kernel
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 24066015297
noncomputable def c1522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d3333ccc03c7cf000c3c3033c3c0c
noncomputable def c1522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff3c83f2c0cfffdf3f43fd3ff4cf2
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1522t⟩
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tl.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tr.values = true := by
  decide +kernel
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 25346015297
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f43fd03c4fccff303f1f333c0c3333cf000c0cf00fc03cc
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffffcf03fc3ffcf30fcf033fff43f233ccff3
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 1096415297
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7cf103f70fd03c70f100c0c0cf030cf1
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cf38fceff3bff20fcb3f23fc83ce
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 1099615297
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x320fcbcf133f7cfd03c70f100c3c0c30c4cf1
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3ce3f3bfce033b0ce3fcbff200383ce
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 1115615297
noncomputable def c1526tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fd0f3f43ff10f3c433f13ffc400f10c3c4ff0c000c0f00c0fcc4f0f1
noncomputable def c1526tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0fcfcff303f383fcef00cc0cce00f3803f200cc80f3203c3833ce
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1526t⟩
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526tl.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526tr.values = true := by
  decide +kernel
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 1128415297
noncomputable def c1527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb0330fc83fe3ffbcf133f40f100c3c0c33c7cfd
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1527t⟩
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  decide +kernel
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 1131615297
noncomputable def c1528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccffefffbcfef0f8cfe0ffbc32f3c4cfd03c4030f033c3133c43f2
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1528t⟩
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  decide +kernel
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 1154015297
noncomputable def c1529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2c0cfcfd33cbcf203c7c3d00c3c30f030cfd
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1529t⟩
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  decide +kernel
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 2498015297
noncomputable def c1530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cfdf3f43f2c3300f100c3c0c03330f1
noncomputable def c1530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fcf3ffcb03333cc00f
noncomputable def c1530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1530tl c1530tr
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1530t⟩
theorem c1530tl_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tl.values = true := by
  decide +kernel
theorem c1530tr_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tr.values = true := by
  decide +kernel
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1530tl c1530tr (by decide +kernel) c1530tl_closed c1530tr_closed
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 8898015297
noncomputable def c1531tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfcc0c0cf03033000c0c30f0c0f30
noncomputable def c1531tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f40f1fc33cccff300fd
noncomputable def c1531tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1531tll c1531tlr
noncomputable def c1531trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfcf30fcf0f3c0cf33303cccf3
noncomputable def c1531trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cfffcf00fcc3c3cf
noncomputable def c1531tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1531trl c1531trr
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1531t⟩
theorem c1531tll_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tll.values = true := by
  decide +kernel
theorem c1531tlr_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tlr.values = true := by
  decide +kernel
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1531tll c1531tlr (by decide +kernel) c1531tll_closed c1531tlr_closed
theorem c1531trl_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531trl.values = true := by
  decide +kernel
theorem c1531trr_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531trr.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1531trl c1531trr (by decide +kernel) c1531trl_closed c1531trr_closed
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 16578015297
noncomputable def c1532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33cfcf30fffcfd0fc80f100c3c0c33f7033
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1532t⟩
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  decide +kernel
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 21698015297
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f13f33ccc0f33fccf030ff0ffc3cf000c0cf00fc0ccc
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffc0ffc3ff3fff3cf03333cfffd0ff4ffd0fcb03f
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 2015337
noncomputable def c1534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f203c4cfd30300300033c0c
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1534t⟩
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  decide +kernel
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 78815377
noncomputable def c1535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec00fff2cfc8ff23038cfdf3f40f100c3c0cc3c43f2
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1535t⟩
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  decide +kernel
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 270815377
noncomputable def c1536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0033038ff2ffcbc0e0fc8cfdf3f40f100c3c0cc3c73f2
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1536t⟩
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  decide +kernel
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 398815377
noncomputable def c1537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0030fc800e30380f103f4c0c00c0c30f030cfd
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1537t⟩
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  decide +kernel
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 910815377
noncomputable def c1538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33c0ccc333038ff2ffcbc0e0fc8cfdf3f40f100c3c0cc3c73f2
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1538t⟩
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  decide +kernel
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 1038815377
noncomputable def c1539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc7ccc3f33fcc3fc3c0c00c0cf00fc0ccc
noncomputable def c1539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf03303cf0f3303830e0ff4ffd0fc8f0e
noncomputable def c1539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1539tl c1539tr
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1539t⟩
theorem c1539tl_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tl.values = true := by
  decide +kernel
theorem c1539tr_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tr.values = true := by
  decide +kernel
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1539tl c1539tr (by decide +kernel) c1539tl_closed c1539tr_closed
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 1310815377
noncomputable def c1540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0fc8c0e03c4030f030cfd
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1540t⟩
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  decide +kernel
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 2590815377
noncomputable def c1541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e003ccfd03c83f200c40f100c3c30f030c3d
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1541t⟩
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  decide +kernel
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 7710815377
noncomputable def c1542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0fc8c0e03c4030f030cfd
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1542t⟩
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  decide +kernel
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 8990815377
noncomputable def c1543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e003ccfd03c83f200c40f100c3c30f030c3d
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1543t⟩
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  decide +kernel
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 16670815377
noncomputable def c1544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3233c8cfdf3f4c32f0c40f100c3c30f033c3d
noncomputable def c1544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f333bcce0fc8c0ef03803f
noncomputable def c1544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1544tl c1544tr
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1544t⟩
theorem c1544tl_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tl.values = true := by
  decide +kernel
theorem c1544tr_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tr.values = true := by
  decide +kernel
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1544tl c1544tr (by decide +kernel) c1544tl_closed c1544tr_closed
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 20510815377
noncomputable def c1545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3803f0fc8cfd3ff4c0e03c7cccff33c0c00c00f0fc303f1
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1545t⟩
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  decide +kernel
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 21790815377
noncomputable def c1546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0fc8c0e03c4030f030cfd
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1546t⟩
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  decide +kernel
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 23070815377
noncomputable def c1547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f20fc8c0e03c4c3d00c3c30f030cfd
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1547t⟩
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  decide +kernel
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 302815377
noncomputable def c1548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03000f00330f8ff2ffcbc3e0fc8cfdf3f40f100c3c0cc3c73f2
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1548t⟩
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  decide +kernel
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 942815377
noncomputable def c1549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3ef0f8cfd00c3c0c03c43f2
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1549t⟩
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  decide +kernel
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 7742815377
noncomputable def c1550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33f43f230fbf0c00c0330f0300f1
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1550t⟩
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  decide +kernel
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 9022815377
noncomputable def c1551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fc33ccc0cc7cf000c3c30fcc3c0c
noncomputable def c1551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e3cf80f23cf4cfd3ff43f2
noncomputable def c1551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1551tl c1551tr
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1551t⟩
theorem c1551tl_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tl.values = true := by
  decide +kernel
theorem c1551tr_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tr.values = true := by
  decide +kernel
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1551tl c1551tr (by decide +kernel) c1551tl_closed c1551tr_closed
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 15422815377
noncomputable def c1552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f43f230f80f100c3c30f030c3d
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1552t⟩
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  decide +kernel
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 16702815377
noncomputable def c1553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0fc8c3e03c4030f030cfd
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1553t⟩
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  decide +kernel
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 20542815377
noncomputable def c1554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80ff0fc8cfd3ff4c3e03c7cccff33c0c00c03f0fc303f1
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1554t⟩
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  decide +kernel
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 21822815377
noncomputable def c1555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e03fc3f233f4ffd30fbfcc03c7f0c00c3c0cf3303f1
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1555t⟩
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  decide +kernel
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 23102815377
noncomputable def c1556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0fc8c3e03c4030f030cfd
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1556t⟩
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  decide +kernel
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 1301215397
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccccfc3c0cfc3333000c30300cc30f0
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f0fc83ce303ccfd03c4cf13fc4ffd
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 1333215397
noncomputable def c1558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f033cccff303f000c3030c3c33f0
noncomputable def c1558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c3fe303cffd0fc4ff133f43f2
noncomputable def c1558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1558tl c1558tr
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1558t⟩
theorem c1558tl_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tl.values = true := by
  decide +kernel
theorem c1558tr_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tr.values = true := by
  decide +kernel
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1558tl c1558tr (by decide +kernel) c1558tl_closed c1558tr_closed
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 3854815397
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303233f7cfd00c80f100c3c0c30c70f1
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c0cecfc8ff2ffcb0ce
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 3861215397
noncomputable def c1560tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0c0cc30f30c0fc303f30000c0333003cc0f00c
noncomputable def c1560tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc73cf10cfc40cf1003c430f1cc3c43cf1
noncomputable def c1560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c1560tll c1560tlr
noncomputable def c1560trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3200cc8c33203cc83cfdcffc430fd033f4c032
noncomputable def c1560trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03c300f0303c0fce3033803ce30f38cfce
noncomputable def c1560tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1560trl c1560trr
noncomputable def c1560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1560tl c1560tr
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1560t⟩
theorem c1560tll_closed : every (GhostNGram.checkLocal c1560M c1560S 2) c1560tll.values = true := by
  decide +kernel
theorem c1560tlr_closed : every (GhostNGram.checkLocal c1560M c1560S 2) c1560tlr.values = true := by
  decide +kernel
theorem c1560tl_closed : every (GhostNGram.checkLocal c1560M c1560S 2) c1560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c1560tll c1560tlr (by decide +kernel) c1560tll_closed c1560tlr_closed
theorem c1560trl_closed : every (GhostNGram.checkLocal c1560M c1560S 2) c1560trl.values = true := by
  decide +kernel
theorem c1560trr_closed : every (GhostNGram.checkLocal c1560M c1560S 2) c1560trr.values = true := by
  decide +kernel
theorem c1560tr_closed : every (GhostNGram.checkLocal c1560M c1560S 2) c1560tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1560trl c1560trr (by decide +kernel) c1560trl_closed c1560trr_closed
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 2) c1560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1560tl c1560tr (by decide +kernel) c1560tl_closed c1560tr_closed
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 3886815397
noncomputable def c1561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f0fe303fff2cfc8ff203fb03233f7cfd03c4030f030c31c3c43f2
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1561t⟩
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  decide +kernel
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 3893215397
noncomputable def c1562t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f03c3c03f203ff4c032303fb3031003c4f00c000c033f00cf3030fd
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1562t⟩
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562t.values = true := by
  decide +kernel
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 5186015397
noncomputable def c1563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fff2cfc8ff2c00ccfdf3f40f100c3c0cc3c43f2
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1563t⟩
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  decide +kernel
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 5506015397
noncomputable def c1564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f0fc8003c00c0f103f4c0c00c0c30f030cfd
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1564t⟩
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  decide +kernel
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 6146015397
noncomputable def c1565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc7ccc3f33fcc3fc3c0c00c0cf00fc0ccc
noncomputable def c1565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3c3c3f3cfccc0fc0cc0f30ff4ffd0fcb0f3
noncomputable def c1565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1565tl c1565tr
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1565t⟩
theorem c1565tl_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tl.values = true := by
  decide +kernel
theorem c1565tr_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tr.values = true := by
  decide +kernel
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1565tl c1565tr (by decide +kernel) c1565tl_closed c1565tr_closed
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
