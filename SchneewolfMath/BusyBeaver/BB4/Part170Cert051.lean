import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c3510M : Machine 4 := unpackMachine4 8846037217
noncomputable def c3510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c38fc2303833d00c033003c4cc2
noncomputable def c3510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033ccf3c0cf333c3cf3f3
noncomputable def c3510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c3510tl c3510tr
noncomputable def c3510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3510t⟩
theorem c3510tl_closed : every (GhostNGram.checkLocal c3510M c3510S 1) c3510tl.values = true := by
  decide +kernel
theorem c3510tr_closed : every (GhostNGram.checkLocal c3510M c3510S 1) c3510tr.values = true := by
  decide +kernel
theorem c3510t_closed : every (GhostNGram.checkLocal c3510M c3510S 1) c3510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c3510tl c3510tr (by decide +kernel) c3510tl_closed c3510tr_closed
noncomputable def c3510 : VerifiedNonhalting4 := ⟨c3510M,
  GhostNGram.check_neverHalts c3510M c3510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3510t_closed)⟩
noncomputable def c3511M : Machine 4 := unpackMachine4 3726053217
noncomputable def c3511tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a1803c96f628600f25bd2c6325de284002c9778a1016325de286318c9778a10001258ca063141e4bbb00000000ca040541e4bbb0000000006000001e4b1802c50792eec000000f2595
noncomputable def c3511tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2c5003c98be31400f262f63e80000e0e3189e4b45e01500000e0c05400f262f0162792d1780028007922431e001e5480029e4b40e8a18001df24002800040e431e0002878b189e4b45e
noncomputable def c3511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723165149129) c3511tl c3511tr
noncomputable def c3511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e4792c0038000), (unpackWindows 11 3 5 0x118c4b1880b1431f1430a8646282c5002a00028000), c3511t⟩
theorem c3511tl_closed : every (GhostNGram.checkLocal c3511M c3511S 2) c3511tl.values = true := by
  decide +kernel
theorem c3511tr_closed : every (GhostNGram.checkLocal c3511M c3511S 2) c3511tr.values = true := by
  decide +kernel
theorem c3511t_closed : every (GhostNGram.checkLocal c3511M c3511S 2) c3511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723165149129) c3511tl c3511tr (by decide +kernel) c3511tl_closed c3511tr_closed
noncomputable def c3511 : VerifiedNonhalting4 := ⟨c3511M,
  GhostNGram.check_neverHalts c3511M c3511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3511t_closed)⟩
noncomputable def c3512M : Machine 4 := unpackMachine4 5006053217
noncomputable def c3512tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x188a9dcb8a06218772e282a861dcb8a02a2a772e2800029dcb8a0000000006000002e2b1800000792c600a861dcb8a0
noncomputable def c3512tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca0588aae2b8a0aa2ab8ae282a862e2b8a0000ab8ae280a862e2b8a06218b8ae280a8aae2b8a0
noncomputable def c3512tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2923427575968) c3512tlll c3512tllr
noncomputable def c3512tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x150e5c6ac50c400eeab1455003baac400000f25950001258ca040003971595000115c565405400eeab1
noncomputable def c3512tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x150e5c57550c400ee5d5455003b97551544571ab14550e5c6ac40544571ab1431115c6ac405400ee5d5
noncomputable def c3512tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152185211569) c3512tlrl c3512tlrr
noncomputable def c3512tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72757889) c3512tll c3512tlr
noncomputable def c3512trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1886000773a000ab8ad0380029e4b40e000a001e48915445715d54550e5c575405445715d5431115c5754002800040e
noncomputable def c3512trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x622a772d11aa861dcb4462a2a772d118a861dcb4462a2a001dce988a800773aaa2a001dce98861dcb446
noncomputable def c3512trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2922188404538) c3512trll c3512trlr
noncomputable def c3512trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1500000e0ea8aae2b4462a18001dd28a8aae2b4462a18b8ad1198862e2b446aa18b8ad11988aae2b446
noncomputable def c3512trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15003c98bd0c4457162f455115c58bd154397162f455003b98bc054397162f4310e5c58bc054457162f
noncomputable def c3512trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152125953583) c3512trrl c3512trrr
noncomputable def c3512tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2923427574854) c3512trl c3512trr
noncomputable def c3512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152185210325) c3512tl c3512tr
noncomputable def c3512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xf28ae2e5c40771e4b5c56772c0038000), (unpackWindows 11 3 5 0x1545588a9515aa18c430a8622a8431002a00028000), c3512t⟩
theorem c3512tlll_closed : every (GhostNGram.checkLocal c3512M c3512S 2) c3512tlll.values = true := by
  decide +kernel
theorem c3512tllr_closed : every (GhostNGram.checkLocal c3512M c3512S 2) c3512tllr.values = true := by
  decide +kernel
theorem c3512tll_closed : every (GhostNGram.checkLocal c3512M c3512S 2) c3512tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2923427575968) c3512tlll c3512tllr (by decide +kernel) c3512tlll_closed c3512tllr_closed
theorem c3512tlrl_closed : every (GhostNGram.checkLocal c3512M c3512S 2) c3512tlrl.values = true := by
  decide +kernel
theorem c3512tlrr_closed : every (GhostNGram.checkLocal c3512M c3512S 2) c3512tlrr.values = true := by
  decide +kernel
theorem c3512tlr_closed : every (GhostNGram.checkLocal c3512M c3512S 2) c3512tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152185211569) c3512tlrl c3512tlrr (by decide +kernel) c3512tlrl_closed c3512tlrr_closed
theorem c3512tl_closed : every (GhostNGram.checkLocal c3512M c3512S 2) c3512tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72757889) c3512tll c3512tlr (by decide +kernel) c3512tll_closed c3512tlr_closed
theorem c3512trll_closed : every (GhostNGram.checkLocal c3512M c3512S 2) c3512trll.values = true := by
  decide +kernel
theorem c3512trlr_closed : every (GhostNGram.checkLocal c3512M c3512S 2) c3512trlr.values = true := by
  decide +kernel
theorem c3512trl_closed : every (GhostNGram.checkLocal c3512M c3512S 2) c3512trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2922188404538) c3512trll c3512trlr (by decide +kernel) c3512trll_closed c3512trlr_closed
theorem c3512trrl_closed : every (GhostNGram.checkLocal c3512M c3512S 2) c3512trrl.values = true := by
  decide +kernel
theorem c3512trrr_closed : every (GhostNGram.checkLocal c3512M c3512S 2) c3512trrr.values = true := by
  decide +kernel
theorem c3512trr_closed : every (GhostNGram.checkLocal c3512M c3512S 2) c3512trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152125953583) c3512trrl c3512trrr (by decide +kernel) c3512trrl_closed c3512trrr_closed
theorem c3512tr_closed : every (GhostNGram.checkLocal c3512M c3512S 2) c3512tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2923427574854) c3512trl c3512trr (by decide +kernel) c3512trl_closed c3512trr_closed
theorem c3512t_closed : every (GhostNGram.checkLocal c3512M c3512S 2) c3512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152185210325) c3512tl c3512tr (by decide +kernel) c3512tl_closed c3512tr_closed
noncomputable def c3512 : VerifiedNonhalting4 := ⟨c3512M,
  GhostNGram.check_neverHalts c3512M c3512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3512t_closed)⟩
noncomputable def c3513M : Machine 4 := unpackMachine4 8846053217
noncomputable def c3513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc23f083f10cf40fd03c03f000c0c303cc00f1
noncomputable def c3513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30fc0cf3333c38cce3f3b0f3
noncomputable def c3513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3513tl c3513tr
noncomputable def c3513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3513t⟩
theorem c3513tl_closed : every (GhostNGram.checkLocal c3513M c3513S 1) c3513tl.values = true := by
  decide +kernel
theorem c3513tr_closed : every (GhostNGram.checkLocal c3513M c3513S 1) c3513tr.values = true := by
  decide +kernel
theorem c3513t_closed : every (GhostNGram.checkLocal c3513M c3513S 1) c3513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3513tl c3513tr (by decide +kernel) c3513tl_closed c3513tr_closed
noncomputable def c3513 : VerifiedNonhalting4 := ⟨c3513M,
  GhostNGram.check_neverHalts c3513M c3513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3513t_closed)⟩
noncomputable def c3514M : Machine 4 := unpackMachine4 11406053217
noncomputable def c3514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc23038c023c08cc20fc403d00c00f003c433d
noncomputable def c3514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfcccf0f33338fcec0cf3f3
noncomputable def c3514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3514tl c3514tr
noncomputable def c3514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3514t⟩
theorem c3514tl_closed : every (GhostNGram.checkLocal c3514M c3514S 1) c3514tl.values = true := by
  decide +kernel
theorem c3514tr_closed : every (GhostNGram.checkLocal c3514M c3514S 1) c3514tr.values = true := by
  decide +kernel
theorem c3514t_closed : every (GhostNGram.checkLocal c3514M c3514S 1) c3514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3514tl c3514tr (by decide +kernel) c3514tl_closed c3514tr_closed
noncomputable def c3514 : VerifiedNonhalting4 := ⟨c3514M,
  GhostNGram.check_neverHalts c3514M c3514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3514t_closed)⟩
noncomputable def c3515M : Machine 4 := unpackMachine4 12686053217
noncomputable def c3515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce3338c0e3308fc23c383f10cf433100c00f003c40c2
noncomputable def c3515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3cf33c3ccc3300cf033cccf3f3
noncomputable def c3515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3515tl c3515tr
noncomputable def c3515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3515t⟩
theorem c3515tl_closed : every (GhostNGram.checkLocal c3515M c3515S 1) c3515tl.values = true := by
  decide +kernel
theorem c3515tr_closed : every (GhostNGram.checkLocal c3515M c3515S 1) c3515tr.values = true := by
  decide +kernel
theorem c3515t_closed : every (GhostNGram.checkLocal c3515M c3515S 1) c3515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3515tl c3515tr (by decide +kernel) c3515tl_closed c3515tr_closed
noncomputable def c3515 : VerifiedNonhalting4 := ⟨c3515M,
  GhostNGram.check_neverHalts c3515M c3515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3515t_closed)⟩
noncomputable def c3516M : Machine 4 := unpackMachine4 17806053217
noncomputable def c3516tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff1300f400f10ffc33ff000fc43cf0cf3c330f0000c030f0033c00ff0
noncomputable def c3516tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf30833c2cc00830c2cc308c3fd03ff4cf3d30cf40f3d00ff4cffd
noncomputable def c3516tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c3516tll c3516tlr
noncomputable def c3516trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333ce0ff3b3ccecc3383cce0cf3b330ecfc38300e0ff0b3fc2cc03830ce
noncomputable def c3516trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff33cfcc0ff333fccff3300fcccf3300ccc0f330fccc33f
noncomputable def c3516tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c3516trl c3516trr
noncomputable def c3516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c3516tl c3516tr
noncomputable def c3516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c3516t⟩
theorem c3516tll_closed : every (GhostNGram.checkLocal c3516M c3516S 2) c3516tll.values = true := by
  decide +kernel
theorem c3516tlr_closed : every (GhostNGram.checkLocal c3516M c3516S 2) c3516tlr.values = true := by
  decide +kernel
theorem c3516tl_closed : every (GhostNGram.checkLocal c3516M c3516S 2) c3516tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c3516tll c3516tlr (by decide +kernel) c3516tll_closed c3516tlr_closed
theorem c3516trl_closed : every (GhostNGram.checkLocal c3516M c3516S 2) c3516trl.values = true := by
  decide +kernel
theorem c3516trr_closed : every (GhostNGram.checkLocal c3516M c3516S 2) c3516trr.values = true := by
  decide +kernel
theorem c3516tr_closed : every (GhostNGram.checkLocal c3516M c3516S 2) c3516tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c3516trl c3516trr (by decide +kernel) c3516trl_closed c3516trr_closed
theorem c3516t_closed : every (GhostNGram.checkLocal c3516M c3516S 2) c3516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c3516tl c3516tr (by decide +kernel) c3516tl_closed c3516tr_closed
noncomputable def c3516 : VerifiedNonhalting4 := ⟨c3516M,
  GhostNGram.check_neverHalts c3516M c3516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3516t_closed)⟩
noncomputable def c3517M : Machine 4 := unpackMachine4 19086053217
noncomputable def c3517tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa4e8001e93a74a0007a4e000a001e08805400efa364526001e93800000f0595000a00010380000003281000000006000001e0b1800001058ca040029e0b40e
noncomputable def c3517tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa8a00079bf2a1a001df0e74a000099fa528000267c05400f06afa5260000e0d149800099f01500000e0e93980003839d260000e0e93a000099f
noncomputable def c3517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2837362801230) c3517tl c3517tr
noncomputable def c3517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e0782c0038000), (unpackWindows 8 3 5 0xa5293a5293a1514452602a00028000), c3517t⟩
theorem c3517tl_closed : every (GhostNGram.checkLocal c3517M c3517S 2) c3517tl.values = true := by
  decide +kernel
theorem c3517tr_closed : every (GhostNGram.checkLocal c3517M c3517S 2) c3517tr.values = true := by
  decide +kernel
theorem c3517t_closed : every (GhostNGram.checkLocal c3517M c3517S 2) c3517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2837362801230) c3517tl c3517tr (by decide +kernel) c3517tl_closed c3517tr_closed
noncomputable def c3517 : VerifiedNonhalting4 := ⟨c3517M,
  GhostNGram.check_neverHalts c3517M c3517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3517t_closed)⟩
noncomputable def c3518M : Machine 4 := unpackMachine4 21646053217
noncomputable def c3518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc23f083f10cf43fd0fc0ff000c00f033c00f1
noncomputable def c3518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff3f3c0ff33fc0cf3333c38cce3f3b0f3
noncomputable def c3518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3518tl c3518tr
noncomputable def c3518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3518t⟩
theorem c3518tl_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518tl.values = true := by
  decide +kernel
theorem c3518tr_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518tr.values = true := by
  decide +kernel
theorem c3518t_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3518tl c3518tr (by decide +kernel) c3518tl_closed c3518tr_closed
noncomputable def c3518 : VerifiedNonhalting4 := ⟨c3518M,
  GhostNGram.check_neverHalts c3518M c3518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3518t_closed)⟩
noncomputable def c3519M : Machine 4 := unpackMachine4 24206053217
noncomputable def c3519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e3308fc230383f100c00f003c433d
noncomputable def c3519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff0f33f3b033cccf3f3
noncomputable def c3519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3519tl c3519tr
noncomputable def c3519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3519t⟩
theorem c3519tl_closed : every (GhostNGram.checkLocal c3519M c3519S 1) c3519tl.values = true := by
  decide +kernel
theorem c3519tr_closed : every (GhostNGram.checkLocal c3519M c3519S 1) c3519tr.values = true := by
  decide +kernel
theorem c3519t_closed : every (GhostNGram.checkLocal c3519M c3519S 1) c3519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3519tl c3519tr (by decide +kernel) c3519tl_closed c3519tr_closed
noncomputable def c3519 : VerifiedNonhalting4 := ⟨c3519M,
  GhostNGram.check_neverHalts c3519M c3519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3519t_closed)⟩
noncomputable def c3520M : Machine 4 := unpackMachine4 25486053217
noncomputable def c3520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce0f38c0e0f08fc23c383f10cf433100c00f003c4cc2
noncomputable def c3520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffc0ff33fc3fc3f3cfcf0f3c0cf33333ccff3
noncomputable def c3520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3520tl c3520tr
noncomputable def c3520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3520t⟩
theorem c3520tl_closed : every (GhostNGram.checkLocal c3520M c3520S 1) c3520tl.values = true := by
  decide +kernel
theorem c3520tr_closed : every (GhostNGram.checkLocal c3520M c3520S 1) c3520tr.values = true := by
  decide +kernel
theorem c3520t_closed : every (GhostNGram.checkLocal c3520M c3520S 1) c3520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3520tl c3520tr (by decide +kernel) c3520tl_closed c3520tr_closed
noncomputable def c3520 : VerifiedNonhalting4 := ⟨c3520M,
  GhostNGram.check_neverHalts c3520M c3520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3520t_closed)⟩
noncomputable def c3521M : Machine 4 := unpackMachine4 1166061217
noncomputable def c3521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3cfccf0ec0cf3333308fc200c00f10cf4c0e
noncomputable def c3521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3521t⟩
theorem c3521t_closed : every (GhostNGram.checkLocal c3521M c3521S 1) c3521t.values = true := by
  decide +kernel
noncomputable def c3521 : VerifiedNonhalting4 := ⟨c3521M,
  GhostNGram.check_neverHalts c3521M c3521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3521t_closed)⟩
noncomputable def c3522M : Machine 4 := unpackMachine4 1166069217
noncomputable def c3522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3cfcf0333038f0ecccc0c233080f100c03310cf4fc2
noncomputable def c3522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3522t⟩
theorem c3522t_closed : every (GhostNGram.checkLocal c3522M c3522S 1) c3522t.values = true := by
  decide +kernel
noncomputable def c3522 : VerifiedNonhalting4 := ⟨c3522M,
  GhostNGram.check_neverHalts c3522M c3522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3522t_closed)⟩
noncomputable def c3523M : Machine 4 := unpackMachine4 1166077217
noncomputable def c3523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3ccccf0ec0cc0f33f08cc20f080f100c03310cf4c0e
noncomputable def c3523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3523t⟩
theorem c3523t_closed : every (GhostNGram.checkLocal c3523M c3523S 1) c3523t.values = true := by
  decide +kernel
noncomputable def c3523 : VerifiedNonhalting4 := ⟨c3523M,
  GhostNGram.check_neverHalts c3523M c3523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3523t_closed)⟩
noncomputable def c3524M : Machine 4 := unpackMachine4 2446245217
noncomputable def c3524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3f0333038ccec03c3f1cfc40f100c00f0c3c4cc2
noncomputable def c3524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3524t⟩
theorem c3524t_closed : every (GhostNGram.checkLocal c3524M c3524S 1) c3524t.values = true := by
  decide +kernel
noncomputable def c3524 : VerifiedNonhalting4 := ⟨c3524M,
  GhostNGram.check_neverHalts c3524M c3524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3524t_closed)⟩
noncomputable def c3525M : Machine 4 := unpackMachine4 3726245217
noncomputable def c3525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc0cc30f330803003c4c0e
noncomputable def c3525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3525t⟩
theorem c3525t_closed : every (GhostNGram.checkLocal c3525M c3525S 1) c3525t.values = true := by
  decide +kernel
noncomputable def c3525 : VerifiedNonhalting4 := ⟨c3525M,
  GhostNGram.check_neverHalts c3525M c3525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3525t_closed)⟩
noncomputable def c3526M : Machine 4 := unpackMachine4 8846245217
noncomputable def c3526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f30c3f033cccf0f33f08c0e00c00f13308f0e
noncomputable def c3526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3526t⟩
theorem c3526t_closed : every (GhostNGram.checkLocal c3526M c3526S 1) c3526t.values = true := by
  decide +kernel
noncomputable def c3526 : VerifiedNonhalting4 := ⟨c3526M,
  GhostNGram.check_neverHalts c3526M c3526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3526t_closed)⟩
noncomputable def c3527M : Machine 4 := unpackMachine4 10126245217
noncomputable def c3527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fcfcc00fccccf0ec0cf0f33f08f0233080f100c00313008c0e
noncomputable def c3527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3527t⟩
theorem c3527t_closed : every (GhostNGram.checkLocal c3527M c3527S 1) c3527t.values = true := by
  decide +kernel
noncomputable def c3527 : VerifiedNonhalting4 := ⟨c3527M,
  GhostNGram.check_neverHalts c3527M c3527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3527t_closed)⟩
noncomputable def c3528M : Machine 4 := unpackMachine4 15246261217
noncomputable def c3528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3038c02330b03303340f10034cf000c0c3000c43cd
noncomputable def c3528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3528t⟩
theorem c3528t_closed : every (GhostNGram.checkLocal c3528M c3528S 1) c3528t.values = true := by
  decide +kernel
noncomputable def c3528 : VerifiedNonhalting4 := ⟨c3528M,
  GhostNGram.check_neverHalts c3528M c3528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3528t_closed)⟩
noncomputable def c3529M : Machine 4 := unpackMachine4 15246269217
noncomputable def c3529tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c20033403cd003083cf0000c030300c3c000f1
noncomputable def c3529tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f300cc0333000fc0cce00038300e003380033
noncomputable def c3529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c3529tl c3529tr
noncomputable def c3529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c3529t⟩
theorem c3529tl_closed : every (GhostNGram.checkLocal c3529M c3529S 2) c3529tl.values = true := by
  decide +kernel
theorem c3529tr_closed : every (GhostNGram.checkLocal c3529M c3529S 2) c3529tr.values = true := by
  decide +kernel
theorem c3529t_closed : every (GhostNGram.checkLocal c3529M c3529S 2) c3529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c3529tl c3529tr (by decide +kernel) c3529tl_closed c3529tr_closed
noncomputable def c3529 : VerifiedNonhalting4 := ⟨c3529M,
  GhostNGram.check_neverHalts c3529M c3529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3529t_closed)⟩
noncomputable def c3530M : Machine 4 := unpackMachine4 15246293217
noncomputable def c3530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fc3cf3f3c0ccc0e3c3b33333080f10f34cf000c03303fc0fc2
noncomputable def c3530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3530t⟩
theorem c3530t_closed : every (GhostNGram.checkLocal c3530M c3530S 1) c3530t.values = true := by
  decide +kernel
noncomputable def c3530 : VerifiedNonhalting4 := ⟨c3530M,
  GhostNGram.check_neverHalts c3530M c3530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3530t_closed)⟩
noncomputable def c3531M : Machine 4 := unpackMachine4 15246301217
noncomputable def c3531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30330cfccc23f08c0e0cc40f100c0cf03fc03cd
noncomputable def c3531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3531t⟩
theorem c3531t_closed : every (GhostNGram.checkLocal c3531M c3531S 1) c3531t.values = true := by
  decide +kernel
noncomputable def c3531 : VerifiedNonhalting4 := ⟨c3531M,
  GhostNGram.check_neverHalts c3531M c3531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3531t_closed)⟩
noncomputable def c3532M : Machine 4 := unpackMachine4 15246309217
noncomputable def c3532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc20c080c233080f100c0cf03fc03cd
noncomputable def c3532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff0f3cfcc3333c38033c0cf333
noncomputable def c3532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3532tl c3532tr
noncomputable def c3532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3532t⟩
theorem c3532tl_closed : every (GhostNGram.checkLocal c3532M c3532S 1) c3532tl.values = true := by
  decide +kernel
theorem c3532tr_closed : every (GhostNGram.checkLocal c3532M c3532S 1) c3532tr.values = true := by
  decide +kernel
theorem c3532t_closed : every (GhostNGram.checkLocal c3532M c3532S 1) c3532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3532tl c3532tr (by decide +kernel) c3532tl_closed c3532tr_closed
noncomputable def c3532 : VerifiedNonhalting4 := ⟨c3532M,
  GhostNGram.check_neverHalts c3532M c3532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3532t_closed)⟩
noncomputable def c3533M : Machine 4 := unpackMachine4 15246317217
noncomputable def c3533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff0f3cfcc3333c3b033ccccfc20308cc203c403033c0ff00f34c0e
noncomputable def c3533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3533t⟩
theorem c3533t_closed : every (GhostNGram.checkLocal c3533M c3533S 1) c3533t.values = true := by
  decide +kernel
noncomputable def c3533 : VerifiedNonhalting4 := ⟨c3533M,
  GhostNGram.check_neverHalts c3533M c3533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3533t_closed)⟩
noncomputable def c3534M : Machine 4 := unpackMachine4 15246341217
noncomputable def c3534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff7c3d33f7cfdf3c3c3100c3c3033c00f1
noncomputable def c3534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f303b033f008cc2f308c3f
noncomputable def c3534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3534tl c3534tr
noncomputable def c3534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3534t⟩
theorem c3534tl_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534tl.values = true := by
  decide +kernel
theorem c3534tr_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534tr.values = true := by
  decide +kernel
theorem c3534t_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3534tl c3534tr (by decide +kernel) c3534tl_closed c3534tr_closed
noncomputable def c3534 : VerifiedNonhalting4 := ⟨c3534M,
  GhostNGram.check_neverHalts c3534M c3534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3534t_closed)⟩
noncomputable def c3535M : Machine 4 := unpackMachine4 15246349217
noncomputable def c3535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff03f0cfccce3308c0ec0cc3fd03f70fd03c403030c0cf0c3c73fd
noncomputable def c3535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3535t⟩
theorem c3535t_closed : every (GhostNGram.checkLocal c3535M c3535S 1) c3535t.values = true := by
  decide +kernel
noncomputable def c3535 : VerifiedNonhalting4 := ⟨c3535M,
  GhostNGram.check_neverHalts c3535M c3535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3535t_closed)⟩
noncomputable def c3536M : Machine 4 := unpackMachine4 15246389217
noncomputable def c3536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf080c233080f100c0cf03fc03fd
noncomputable def c3536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff0f3cfcc3333038f0ec0cf333
noncomputable def c3536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3536tl c3536tr
noncomputable def c3536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3536t⟩
theorem c3536tl_closed : every (GhostNGram.checkLocal c3536M c3536S 1) c3536tl.values = true := by
  decide +kernel
theorem c3536tr_closed : every (GhostNGram.checkLocal c3536M c3536S 1) c3536tr.values = true := by
  decide +kernel
theorem c3536t_closed : every (GhostNGram.checkLocal c3536M c3536S 1) c3536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3536tl c3536tr (by decide +kernel) c3536tl_closed c3536tr_closed
noncomputable def c3536 : VerifiedNonhalting4 := ⟨c3536M,
  GhostNGram.check_neverHalts c3536M c3536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3536t_closed)⟩
noncomputable def c3537M : Machine 4 := unpackMachine4 15246397217
noncomputable def c3537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc20308cc20f080f100c0cf03fc03fd
noncomputable def c3537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3f3cfcf3333c3b0330ccf0f3
noncomputable def c3537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3537tl c3537tr
noncomputable def c3537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3537t⟩
theorem c3537tl_closed : every (GhostNGram.checkLocal c3537M c3537S 1) c3537tl.values = true := by
  decide +kernel
theorem c3537tr_closed : every (GhostNGram.checkLocal c3537M c3537S 1) c3537tr.values = true := by
  decide +kernel
theorem c3537t_closed : every (GhostNGram.checkLocal c3537M c3537S 1) c3537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3537tl c3537tr (by decide +kernel) c3537tl_closed c3537tr_closed
noncomputable def c3537 : VerifiedNonhalting4 := ⟨c3537M,
  GhostNGram.check_neverHalts c3537M c3537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3537t_closed)⟩
noncomputable def c3538M : Machine 4 := unpackMachine4 16526245217
noncomputable def c3538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff03b0330cfccc2f308cf100c00f1f3c4c0e
noncomputable def c3538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3538t⟩
theorem c3538t_closed : every (GhostNGram.checkLocal c3538M c3538S 1) c3538t.values = true := by
  decide +kernel
noncomputable def c3538 : VerifiedNonhalting4 := ⟨c3538M,
  GhostNGram.check_neverHalts c3538M c3538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3538t_closed)⟩
noncomputable def c3539M : Machine 4 := unpackMachine4 21646261217
noncomputable def c3539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc23008f02033400d0c343cd03c40310cc4cf000c00f03fc03f1
noncomputable def c3539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0cfc03fc0ff33fc3cf033cccccce3038f0e3f3b3f3
noncomputable def c3539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3539tl c3539tr
noncomputable def c3539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3539t⟩
theorem c3539tl_closed : every (GhostNGram.checkLocal c3539M c3539S 1) c3539tl.values = true := by
  decide +kernel
theorem c3539tr_closed : every (GhostNGram.checkLocal c3539M c3539S 1) c3539tr.values = true := by
  decide +kernel
theorem c3539t_closed : every (GhostNGram.checkLocal c3539M c3539S 1) c3539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3539tl c3539tr (by decide +kernel) c3539tl_closed c3539tr_closed
noncomputable def c3539 : VerifiedNonhalting4 := ⟨c3539M,
  GhostNGram.check_neverHalts c3539M c3539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3539t_closed)⟩
noncomputable def c3540M : Machine 4 := unpackMachine4 21646269217
noncomputable def c3540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x338cce3038cc23f08f0e0fc4ff003c4cf000c00f00fc03cd
noncomputable def c3540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ff0cff33fc3ff3f300ff3333f3b033c3cf03f
noncomputable def c3540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c3540tl c3540tr
noncomputable def c3540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3540t⟩
theorem c3540tl_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540tl.values = true := by
  decide +kernel
theorem c3540tr_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540tr.values = true := by
  decide +kernel
theorem c3540t_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c3540tl c3540tr (by decide +kernel) c3540tl_closed c3540tr_closed
noncomputable def c3540 : VerifiedNonhalting4 := ⟨c3540M,
  GhostNGram.check_neverHalts c3540M c3540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3540t_closed)⟩
noncomputable def c3541M : Machine 4 := unpackMachine4 21646277217
noncomputable def c3541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e0f34cc23f08ff003c4cf000c00f00fc03f1
noncomputable def c3541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3ff3f3c0ff3333f3b033c3cc33f
noncomputable def c3541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3541tl c3541tr
noncomputable def c3541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3541t⟩
theorem c3541tl_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541tl.values = true := by
  decide +kernel
theorem c3541tr_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541tr.values = true := by
  decide +kernel
theorem c3541t_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3541tl c3541tr (by decide +kernel) c3541tl_closed c3541tr_closed
noncomputable def c3541 : VerifiedNonhalting4 := ⟨c3541M,
  GhostNGram.check_neverHalts c3541M c3541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3541t_closed)⟩
noncomputable def c3542M : Machine 4 := unpackMachine4 21646293217
noncomputable def c3542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc230383f10f34cc233c0ff000c033003c00f1
noncomputable def c3542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff03f0cff33fcccf0f33338fcec0cf3f3
noncomputable def c3542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3542tl c3542tr
noncomputable def c3542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3542t⟩
theorem c3542tl_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542tl.values = true := by
  decide +kernel
theorem c3542tr_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542tr.values = true := by
  decide +kernel
theorem c3542t_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3542tl c3542tr (by decide +kernel) c3542tl_closed c3542tr_closed
noncomputable def c3542 : VerifiedNonhalting4 := ⟨c3542M,
  GhostNGram.check_neverHalts c3542M c3542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3542t_closed)⟩
noncomputable def c3543M : Machine 4 := unpackMachine4 21646301217
noncomputable def c3543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc230383f10f34cc23fc033100c00f033c00f1
noncomputable def c3543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff03f0cff33fcccf0f33338fcec0cf3f3
noncomputable def c3543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3543tl c3543tr
noncomputable def c3543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3543t⟩
theorem c3543tl_closed : every (GhostNGram.checkLocal c3543M c3543S 1) c3543tl.values = true := by
  decide +kernel
theorem c3543tr_closed : every (GhostNGram.checkLocal c3543M c3543S 1) c3543tr.values = true := by
  decide +kernel
theorem c3543t_closed : every (GhostNGram.checkLocal c3543M c3543S 1) c3543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3543tl c3543tr (by decide +kernel) c3543tl_closed c3543tr_closed
noncomputable def c3543 : VerifiedNonhalting4 := ⟨c3543M,
  GhostNGram.check_neverHalts c3543M c3543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3543t_closed)⟩
noncomputable def c3544M : Machine 4 := unpackMachine4 21646309217
noncomputable def c3544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c38cc20c080c23f080f10fc4cf000c00f03fc03cd
noncomputable def c3544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffc0fc33fccff333c3cf0333f380330ccf3f3
noncomputable def c3544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3544tl c3544tr
noncomputable def c3544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3544t⟩
theorem c3544tl_closed : every (GhostNGram.checkLocal c3544M c3544S 1) c3544tl.values = true := by
  decide +kernel
theorem c3544tr_closed : every (GhostNGram.checkLocal c3544M c3544S 1) c3544tr.values = true := by
  decide +kernel
theorem c3544t_closed : every (GhostNGram.checkLocal c3544M c3544S 1) c3544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3544tl c3544tr (by decide +kernel) c3544tl_closed c3544tr_closed
noncomputable def c3544 : VerifiedNonhalting4 := ⟨c3544M,
  GhostNGram.check_neverHalts c3544M c3544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3544t_closed)⟩
noncomputable def c3545M : Machine 4 := unpackMachine4 21646317217
noncomputable def c3545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e0308cc23f080f10fc4cf000c00f03fc03cd
noncomputable def c3545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff03f0cff33fcccf0f33f3b0330ccf3f3
noncomputable def c3545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3545tl c3545tr
noncomputable def c3545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3545t⟩
theorem c3545tl_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545tl.values = true := by
  decide +kernel
theorem c3545tr_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545tr.values = true := by
  decide +kernel
theorem c3545t_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3545tl c3545tr (by decide +kernel) c3545tl_closed c3545tr_closed
noncomputable def c3545 : VerifiedNonhalting4 := ⟨c3545M,
  GhostNGram.check_neverHalts c3545M c3545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3545t_closed)⟩
noncomputable def c3546M : Machine 4 := unpackMachine4 21646349217
noncomputable def c3546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e3c383fd3308fc23fc00f100c00f033c03f1
noncomputable def c3546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc33fccff0ffc3cf3f33f3b033cccf03f
noncomputable def c3546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3546tl c3546tr
noncomputable def c3546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3546t⟩
theorem c3546tl_closed : every (GhostNGram.checkLocal c3546M c3546S 1) c3546tl.values = true := by
  decide +kernel
theorem c3546tr_closed : every (GhostNGram.checkLocal c3546M c3546S 1) c3546tr.values = true := by
  decide +kernel
theorem c3546t_closed : every (GhostNGram.checkLocal c3546M c3546S 1) c3546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3546tl c3546tr (by decide +kernel) c3546tl_closed c3546tr_closed
noncomputable def c3546 : VerifiedNonhalting4 := ⟨c3546M,
  GhostNGram.check_neverHalts c3546M c3546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3546t_closed)⟩
noncomputable def c3547M : Machine 4 := unpackMachine4 21646373217
noncomputable def c3547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc230383f10ff4cc20fc0ff000c00f033c00f1
noncomputable def c3547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff03f0cff33fcccf0f33338fcec0cf3f3
noncomputable def c3547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3547tl c3547tr
noncomputable def c3547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3547t⟩
theorem c3547tl_closed : every (GhostNGram.checkLocal c3547M c3547S 1) c3547tl.values = true := by
  decide +kernel
theorem c3547tr_closed : every (GhostNGram.checkLocal c3547M c3547S 1) c3547tr.values = true := by
  decide +kernel
theorem c3547t_closed : every (GhostNGram.checkLocal c3547M c3547S 1) c3547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3547tl c3547tr (by decide +kernel) c3547tl_closed c3547tr_closed
noncomputable def c3547 : VerifiedNonhalting4 := ⟨c3547M,
  GhostNGram.check_neverHalts c3547M c3547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3547t_closed)⟩
noncomputable def c3548M : Machine 4 := unpackMachine4 21646381217
noncomputable def c3548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e3c383fd3308fc23fc00f100c00f033c03f1
noncomputable def c3548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc33fccff0ffc3cf3f33f3b033cccf03f
noncomputable def c3548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3548tl c3548tr
noncomputable def c3548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3548t⟩
theorem c3548tl_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548tl.values = true := by
  decide +kernel
theorem c3548tr_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548tr.values = true := by
  decide +kernel
theorem c3548t_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3548tl c3548tr (by decide +kernel) c3548tl_closed c3548tr_closed
noncomputable def c3548 : VerifiedNonhalting4 := ⟨c3548M,
  GhostNGram.check_neverHalts c3548M c3548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3548t_closed)⟩
noncomputable def c3549M : Machine 4 := unpackMachine4 21646389217
noncomputable def c3549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f08c0e0308cc20f080f10fc4cf000c00f03fc03fd
noncomputable def c3549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffc0fc33fccff333c3cf0333338fce0ccf3f3
noncomputable def c3549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3549tl c3549tr
noncomputable def c3549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3549t⟩
theorem c3549tl_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549tl.values = true := by
  decide +kernel
theorem c3549tr_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549tr.values = true := by
  decide +kernel
theorem c3549t_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3549tl c3549tr (by decide +kernel) c3549tl_closed c3549tr_closed
noncomputable def c3549 : VerifiedNonhalting4 := ⟨c3549M,
  GhostNGram.check_neverHalts c3549M c3549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3549t_closed)⟩
noncomputable def c3550M : Machine 4 := unpackMachine4 21646397217
noncomputable def c3550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c383c20308cc23f080f10fc4cf000c00f03fc03fd
noncomputable def c3550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffc0fc33fccff0f30fcc3333f3b033cccf3f3
noncomputable def c3550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3550tl c3550tr
noncomputable def c3550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3550t⟩
theorem c3550tl_closed : every (GhostNGram.checkLocal c3550M c3550S 1) c3550tl.values = true := by
  decide +kernel
theorem c3550tr_closed : every (GhostNGram.checkLocal c3550M c3550S 1) c3550tr.values = true := by
  decide +kernel
theorem c3550t_closed : every (GhostNGram.checkLocal c3550M c3550S 1) c3550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3550tl c3550tr (by decide +kernel) c3550tl_closed c3550tr_closed
noncomputable def c3550 : VerifiedNonhalting4 := ⟨c3550M,
  GhostNGram.check_neverHalts c3550M c3550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3550t_closed)⟩
noncomputable def c3551M : Machine 4 := unpackMachine4 22926245217
noncomputable def c3551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f30cff033cccf0f33f08c0e00c00f13308f0e
noncomputable def c3551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3551t⟩
theorem c3551t_closed : every (GhostNGram.checkLocal c3551M c3551S 1) c3551t.values = true := by
  decide +kernel
noncomputable def c3551 : VerifiedNonhalting4 := ⟨c3551M,
  GhostNGram.check_neverHalts c3551M c3551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3551t_closed)⟩
noncomputable def c3552M : Machine 4 := unpackMachine4 1166613257
noncomputable def c3552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c4f0cfc3030c00c3c30f03330c
noncomputable def c3552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcf23038c32c3c4ccdf334cf2
noncomputable def c3552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3552tl c3552tr
noncomputable def c3552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3552t⟩
theorem c3552tl_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552tl.values = true := by
  decide +kernel
theorem c3552tr_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552tr.values = true := by
  decide +kernel
theorem c3552t_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3552tl c3552tr (by decide +kernel) c3552tl_closed c3552tr_closed
noncomputable def c3552 : VerifiedNonhalting4 := ⟨c3552M,
  GhostNGram.check_neverHalts c3552M c3552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3552t_closed)⟩
noncomputable def c3553M : Machine 4 := unpackMachine4 1166621257
noncomputable def c3553tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59ba318d0016601c6340059d1d18d0016638c6342ed980038d0000000006030538000180016e0003090059c68e8d0
noncomputable def c3553tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x118d1c5400051d47150000e8d1c54000468e2812df00000a0400000032810000ea38a04b7c0074715
noncomputable def c3553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24098576592) c3553tll c3553tlr
noncomputable def c3553trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16e3a39b84002c631a4d000b1a3a9740028e31a4d016e38d1cd4b768071a4d000b4746934002ba31a4d
noncomputable def c3553trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x154000120c002ba349ba000b18d26e8002d1d49ba000a00014380028009baa2dda01d26e80028e349ba
noncomputable def c3553tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3264846234498) c3553trl c3553trr
noncomputable def c3553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3264846248477) c3553tl c3553tr
noncomputable def c3553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4634746838d28ea00748c62e8c4718d1d100e31a380018000), (unpackWindows 6 3 5 0xb7c00b72ddb7c140028000), c3553t⟩
theorem c3553tll_closed : every (GhostNGram.checkLocal c3553M c3553S 2) c3553tll.values = true := by
  decide +kernel
theorem c3553tlr_closed : every (GhostNGram.checkLocal c3553M c3553S 2) c3553tlr.values = true := by
  decide +kernel
theorem c3553tl_closed : every (GhostNGram.checkLocal c3553M c3553S 2) c3553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24098576592) c3553tll c3553tlr (by decide +kernel) c3553tll_closed c3553tlr_closed
theorem c3553trl_closed : every (GhostNGram.checkLocal c3553M c3553S 2) c3553trl.values = true := by
  decide +kernel
theorem c3553trr_closed : every (GhostNGram.checkLocal c3553M c3553S 2) c3553trr.values = true := by
  decide +kernel
theorem c3553tr_closed : every (GhostNGram.checkLocal c3553M c3553S 2) c3553tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3264846234498) c3553trl c3553trr (by decide +kernel) c3553trl_closed c3553trr_closed
theorem c3553t_closed : every (GhostNGram.checkLocal c3553M c3553S 2) c3553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3264846248477) c3553tl c3553tr (by decide +kernel) c3553tl_closed c3553tr_closed
noncomputable def c3553 : VerifiedNonhalting4 := ⟨c3553M,
  GhostNGram.check_neverHalts c3553M c3553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3553t_closed)⟩
noncomputable def c3554M : Machine 4 := unpackMachine4 1166629257
noncomputable def c3554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8ccdc3c700df337cccc0c7c0c00c3c3033300f1
noncomputable def c3554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cff0ecc38f0ec0cfff2303b3f2f3c83f23fc830e
noncomputable def c3554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3554tl c3554tr
noncomputable def c3554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3554t⟩
theorem c3554tl_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554tl.values = true := by
  decide +kernel
theorem c3554tr_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554tr.values = true := by
  decide +kernel
theorem c3554t_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3554tl c3554tr (by decide +kernel) c3554tl_closed c3554tr_closed
noncomputable def c3554 : VerifiedNonhalting4 := ⟨c3554M,
  GhostNGram.check_neverHalts c3554M c3554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3554t_closed)⟩
noncomputable def c3555M : Machine 4 := unpackMachine4 1166613277
noncomputable def c3555tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc03330cccc0f330c0cc0c330000c3303000cc3c330
noncomputable def c3555tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30cf0c30330cccc33030ccc030f00c00c30c30c
noncomputable def c3555tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c3555tlll c3555tllr
noncomputable def c3555tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c400f1c03c40cf1cf330fccccc330f0ccfc333fccc
noncomputable def c3555tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ccd30337c0cd03334fcf1f33c43cf1cf3c7fcf1
noncomputable def c3555tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c3555tlrl c3555tlrr
noncomputable def c3555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c3555tll c3555tlr
noncomputable def c3555trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cbc032003cb00f23f337fccdf33343ccdcf334c032
noncomputable def c3555trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f2f33c8c3f2f0fcb0cf20c3cb30f2033c8ccf2
noncomputable def c3555trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c3555trll c3555trlr
noncomputable def c3555trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330e30c3bc30e0cc3bc00e3cfcbf3f230038300e
noncomputable def c3555trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3f03cf0cf3333cf00f3fcc3b0033300ccc0f3
noncomputable def c3555trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c3555trrl c3555trrr
noncomputable def c3555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c3555trl c3555trr
noncomputable def c3555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c3555tl c3555tr
noncomputable def c3555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3555t⟩
theorem c3555tlll_closed : every (GhostNGram.checkLocal c3555M c3555S 2) c3555tlll.values = true := by
  decide +kernel
theorem c3555tllr_closed : every (GhostNGram.checkLocal c3555M c3555S 2) c3555tllr.values = true := by
  decide +kernel
theorem c3555tll_closed : every (GhostNGram.checkLocal c3555M c3555S 2) c3555tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c3555tlll c3555tllr (by decide +kernel) c3555tlll_closed c3555tllr_closed
theorem c3555tlrl_closed : every (GhostNGram.checkLocal c3555M c3555S 2) c3555tlrl.values = true := by
  decide +kernel
theorem c3555tlrr_closed : every (GhostNGram.checkLocal c3555M c3555S 2) c3555tlrr.values = true := by
  decide +kernel
theorem c3555tlr_closed : every (GhostNGram.checkLocal c3555M c3555S 2) c3555tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c3555tlrl c3555tlrr (by decide +kernel) c3555tlrl_closed c3555tlrr_closed
theorem c3555tl_closed : every (GhostNGram.checkLocal c3555M c3555S 2) c3555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c3555tll c3555tlr (by decide +kernel) c3555tll_closed c3555tlr_closed
theorem c3555trll_closed : every (GhostNGram.checkLocal c3555M c3555S 2) c3555trll.values = true := by
  decide +kernel
theorem c3555trlr_closed : every (GhostNGram.checkLocal c3555M c3555S 2) c3555trlr.values = true := by
  decide +kernel
theorem c3555trl_closed : every (GhostNGram.checkLocal c3555M c3555S 2) c3555trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c3555trll c3555trlr (by decide +kernel) c3555trll_closed c3555trlr_closed
theorem c3555trrl_closed : every (GhostNGram.checkLocal c3555M c3555S 2) c3555trrl.values = true := by
  decide +kernel
theorem c3555trrr_closed : every (GhostNGram.checkLocal c3555M c3555S 2) c3555trrr.values = true := by
  decide +kernel
theorem c3555trr_closed : every (GhostNGram.checkLocal c3555M c3555S 2) c3555trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c3555trrl c3555trrr (by decide +kernel) c3555trrl_closed c3555trrr_closed
theorem c3555tr_closed : every (GhostNGram.checkLocal c3555M c3555S 2) c3555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c3555trl c3555trr (by decide +kernel) c3555trl_closed c3555trr_closed
theorem c3555t_closed : every (GhostNGram.checkLocal c3555M c3555S 2) c3555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c3555tl c3555tr (by decide +kernel) c3555tl_closed c3555tr_closed
noncomputable def c3555 : VerifiedNonhalting4 := ⟨c3555M,
  GhostNGram.check_neverHalts c3555M c3555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3555t_closed)⟩
noncomputable def c3556M : Machine 4 := unpackMachine4 1166621277
noncomputable def c3556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfcf2303b03203370cd33c80f13cc7f310cc403030c3c0cccc70f1
noncomputable def c3556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3556t⟩
theorem c3556t_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556t.values = true := by
  decide +kernel
noncomputable def c3556 : VerifiedNonhalting4 := ⟨c3556M,
  GhostNGram.check_neverHalts c3556M c3556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3556t_closed)⟩
noncomputable def c3557M : Machine 4 := unpackMachine4 1166709277
noncomputable def c3557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fdc0c80f1c3c40fdf030ccc00c0c303033ccc
noncomputable def c3557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0cfff2c038c0e0fcb3f2c3c8cf2f3c8ff2
noncomputable def c3557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3557tl c3557tr
noncomputable def c3557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3557t⟩
theorem c3557tl_closed : every (GhostNGram.checkLocal c3557M c3557S 1) c3557tl.values = true := by
  decide +kernel
theorem c3557tr_closed : every (GhostNGram.checkLocal c3557M c3557S 1) c3557tr.values = true := by
  decide +kernel
theorem c3557t_closed : every (GhostNGram.checkLocal c3557M c3557S 1) c3557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3557tl c3557tr (by decide +kernel) c3557tl_closed c3557tr_closed
noncomputable def c3557 : VerifiedNonhalting4 := ⟨c3557M,
  GhostNGram.check_neverHalts c3557M c3557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3557t_closed)⟩
noncomputable def c3558M : Machine 4 := unpackMachine4 1166565337
noncomputable def c3558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccf2303bc0c00c000c30300f1
noncomputable def c3558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3558t⟩
theorem c3558t_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558t.values = true := by
  decide +kernel
noncomputable def c3558 : VerifiedNonhalting4 := ⟨c3558M,
  GhostNGram.check_neverHalts c3558M c3558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3558t_closed)⟩
noncomputable def c3559M : Machine 4 := unpackMachine4 1166613357
noncomputable def c3559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3103c7ccc0c33f0cff33ff00033f3000c3c30f3c3c0c
noncomputable def c3559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3cfcf0333038f0eccccf3233c8fcd3c34ccd30c8ff2
noncomputable def c3559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c3559tl c3559tr
noncomputable def c3559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3559t⟩
theorem c3559tl_closed : every (GhostNGram.checkLocal c3559M c3559S 1) c3559tl.values = true := by
  decide +kernel
theorem c3559tr_closed : every (GhostNGram.checkLocal c3559M c3559S 1) c3559tr.values = true := by
  decide +kernel
theorem c3559t_closed : every (GhostNGram.checkLocal c3559M c3559S 1) c3559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c3559tl c3559tr (by decide +kernel) c3559tl_closed c3559tr_closed
noncomputable def c3559 : VerifiedNonhalting4 := ⟨c3559M,
  GhostNGram.check_neverHalts c3559M c3559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3559t_closed)⟩
noncomputable def c3560M : Machine 4 := unpackMachine4 1166693357
noncomputable def c3560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303330f4cf2303833100c3c0c03300f1
noncomputable def c3560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3560t⟩
theorem c3560t_closed : every (GhostNGram.checkLocal c3560M c3560S 1) c3560t.values = true := by
  decide +kernel
noncomputable def c3560 : VerifiedNonhalting4 := ⟨c3560M,
  GhostNGram.check_neverHalts c3560M c3560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3560t_closed)⟩
noncomputable def c3561M : Machine 4 := unpackMachine4 8846565397
noncomputable def c3561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f3038033c0cc0f103c8c0c00c000cf030cf2
noncomputable def c3561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3561t⟩
theorem c3561t_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561t.values = true := by
  decide +kernel
noncomputable def c3561 : VerifiedNonhalting4 := ⟨c3561M,
  GhostNGram.check_neverHalts c3561M c3561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3561t_closed)⟩
noncomputable def c3562M : Machine 4 := unpackMachine4 1166613437
noncomputable def c3562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1f3f3ffc3cf3c3c0cf3f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c3562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0ccc0e3c3b3333fc8cf2f3c8fcdf3343cdff37ff2
noncomputable def c3562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3562tl c3562tr
noncomputable def c3562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3562t⟩
theorem c3562tl_closed : every (GhostNGram.checkLocal c3562M c3562S 1) c3562tl.values = true := by
  decide +kernel
theorem c3562tr_closed : every (GhostNGram.checkLocal c3562M c3562S 1) c3562tr.values = true := by
  decide +kernel
theorem c3562t_closed : every (GhostNGram.checkLocal c3562M c3562S 1) c3562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3562tl c3562tr (by decide +kernel) c3562tl_closed c3562tr_closed
noncomputable def c3562 : VerifiedNonhalting4 := ⟨c3562M,
  GhostNGram.check_neverHalts c3562M c3562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3562t_closed)⟩
noncomputable def c3563M : Machine 4 := unpackMachine4 1166693437
noncomputable def c3563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f3c8c0ef3f40f133f4cf23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c3563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3563t⟩
theorem c3563t_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563t.values = true := by
  decide +kernel
noncomputable def c3563 : VerifiedNonhalting4 := ⟨c3563M,
  GhostNGram.check_neverHalts c3563M c3563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3563t_closed)⟩
noncomputable def c3564M : Machine 4 := unpackMachine4 1166613457
noncomputable def c3564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1fcf3c3103c433c00c3c30f0f0f3c
noncomputable def c3564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0ef038cf23337ccdf0cbcf2
noncomputable def c3564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3564tl c3564tr
noncomputable def c3564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3564t⟩
theorem c3564tl_closed : every (GhostNGram.checkLocal c3564M c3564S 1) c3564tl.values = true := by
  decide +kernel
theorem c3564tr_closed : every (GhostNGram.checkLocal c3564M c3564S 1) c3564tr.values = true := by
  decide +kernel
theorem c3564t_closed : every (GhostNGram.checkLocal c3564M c3564S 1) c3564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3564tl c3564tr (by decide +kernel) c3564tl_closed c3564tr_closed
noncomputable def c3564 : VerifiedNonhalting4 := ⟨c3564M,
  GhostNGram.check_neverHalts c3564M c3564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3564t_closed)⟩
noncomputable def c3565M : Machine 4 := unpackMachine4 1166621457
noncomputable def c3565tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe651c54000323471500011a38a0400000032810000ca38a04b7c8074715016718c6340059b9918d00166c8c634005b8000ca400000000603253800018001674732340b7c8000281
noncomputable def c3565tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2c6349ba0154000120c002b9949ba000a00014380028009baa000ac8d26e8002d1cca5d016e3a39994002b231a4dbe4a000e874002b991a4d000b18c6936f928000382
noncomputable def c3565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73615125) c3565tl c3565tr
noncomputable def c3565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x118d191a399400e918c5918b9911d1d47300018000), (unpackWindows 5 3 5 0x16f9016f7c940028000), c3565t⟩
theorem c3565tl_closed : every (GhostNGram.checkLocal c3565M c3565S 2) c3565tl.values = true := by
  decide +kernel
theorem c3565tr_closed : every (GhostNGram.checkLocal c3565M c3565S 2) c3565tr.values = true := by
  decide +kernel
theorem c3565t_closed : every (GhostNGram.checkLocal c3565M c3565S 2) c3565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73615125) c3565tl c3565tr (by decide +kernel) c3565tl_closed c3565tr_closed
noncomputable def c3565 : VerifiedNonhalting4 := ⟨c3565M,
  GhostNGram.check_neverHalts c3565M c3565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3565t_closed)⟩
noncomputable def c3566M : Machine 4 := unpackMachine4 1166629457
noncomputable def c3566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8cf2f034ccdf337cfcf0c7c3c00c3c3033f00f1
noncomputable def c3566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccf0efc3b033303bc0e0fc8ff2ffc830e
noncomputable def c3566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3566tl c3566tr
noncomputable def c3566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3566t⟩
theorem c3566tl_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566tl.values = true := by
  decide +kernel
theorem c3566tr_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566tr.values = true := by
  decide +kernel
theorem c3566t_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3566tl c3566tr (by decide +kernel) c3566tl_closed c3566tr_closed
noncomputable def c3566 : VerifiedNonhalting4 := ⟨c3566M,
  GhostNGram.check_neverHalts c3566M c3566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3566t_closed)⟩
noncomputable def c3567M : Machine 4 := unpackMachine4 1166693457
noncomputable def c3567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f3c8c0ef0c8cfdf3f4cf2f0c4ffcfff3c3c00c3c300ff00f1
noncomputable def c3567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3567t⟩
theorem c3567t_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567t.values = true := by
  decide +kernel
noncomputable def c3567 : VerifiedNonhalting4 := ⟨c3567M,
  GhostNGram.check_neverHalts c3567M c3567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3567t_closed)⟩
noncomputable def c3568M : Machine 4 := unpackMachine4 1166613477
noncomputable def c3568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b03333cbccdf0cbcf203c4f3cfcf3c3c00c3c300cf0ccd
noncomputable def c3568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3568t⟩
theorem c3568t_closed : every (GhostNGram.checkLocal c3568M c3568S 1) c3568t.values = true := by
  decide +kernel
noncomputable def c3568 : VerifiedNonhalting4 := ⟨c3568M,
  GhostNGram.check_neverHalts c3568M c3568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3568t_closed)⟩
noncomputable def c3569M : Machine 4 := unpackMachine4 1166621477
noncomputable def c3569tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3234715000118d1c54000468e2810000000ca04000328e28100014651c54059d1918d00166c8c634005b8000ca400000000602f93800018001663a32340059c6318d0
noncomputable def c3569tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb18d26e80550000483000a0026ea8002d1949ba000ac8d26e805b80746652df20000e08002c631a4d000b4646934002b231a4d000a3a32974002800050e
noncomputable def c3569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789334473245) c3569tl c3569tr
noncomputable def c3569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x231a3234a32801d2318b231a3223a300018000), (unpackWindows 4 3 5 0x2df202dc0028000), c3569t⟩
theorem c3569tl_closed : every (GhostNGram.checkLocal c3569M c3569S 2) c3569tl.values = true := by
  decide +kernel
theorem c3569tr_closed : every (GhostNGram.checkLocal c3569M c3569S 2) c3569tr.values = true := by
  decide +kernel
theorem c3569t_closed : every (GhostNGram.checkLocal c3569M c3569S 2) c3569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789334473245) c3569tl c3569tr (by decide +kernel) c3569tl_closed c3569tr_closed
noncomputable def c3569 : VerifiedNonhalting4 := ⟨c3569M,
  GhostNGram.check_neverHalts c3569M c3569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3569t_closed)⟩
noncomputable def c3570M : Machine 4 := unpackMachine4 1166629477
noncomputable def c3570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c8ccdf337c3233f3cfc00c3c30f0f00f1
noncomputable def c3570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cff0ec0cc0f3f03830e3fcbff23038f0e
noncomputable def c3570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3570tl c3570tr
noncomputable def c3570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3570t⟩
theorem c3570tl_closed : every (GhostNGram.checkLocal c3570M c3570S 1) c3570tl.values = true := by
  decide +kernel
theorem c3570tr_closed : every (GhostNGram.checkLocal c3570M c3570S 1) c3570tr.values = true := by
  decide +kernel
theorem c3570t_closed : every (GhostNGram.checkLocal c3570M c3570S 1) c3570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3570tl c3570tr (by decide +kernel) c3570tl_closed c3570tr_closed
noncomputable def c3570 : VerifiedNonhalting4 := ⟨c3570M,
  GhostNGram.check_neverHalts c3570M c3570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3570t_closed)⟩
noncomputable def c3571M : Machine 4 := unpackMachine4 6286565537
noncomputable def c3571tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x280157cc8a140abeea328502afba846500abeea231402afba8cc500abeea0a8502afba801500abeea10ad8000a9c52b60002a7000002af6940000000060000055ed18001660002a70b1402afba8
noncomputable def c3571tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5455f7ca98a3357de28728cd5f78a1466357de286318d5f78a1cc6357de284a8cd5f78a1016357de2840003da3281000b57de2850a500157ec8a140055fb328500157ec0000000ca04b18d5f78a1
noncomputable def c3571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722896771052) c3571tll c3571tlr
noncomputable def c3571trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x119882af45e8c620abd17b31882af45e01620abd17b2850007daa4294001f6a8b1882af45e2a14001f6a8002d5ed40e000a001e68919455f7ca98c5157df2a731455f7ca9000a000103a2850007daa
noncomputable def c3571trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca14000155d0a500005572a1400554ff314001553f465000554fe28500005572c5000554fd4a5000038301500abd4dc05400003838a320abd17b28c82af45e42940000e0e314001553f
noncomputable def c3571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724912763998) c3571trl c3571trr
noncomputable def c3571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761373097129) c3571tl c3571tr
noncomputable def c3571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2a0abeaf68000), (unpackWindows 19 3 5 0x1946628c9519466398c631896310162852b285450a2a148ca331446282c5002a00028000), c3571t⟩
theorem c3571tll_closed : every (GhostNGram.checkLocal c3571M c3571S 2) c3571tll.values = true := by
  decide +kernel
theorem c3571tlr_closed : every (GhostNGram.checkLocal c3571M c3571S 2) c3571tlr.values = true := by
  decide +kernel
theorem c3571tl_closed : every (GhostNGram.checkLocal c3571M c3571S 2) c3571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722896771052) c3571tll c3571tlr (by decide +kernel) c3571tll_closed c3571tlr_closed
theorem c3571trl_closed : every (GhostNGram.checkLocal c3571M c3571S 2) c3571trl.values = true := by
  decide +kernel
theorem c3571trr_closed : every (GhostNGram.checkLocal c3571M c3571S 2) c3571trr.values = true := by
  decide +kernel
theorem c3571tr_closed : every (GhostNGram.checkLocal c3571M c3571S 2) c3571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724912763998) c3571trl c3571trr (by decide +kernel) c3571trl_closed c3571trr_closed
theorem c3571t_closed : every (GhostNGram.checkLocal c3571M c3571S 2) c3571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761373097129) c3571tl c3571tr (by decide +kernel) c3571tl_closed c3571tr_closed
noncomputable def c3571 : VerifiedNonhalting4 := ⟨c3571M,
  GhostNGram.check_neverHalts c3571M c3571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3571t_closed)⟩
noncomputable def c3572M : Machine 4 := unpackMachine4 10126565537
noncomputable def c3572tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fffc0fff0fffcfcff033fc3cff00ffcfc3f030fc3c3f0f03c000c00ff0fc0f003fc
noncomputable def c3572tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3ccfcf300cc33ce0ff38c0cf3ffc8f0f23cfc80ff10fcc400f10c3c8300e
noncomputable def c3572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c3572tl c3572tr
noncomputable def c3572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3572t⟩
theorem c3572tl_closed : every (GhostNGram.checkLocal c3572M c3572S 2) c3572tl.values = true := by
  decide +kernel
theorem c3572tr_closed : every (GhostNGram.checkLocal c3572M c3572S 2) c3572tr.values = true := by
  decide +kernel
theorem c3572t_closed : every (GhostNGram.checkLocal c3572M c3572S 2) c3572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c3572tl c3572tr (by decide +kernel) c3572tl_closed c3572tr_closed
noncomputable def c3572 : VerifiedNonhalting4 := ⟨c3572M,
  GhostNGram.check_neverHalts c3572M c3572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3572t_closed)⟩
noncomputable def c3573M : Machine 4 := unpackMachine4 12686565537
noncomputable def c3573tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f3c3c00c03f030f0f3c
noncomputable def c3573tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc80f233c80f10ff0ffcfff03f1
noncomputable def c3573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c3573tll c3573tlr
noncomputable def c3573trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf03330ccfce3c380ce3338033
noncomputable def c3573trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33f00fc3cf3f3003c30f
noncomputable def c3573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c3573trl c3573trr
noncomputable def c3573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3573tl c3573tr
noncomputable def c3573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3573t⟩
theorem c3573tll_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573tll.values = true := by
  decide +kernel
theorem c3573tlr_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573tlr.values = true := by
  decide +kernel
theorem c3573tl_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c3573tll c3573tlr (by decide +kernel) c3573tll_closed c3573tlr_closed
theorem c3573trl_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573trl.values = true := by
  decide +kernel
theorem c3573trr_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573trr.values = true := by
  decide +kernel
theorem c3573tr_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c3573trl c3573trr (by decide +kernel) c3573trl_closed c3573trr_closed
theorem c3573t_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3573tl c3573tr (by decide +kernel) c3573tl_closed c3573tr_closed
noncomputable def c3573 : VerifiedNonhalting4 := ⟨c3573M,
  GhostNGram.check_neverHalts c3573M c3573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3573t_closed)⟩
noncomputable def c3574M : Machine 4 := unpackMachine4 19086565537
noncomputable def c3574tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x42d6001ecb96bb0007b56000a0001038002cded40e000a001e28800280137c40000000ca04000026f694000000006000004ded180016200026700003da3281
noncomputable def c3574tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa8580135bf42d6000173d76b0000a9fb5ac0002a7c054026f5b75daa0000e0ed6a8000383b5ac001ed5805400003835ad60000e0d6bb0000a9f
noncomputable def c3574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1609270590294) c3574tl c3574tr
noncomputable def c3574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2609be6f68000), (unpackWindows 8 3 5 0xb5acbb596bb216b2a1602a00028000), c3574t⟩
theorem c3574tl_closed : every (GhostNGram.checkLocal c3574M c3574S 2) c3574tl.values = true := by
  decide +kernel
theorem c3574tr_closed : every (GhostNGram.checkLocal c3574M c3574S 2) c3574tr.values = true := by
  decide +kernel
theorem c3574t_closed : every (GhostNGram.checkLocal c3574M c3574S 2) c3574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1609270590294) c3574tl c3574tr (by decide +kernel) c3574tl_closed c3574tr_closed
noncomputable def c3574 : VerifiedNonhalting4 := ⟨c3574M,
  GhostNGram.check_neverHalts c3574M c3574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3574t_closed)⟩
noncomputable def c3575M : Machine 4 := unpackMachine4 22926565537
noncomputable def c3575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f13fc4cf1fff00f1f3c7cfc0ff3c3c00c03f033f0ffc
noncomputable def c3575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffff3b033c0fcccef338c0e33cbcf2f038fce
noncomputable def c3575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3575tl c3575tr
noncomputable def c3575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3575t⟩
theorem c3575tl_closed : every (GhostNGram.checkLocal c3575M c3575S 1) c3575tl.values = true := by
  decide +kernel
theorem c3575tr_closed : every (GhostNGram.checkLocal c3575M c3575S 1) c3575tr.values = true := by
  decide +kernel
theorem c3575t_closed : every (GhostNGram.checkLocal c3575M c3575S 1) c3575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3575tl c3575tr (by decide +kernel) c3575tl_closed c3575tr_closed
noncomputable def c3575 : VerifiedNonhalting4 := ⟨c3575M,
  GhostNGram.check_neverHalts c3575M c3575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3575t_closed)⟩
noncomputable def c3576M : Machine 4 := unpackMachine4 24206565537
noncomputable def c3576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c3576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0cf03fc3fccce33c8ff23038fce
noncomputable def c3576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3576tl c3576tr
noncomputable def c3576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3576t⟩
theorem c3576tl_closed : every (GhostNGram.checkLocal c3576M c3576S 1) c3576tl.values = true := by
  decide +kernel
theorem c3576tr_closed : every (GhostNGram.checkLocal c3576M c3576S 1) c3576tr.values = true := by
  decide +kernel
theorem c3576t_closed : every (GhostNGram.checkLocal c3576M c3576S 1) c3576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3576tl c3576tr (by decide +kernel) c3576tl_closed c3576tr_closed
noncomputable def c3576 : VerifiedNonhalting4 := ⟨c3576M,
  GhostNGram.check_neverHalts c3576M c3576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3576t_closed)⟩
noncomputable def c3577M : Machine 4 := unpackMachine4 25486565537
noncomputable def c3577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f230380f10fc4cf233f03fc00c03f0f0f0ffc
noncomputable def c3577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff33cc3f30f38fcec0ccff3
noncomputable def c3577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3577tl c3577tr
noncomputable def c3577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3577t⟩
theorem c3577tl_closed : every (GhostNGram.checkLocal c3577M c3577S 1) c3577tl.values = true := by
  decide +kernel
theorem c3577tr_closed : every (GhostNGram.checkLocal c3577M c3577S 1) c3577tr.values = true := by
  decide +kernel
theorem c3577t_closed : every (GhostNGram.checkLocal c3577M c3577S 1) c3577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3577tl c3577tr (by decide +kernel) c3577tl_closed c3577tr_closed
noncomputable def c3577 : VerifiedNonhalting4 := ⟨c3577M,
  GhostNGram.check_neverHalts c3577M c3577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3577t_closed)⟩
noncomputable def c3578M : Machine 4 := unpackMachine4 1166613557
noncomputable def c3578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3337ffc03c7f3c00c3c3c0cf3cfc
noncomputable def c3578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3ccf0e33c8ff2303b033
noncomputable def c3578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3578tl c3578tr
noncomputable def c3578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3578t⟩
theorem c3578tl_closed : every (GhostNGram.checkLocal c3578M c3578S 1) c3578tl.values = true := by
  decide +kernel
theorem c3578tr_closed : every (GhostNGram.checkLocal c3578M c3578S 1) c3578tr.values = true := by
  decide +kernel
theorem c3578t_closed : every (GhostNGram.checkLocal c3578M c3578S 1) c3578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3578tl c3578tr (by decide +kernel) c3578tl_closed c3578tr_closed
noncomputable def c3578 : VerifiedNonhalting4 := ⟨c3578M,
  GhostNGram.check_neverHalts c3578M c3578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3578t_closed)⟩
noncomputable def c3579M : Machine 4 := unpackMachine4 8846565597
noncomputable def c3579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133cbcfc3ff3ffc0cf3f3c00c0330f0f0cfc
noncomputable def c3579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3f0f3cfccccfc0cf3333fc8c0e3c380f3
noncomputable def c3579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3579tl c3579tr
noncomputable def c3579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3579t⟩
theorem c3579tl_closed : every (GhostNGram.checkLocal c3579M c3579S 1) c3579tl.values = true := by
  decide +kernel
theorem c3579tr_closed : every (GhostNGram.checkLocal c3579M c3579S 1) c3579tr.values = true := by
  decide +kernel
theorem c3579t_closed : every (GhostNGram.checkLocal c3579M c3579S 1) c3579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3579tl c3579tr (by decide +kernel) c3579tl_closed c3579tr_closed
noncomputable def c3579 : VerifiedNonhalting4 := ⟨c3579M,
  GhostNGram.check_neverHalts c3579M c3579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3579t_closed)⟩
noncomputable def c3580M : Machine 4 := unpackMachine4 1166773337
noncomputable def c3580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccf230380f100c000c3033c0d
noncomputable def c3580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3580t⟩
theorem c3580t_closed : every (GhostNGram.checkLocal c3580M c3580S 1) c3580t.values = true := by
  decide +kernel
noncomputable def c3580 : VerifiedNonhalting4 := ⟨c3580M,
  GhostNGram.check_neverHalts c3580M c3580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3580t_closed)⟩
noncomputable def c3581M : Machine 4 := unpackMachine4 1166773357
noncomputable def c3581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccf2303800d00c0c0c03c7c0d
noncomputable def c3581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3581t⟩
theorem c3581t_closed : every (GhostNGram.checkLocal c3581M c3581S 1) c3581t.values = true := by
  decide +kernel
noncomputable def c3581 : VerifiedNonhalting4 := ⟨c3581M,
  GhostNGram.check_neverHalts c3581M c3581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3581t_closed)⟩
noncomputable def c3582M : Machine 4 := unpackMachine4 1166773437
noncomputable def c3582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1f03433cffc0c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c3582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3cfcf0333038f0ecccffcd33c83cd3337ccd3f34ff2
noncomputable def c3582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3582tl c3582tr
noncomputable def c3582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3582t⟩
theorem c3582tl_closed : every (GhostNGram.checkLocal c3582M c3582S 1) c3582tl.values = true := by
  decide +kernel
theorem c3582tr_closed : every (GhostNGram.checkLocal c3582M c3582S 1) c3582tr.values = true := by
  decide +kernel
theorem c3582t_closed : every (GhostNGram.checkLocal c3582M c3582S 1) c3582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3582tl c3582tr (by decide +kernel) c3582tl_closed c3582tr_closed
noncomputable def c3582 : VerifiedNonhalting4 := ⟨c3582M,
  GhostNGram.check_neverHalts c3582M c3582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3582t_closed)⟩
noncomputable def c3583M : Machine 4 := unpackMachine4 1166773557
noncomputable def c3583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf033ccccc0e33c8ff23c380cdf037f0d3cf00300cc0c3c03c7ccd
noncomputable def c3583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3583t⟩
theorem c3583t_closed : every (GhostNGram.checkLocal c3583M c3583S 1) c3583t.values = true := by
  decide +kernel
noncomputable def c3583 : VerifiedNonhalting4 := ⟨c3583M,
  GhostNGram.check_neverHalts c3583M c3583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3583t_closed)⟩
noncomputable def c3584M : Machine 4 := unpackMachine4 15246797217
noncomputable def c3584tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c3584tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340cd3334f0d03c4c0df037f0d
noncomputable def c3584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c3584tll c3584tlr
noncomputable def c3584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cff3f3cccf0f300ff0333038f0e33c8fcdff340f23fc8333
noncomputable def c3584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3584tl c3584tr
noncomputable def c3584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3584t⟩
theorem c3584tll_closed : every (GhostNGram.checkLocal c3584M c3584S 1) c3584tll.values = true := by
  decide +kernel
theorem c3584tlr_closed : every (GhostNGram.checkLocal c3584M c3584S 1) c3584tlr.values = true := by
  decide +kernel
theorem c3584tl_closed : every (GhostNGram.checkLocal c3584M c3584S 1) c3584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c3584tll c3584tlr (by decide +kernel) c3584tll_closed c3584tlr_closed
theorem c3584tr_closed : every (GhostNGram.checkLocal c3584M c3584S 1) c3584tr.values = true := by
  decide +kernel
theorem c3584t_closed : every (GhostNGram.checkLocal c3584M c3584S 1) c3584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3584tl c3584tr (by decide +kernel) c3584tl_closed c3584tr_closed
noncomputable def c3584 : VerifiedNonhalting4 := ⟨c3584M,
  GhostNGram.check_neverHalts c3584M c3584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3584t_closed)⟩
noncomputable def c3585M : Machine 4 := unpackMachine4 1166853337
noncomputable def c3585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3dfcf4fcc00c030c33300f1
noncomputable def c3585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3ccf0e33c8ff2303b033
noncomputable def c3585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3585tl c3585tr
noncomputable def c3585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3585t⟩
theorem c3585tl_closed : every (GhostNGram.checkLocal c3585M c3585S 1) c3585tl.values = true := by
  decide +kernel
theorem c3585tr_closed : every (GhostNGram.checkLocal c3585M c3585S 1) c3585tr.values = true := by
  decide +kernel
theorem c3585t_closed : every (GhostNGram.checkLocal c3585M c3585S 1) c3585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3585tl c3585tr (by decide +kernel) c3585tl_closed c3585tr_closed
noncomputable def c3585 : VerifiedNonhalting4 := ⟨c3585M,
  GhostNGram.check_neverHalts c3585M c3585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3585t_closed)⟩
noncomputable def c3586M : Machine 4 := unpackMachine4 1166853437
noncomputable def c3586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfcf2303bcfdf0f4cfd33cbffc0ff0ffc33f0030f0c3c3cf3f00f1
noncomputable def c3586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3586t⟩
theorem c3586t_closed : every (GhostNGram.checkLocal c3586M c3586S 1) c3586t.values = true := by
  decide +kernel
noncomputable def c3586 : VerifiedNonhalting4 := ⟨c3586M,
  GhostNGram.check_neverHalts c3586M c3586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3586t_closed)⟩
noncomputable def c3587M : Machine 4 := unpackMachine4 8847045277
noncomputable def c3587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c4cf1f3c7c0c00c303030300f1
noncomputable def c3587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0ccc33003c0cef3c8c0ef03b0ce
noncomputable def c3587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3587tl c3587tr
noncomputable def c3587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3587t⟩
theorem c3587tl_closed : every (GhostNGram.checkLocal c3587M c3587S 1) c3587tl.values = true := by
  decide +kernel
theorem c3587tr_closed : every (GhostNGram.checkLocal c3587M c3587S 1) c3587tr.values = true := by
  decide +kernel
theorem c3587t_closed : every (GhostNGram.checkLocal c3587M c3587S 1) c3587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3587tl c3587tr (by decide +kernel) c3587tl_closed c3587tr_closed
noncomputable def c3587 : VerifiedNonhalting4 := ⟨c3587M,
  GhostNGram.check_neverHalts c3587M c3587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3587t_closed)⟩
noncomputable def c3588M : Machine 4 := unpackMachine4 8847045337
noncomputable def c3588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc0ec0cc0f100c000c3030cf2
noncomputable def c3588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3588t⟩
theorem c3588t_closed : every (GhostNGram.checkLocal c3588M c3588S 1) c3588t.values = true := by
  decide +kernel
noncomputable def c3588 : VerifiedNonhalting4 := ⟨c3588M,
  GhostNGram.check_neverHalts c3588M c3588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3588t_closed)⟩
noncomputable def c3589M : Machine 4 := unpackMachine4 8847045377
noncomputable def c3589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303f033033803330cc00e03c8cf203c40300030c0c00c8c0e
noncomputable def c3589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3589t⟩
theorem c3589t_closed : every (GhostNGram.checkLocal c3589M c3589S 1) c3589t.values = true := by
  decide +kernel
noncomputable def c3589 : VerifiedNonhalting4 := ⟨c3589M,
  GhostNGram.check_neverHalts c3589M c3589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3589t_closed)⟩
noncomputable def c3590M : Machine 4 := unpackMachine4 8847045397
noncomputable def c3590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f033003ccf200c0c0c03c4c0e
noncomputable def c3590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3590t⟩
theorem c3590t_closed : every (GhostNGram.checkLocal c3590M c3590S 1) c3590t.values = true := by
  decide +kernel
noncomputable def c3590 : VerifiedNonhalting4 := ⟨c3590M,
  GhostNGram.check_neverHalts c3590M c3590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3590t_closed)⟩
noncomputable def c3591M : Machine 4 := unpackMachine4 8847045577
noncomputable def c3591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f033b033003ccf200c0c3c03c4c0e
noncomputable def c3591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3591t⟩
theorem c3591t_closed : every (GhostNGram.checkLocal c3591M c3591S 1) c3591t.values = true := by
  decide +kernel
noncomputable def c3591 : VerifiedNonhalting4 := ⟨c3591M,
  GhostNGram.check_neverHalts c3591M c3591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3591t_closed)⟩
noncomputable def c3592M : Machine 4 := unpackMachine4 8847045597
noncomputable def c3592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33ff0f033f0f3c0cf333f03cc0e33c8ff23cf00300cc0c3c03c4f0e
noncomputable def c3592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3592t⟩
theorem c3592t_closed : every (GhostNGram.checkLocal c3592M c3592S 1) c3592t.values = true := by
  decide +kernel
noncomputable def c3592 : VerifiedNonhalting4 := ⟨c3592M,
  GhostNGram.check_neverHalts c3592M c3592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3592t_closed)⟩
noncomputable def c3593M : Machine 4 := unpackMachine4 15247117217
noncomputable def c3593tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf34fff0003c4f0cd0cfc0f3f0000c3f0303c3c03ff0
noncomputable def c3593tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcf03f0ccfc0f3f0c038c0330ff3430f2033c80f33
noncomputable def c3593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c3593tl c3593tr
noncomputable def c3593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c3593t⟩
theorem c3593tl_closed : every (GhostNGram.checkLocal c3593M c3593S 2) c3593tl.values = true := by
  decide +kernel
theorem c3593tr_closed : every (GhostNGram.checkLocal c3593M c3593S 2) c3593tr.values = true := by
  decide +kernel
theorem c3593t_closed : every (GhostNGram.checkLocal c3593M c3593S 2) c3593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c3593tl c3593tr (by decide +kernel) c3593tl_closed c3593tr_closed
noncomputable def c3593 : VerifiedNonhalting4 := ⟨c3593M,
  GhostNGram.check_neverHalts c3593M c3593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3593t_closed)⟩
noncomputable def c3594M : Machine 4 := unpackMachine4 21647045337
noncomputable def c3594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3038cf23fc8fcc00c030c33300f1
noncomputable def c3594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ff3f3c0cf333c3cfc3f
noncomputable def c3594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3594tl c3594tr
noncomputable def c3594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3594t⟩
theorem c3594tl_closed : every (GhostNGram.checkLocal c3594M c3594S 1) c3594tl.values = true := by
  decide +kernel
theorem c3594tr_closed : every (GhostNGram.checkLocal c3594M c3594S 1) c3594tr.values = true := by
  decide +kernel
theorem c3594t_closed : every (GhostNGram.checkLocal c3594M c3594S 1) c3594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3594tl c3594tr (by decide +kernel) c3594tl_closed c3594tr_closed
noncomputable def c3594 : VerifiedNonhalting4 := ⟨c3594M,
  GhostNGram.check_neverHalts c3594M c3594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3594t_closed)⟩
noncomputable def c3595M : Machine 4 := unpackMachine4 1167365237
noncomputable def c3595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccf230383cc00c000c03300f1
noncomputable def c3595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3595t⟩
theorem c3595t_closed : every (GhostNGram.checkLocal c3595M c3595S 1) c3595t.values = true := by
  decide +kernel
noncomputable def c3595 : VerifiedNonhalting4 := ⟨c3595M,
  GhostNGram.check_neverHalts c3595M c3595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3595t_closed)⟩
noncomputable def c3596M : Machine 4 := unpackMachine4 1167373257
noncomputable def c3596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b0330334c3233c803103c40cc00c000c0f3000d
noncomputable def c3596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3596t⟩
theorem c3596t_closed : every (GhostNGram.checkLocal c3596M c3596S 1) c3596t.values = true := by
  decide +kernel
noncomputable def c3596 : VerifiedNonhalting4 := ⟨c3596M,
  GhostNGram.check_neverHalts c3596M c3596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3596t_closed)⟩
noncomputable def c3597M : Machine 4 := unpackMachine4 1167381257
noncomputable def c3597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc0cd30c8cf200c40f100c00cc0f3000d
noncomputable def c3597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3597t⟩
theorem c3597t_closed : every (GhostNGram.checkLocal c3597M c3597S 1) c3597t.values = true := by
  decide +kernel
noncomputable def c3597 : VerifiedNonhalting4 := ⟨c3597M,
  GhostNGram.check_neverHalts c3597M c3597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3597t_closed)⟩
noncomputable def c3598M : Machine 4 := unpackMachine4 1167413257
noncomputable def c3598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0ccc0e3c3b33333c80cd0f343cc00c033003c4ff2
noncomputable def c3598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3598t⟩
theorem c3598t_closed : every (GhostNGram.checkLocal c3598M c3598S 1) c3598t.values = true := by
  decide +kernel
noncomputable def c3598 : VerifiedNonhalting4 := ⟨c3598M,
  GhostNGram.check_neverHalts c3598M c3598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3598t_closed)⟩
noncomputable def c3599M : Machine 4 := unpackMachine4 1167421257
noncomputable def c3599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccf230380f100c03cc0cc40cd
noncomputable def c3599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3599t⟩
theorem c3599t_closed : every (GhostNGram.checkLocal c3599M c3599S 1) c3599t.values = true := by
  decide +kernel
noncomputable def c3599 : VerifiedNonhalting4 := ⟨c3599M,
  GhostNGram.check_neverHalts c3599M c3599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3599t_closed)⟩
noncomputable def c3600M : Machine 4 := unpackMachine4 1167453257
noncomputable def c3600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c43cccf300cc00c0c3030330cc
noncomputable def c3600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccf2303b0fdc3c403d03f4c32
noncomputable def c3600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3600tl c3600tr
noncomputable def c3600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3600t⟩
theorem c3600tl_closed : every (GhostNGram.checkLocal c3600M c3600S 1) c3600tl.values = true := by
  decide +kernel
theorem c3600tr_closed : every (GhostNGram.checkLocal c3600M c3600S 1) c3600tr.values = true := by
  decide +kernel
theorem c3600t_closed : every (GhostNGram.checkLocal c3600M c3600S 1) c3600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3600tl c3600tr (by decide +kernel) c3600tl_closed c3600tr_closed
noncomputable def c3600 : VerifiedNonhalting4 := ⟨c3600M,
  GhostNGram.check_neverHalts c3600M c3600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3600t_closed)⟩
noncomputable def c3601M : Machine 4 := unpackMachine4 1167461257
noncomputable def c3601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7fcc30c7c310f333cc00c0cccf330fcc
noncomputable def c3601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333cbcf2303b0fdc0f4c3d03f7c32
noncomputable def c3601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3601tl c3601tr
noncomputable def c3601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3601t⟩
theorem c3601tl_closed : every (GhostNGram.checkLocal c3601M c3601S 1) c3601tl.values = true := by
  decide +kernel
theorem c3601tr_closed : every (GhostNGram.checkLocal c3601M c3601S 1) c3601tr.values = true := by
  decide +kernel
theorem c3601t_closed : every (GhostNGram.checkLocal c3601M c3601S 1) c3601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3601tl c3601tr (by decide +kernel) c3601tl_closed c3601tr_closed
noncomputable def c3601 : VerifiedNonhalting4 := ⟨c3601M,
  GhostNGram.check_neverHalts c3601M c3601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3601t_closed)⟩
noncomputable def c3602M : Machine 4 := unpackMachine4 1167469257
noncomputable def c3602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303333c8c0e03c40300f300fd
noncomputable def c3602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3602t⟩
theorem c3602t_closed : every (GhostNGram.checkLocal c3602M c3602S 1) c3602t.values = true := by
  decide +kernel
noncomputable def c3602 : VerifiedNonhalting4 := ⟨c3602M,
  GhostNGram.check_neverHalts c3602M c3602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3602t_closed)⟩
noncomputable def c3603M : Machine 4 := unpackMachine4 2447365277
noncomputable def c3603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0cec0cccf200c03cc03c4c0e
noncomputable def c3603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3603t⟩
theorem c3603t_closed : every (GhostNGram.checkLocal c3603M c3603S 1) c3603t.values = true := by
  decide +kernel
noncomputable def c3603 : VerifiedNonhalting4 := ⟨c3603M,
  GhostNGram.check_neverHalts c3603M c3603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3603t_closed)⟩
noncomputable def c3604M : Machine 4 := unpackMachine4 5007365277
noncomputable def c3604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc73cc3f330f000c00f00f33fcc
noncomputable def c3604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03cccef33b03330380ce00c8cf2f3cb0ce
noncomputable def c3604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3604tl c3604tr
noncomputable def c3604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3604t⟩
theorem c3604tl_closed : every (GhostNGram.checkLocal c3604M c3604S 1) c3604tl.values = true := by
  decide +kernel
theorem c3604tr_closed : every (GhostNGram.checkLocal c3604M c3604S 1) c3604tr.values = true := by
  decide +kernel
theorem c3604t_closed : every (GhostNGram.checkLocal c3604M c3604S 1) c3604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3604tl c3604tr (by decide +kernel) c3604tl_closed c3604tr_closed
noncomputable def c3604 : VerifiedNonhalting4 := ⟨c3604M,
  GhostNGram.check_neverHalts c3604M c3604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3604t_closed)⟩
noncomputable def c3605M : Machine 4 := unpackMachine4 6287365277
noncomputable def c3605tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cc00f3303cc30f30c3f0000c003f0c0fc3c3f0
noncomputable def c3605tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc43ff1cffc4cff1c03c40ff1c3fc7cff1
noncomputable def c3605tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3605tll c3605tlr
noncomputable def c3605trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3800cec033b30f2003cb00f20c3c8300e
noncomputable def c3605trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033f000f3033cc0333cf3bf3ce000cc000f
noncomputable def c3605tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c3605trl c3605trr
noncomputable def c3605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3605tl c3605tr
noncomputable def c3605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3605t⟩
theorem c3605tll_closed : every (GhostNGram.checkLocal c3605M c3605S 2) c3605tll.values = true := by
  decide +kernel
theorem c3605tlr_closed : every (GhostNGram.checkLocal c3605M c3605S 2) c3605tlr.values = true := by
  decide +kernel
theorem c3605tl_closed : every (GhostNGram.checkLocal c3605M c3605S 2) c3605tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3605tll c3605tlr (by decide +kernel) c3605tll_closed c3605tlr_closed
theorem c3605trl_closed : every (GhostNGram.checkLocal c3605M c3605S 2) c3605trl.values = true := by
  decide +kernel
theorem c3605trr_closed : every (GhostNGram.checkLocal c3605M c3605S 2) c3605trr.values = true := by
  decide +kernel
theorem c3605tr_closed : every (GhostNGram.checkLocal c3605M c3605S 2) c3605tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c3605trl c3605trr (by decide +kernel) c3605trl_closed c3605trr_closed
theorem c3605t_closed : every (GhostNGram.checkLocal c3605M c3605S 2) c3605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3605tl c3605tr (by decide +kernel) c3605tl_closed c3605tr_closed
noncomputable def c3605 : VerifiedNonhalting4 := ⟨c3605M,
  GhostNGram.check_neverHalts c3605M c3605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3605t_closed)⟩
noncomputable def c3606M : Machine 4 := unpackMachine4 8847365277
noncomputable def c3606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0cec0cccf200c03cc03c4c0e
noncomputable def c3606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3606t⟩
theorem c3606t_closed : every (GhostNGram.checkLocal c3606M c3606S 1) c3606t.values = true := by
  decide +kernel
noncomputable def c3606 : VerifiedNonhalting4 := ⟨c3606M,
  GhostNGram.check_neverHalts c3606M c3606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3606t_closed)⟩
noncomputable def c3607M : Machine 4 := unpackMachine4 10127365277
noncomputable def c3607tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333ccf0f3033ccc0f33c0cc00f30c3ccc0333c3f00033303f0000c003f030fc0c0cc
noncomputable def c3607tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3fc4cff1c03c7f331003c40ff1cccc7c0310ccc70031fcf300031300c4f331
noncomputable def c3607tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c3607tll c3607tlr
noncomputable def c3607trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3b000e3c3c830f2cc3cbf0f2003c83032cc0c8fff10ffc73ff1fffc700f2
noncomputable def c3607trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033fc0cf0003c0033300cf000f3cf3833ceccf38c0ce0033b00cef033bf3ce
noncomputable def c3607tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c3607trl c3607trr
noncomputable def c3607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c3607tl c3607tr
noncomputable def c3607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3607t⟩
theorem c3607tll_closed : every (GhostNGram.checkLocal c3607M c3607S 2) c3607tll.values = true := by
  decide +kernel
theorem c3607tlr_closed : every (GhostNGram.checkLocal c3607M c3607S 2) c3607tlr.values = true := by
  decide +kernel
theorem c3607tl_closed : every (GhostNGram.checkLocal c3607M c3607S 2) c3607tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c3607tll c3607tlr (by decide +kernel) c3607tll_closed c3607tlr_closed
theorem c3607trl_closed : every (GhostNGram.checkLocal c3607M c3607S 2) c3607trl.values = true := by
  decide +kernel
theorem c3607trr_closed : every (GhostNGram.checkLocal c3607M c3607S 2) c3607trr.values = true := by
  decide +kernel
theorem c3607tr_closed : every (GhostNGram.checkLocal c3607M c3607S 2) c3607tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c3607trl c3607trr (by decide +kernel) c3607trl_closed c3607trr_closed
theorem c3607t_closed : every (GhostNGram.checkLocal c3607M c3607S 2) c3607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c3607tl c3607tr (by decide +kernel) c3607tl_closed c3607tr_closed
noncomputable def c3607 : VerifiedNonhalting4 := ⟨c3607M,
  GhostNGram.check_neverHalts c3607M c3607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3607t_closed)⟩
noncomputable def c3608M : Machine 4 := unpackMachine4 11407365277
noncomputable def c3608tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203c43f100c80cc00c00f00fc03cc
noncomputable def c3608tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e0038c0e0c383f23cc80f233c8ff2
noncomputable def c3608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3608tll c3608tlr
noncomputable def c3608trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30ccf33303cc03333383ce3f3b033
noncomputable def c3608trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c30fcfcc00fc03f30f
noncomputable def c3608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c3608trl c3608trr
noncomputable def c3608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c3608tl c3608tr
noncomputable def c3608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3608t⟩
theorem c3608tll_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608tll.values = true := by
  decide +kernel
theorem c3608tlr_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608tlr.values = true := by
  decide +kernel
theorem c3608tl_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3608tll c3608tlr (by decide +kernel) c3608tll_closed c3608tlr_closed
theorem c3608trl_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608trl.values = true := by
  decide +kernel
theorem c3608trr_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608trr.values = true := by
  decide +kernel
theorem c3608tr_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c3608trl c3608trr (by decide +kernel) c3608trl_closed c3608trr_closed
theorem c3608t_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c3608tl c3608tr (by decide +kernel) c3608tl_closed c3608tr_closed
noncomputable def c3608 : VerifiedNonhalting4 := ⟨c3608M,
  GhostNGram.check_neverHalts c3608M c3608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3608t_closed)⟩
noncomputable def c3609M : Machine 4 := unpackMachine4 12687365277
noncomputable def c3609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330f38fce0338c0e3c38cce33c83f103c83cc00c03f003c4ff2
noncomputable def c3609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033c30fcc3f0cf003f0f3cfcf33330cc3333ccf00f
noncomputable def c3609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c3609tl c3609tr
noncomputable def c3609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3609t⟩
theorem c3609tl_closed : every (GhostNGram.checkLocal c3609M c3609S 1) c3609tl.values = true := by
  decide +kernel
theorem c3609tr_closed : every (GhostNGram.checkLocal c3609M c3609S 1) c3609tr.values = true := by
  decide +kernel
theorem c3609t_closed : every (GhostNGram.checkLocal c3609M c3609S 1) c3609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c3609tl c3609tr (by decide +kernel) c3609tl_closed c3609tr_closed
noncomputable def c3609 : VerifiedNonhalting4 := ⟨c3609M,
  GhostNGram.check_neverHalts c3609M c3609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3609t_closed)⟩
noncomputable def c3610M : Machine 4 := unpackMachine4 17807365277
noncomputable def c3610tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3300cc00f3303cc30fc3c3f0000c003f0c0fc000cc
noncomputable def c3610tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff1f3fc43ff1cffc70ff1003c700f103fc4cff1
noncomputable def c3610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c3610tll c3610tlr
noncomputable def c3610trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xce00038300ecc03830f20c0c800f2c03cb30f2
noncomputable def c3610trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ff300cc003f303fff3ce0cf3b33ce3cf380033
noncomputable def c3610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c3610trl c3610trr
noncomputable def c3610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3610tl c3610tr
noncomputable def c3610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3610t⟩
theorem c3610tll_closed : every (GhostNGram.checkLocal c3610M c3610S 2) c3610tll.values = true := by
  decide +kernel
theorem c3610tlr_closed : every (GhostNGram.checkLocal c3610M c3610S 2) c3610tlr.values = true := by
  decide +kernel
theorem c3610tl_closed : every (GhostNGram.checkLocal c3610M c3610S 2) c3610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c3610tll c3610tlr (by decide +kernel) c3610tll_closed c3610tlr_closed
theorem c3610trl_closed : every (GhostNGram.checkLocal c3610M c3610S 2) c3610trl.values = true := by
  decide +kernel
theorem c3610trr_closed : every (GhostNGram.checkLocal c3610M c3610S 2) c3610trr.values = true := by
  decide +kernel
theorem c3610tr_closed : every (GhostNGram.checkLocal c3610M c3610S 2) c3610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c3610trl c3610trr (by decide +kernel) c3610trl_closed c3610trr_closed
theorem c3610t_closed : every (GhostNGram.checkLocal c3610M c3610S 2) c3610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3610tl c3610tr (by decide +kernel) c3610tl_closed c3610tr_closed
noncomputable def c3610 : VerifiedNonhalting4 := ⟨c3610M,
  GhostNGram.check_neverHalts c3610M c3610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3610t_closed)⟩
noncomputable def c3611M : Machine 4 := unpackMachine4 19087365277
noncomputable def c3611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b03330cccf200c03cc03c4c0e
noncomputable def c3611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3611t⟩
theorem c3611t_closed : every (GhostNGram.checkLocal c3611M c3611S 1) c3611t.values = true := by
  decide +kernel
noncomputable def c3611 : VerifiedNonhalting4 := ⟨c3611M,
  GhostNGram.check_neverHalts c3611M c3611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3611t_closed)⟩
noncomputable def c3612M : Machine 4 := unpackMachine4 22927365277
noncomputable def c3612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0cec0cccf200c03cc03c4c0e
noncomputable def c3612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3612t⟩
theorem c3612t_closed : every (GhostNGram.checkLocal c3612M c3612S 1) c3612t.values = true := by
  decide +kernel
noncomputable def c3612 : VerifiedNonhalting4 := ⟨c3612M,
  GhostNGram.check_neverHalts c3612M c3612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3612t_closed)⟩
noncomputable def c3613M : Machine 4 := unpackMachine4 24207365277
noncomputable def c3613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038cf20fc8ff203c43f100c03f00f300f2
noncomputable def c3613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0cc03f33383ce3f3b03f
noncomputable def c3613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c3613tl c3613tr
noncomputable def c3613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3613t⟩
theorem c3613tl_closed : every (GhostNGram.checkLocal c3613M c3613S 1) c3613tl.values = true := by
  decide +kernel
theorem c3613tr_closed : every (GhostNGram.checkLocal c3613M c3613S 1) c3613tr.values = true := by
  decide +kernel
theorem c3613t_closed : every (GhostNGram.checkLocal c3613M c3613S 1) c3613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c3613tl c3613tr (by decide +kernel) c3613tl_closed c3613tr_closed
noncomputable def c3613 : VerifiedNonhalting4 := ⟨c3613M,
  GhostNGram.check_neverHalts c3613M c3613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3613t_closed)⟩
noncomputable def c3614M : Machine 4 := unpackMachine4 25487365277
noncomputable def c3614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0f383f230380ce03c43f100c03f00f30cf2
noncomputable def c3614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff0fccff3c0cc0f333cc03f
noncomputable def c3614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3614tl c3614tr
noncomputable def c3614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3614t⟩
theorem c3614tl_closed : every (GhostNGram.checkLocal c3614M c3614S 1) c3614tl.values = true := by
  decide +kernel
theorem c3614tr_closed : every (GhostNGram.checkLocal c3614M c3614S 1) c3614tr.values = true := by
  decide +kernel
theorem c3614t_closed : every (GhostNGram.checkLocal c3614M c3614S 1) c3614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3614tl c3614tr (by decide +kernel) c3614tl_closed c3614tr_closed
noncomputable def c3614 : VerifiedNonhalting4 := ⟨c3614M,
  GhostNGram.check_neverHalts c3614M c3614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3614t_closed)⟩
noncomputable def c3615M : Machine 4 := unpackMachine4 2447365297
noncomputable def c3615tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303cc00033000c00f30c3f0000c003f0c0fc3c3f0
noncomputable def c3615tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc4cff1f3fc40ff1f0f3000f1c03c70ff1
noncomputable def c3615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c3615tll c3615tlr
noncomputable def c3615trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3b30f20c03b00f23ffc7fff1003c830f2
noncomputable def c3615trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033f00cf3033cc0333cf3bf3ce000cc00cf
noncomputable def c3615tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c3615trl c3615trr
noncomputable def c3615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c3615tl c3615tr
noncomputable def c3615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3615t⟩
theorem c3615tll_closed : every (GhostNGram.checkLocal c3615M c3615S 2) c3615tll.values = true := by
  decide +kernel
theorem c3615tlr_closed : every (GhostNGram.checkLocal c3615M c3615S 2) c3615tlr.values = true := by
  decide +kernel
theorem c3615tl_closed : every (GhostNGram.checkLocal c3615M c3615S 2) c3615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c3615tll c3615tlr (by decide +kernel) c3615tll_closed c3615tlr_closed
theorem c3615trl_closed : every (GhostNGram.checkLocal c3615M c3615S 2) c3615trl.values = true := by
  decide +kernel
theorem c3615trr_closed : every (GhostNGram.checkLocal c3615M c3615S 2) c3615trr.values = true := by
  decide +kernel
theorem c3615tr_closed : every (GhostNGram.checkLocal c3615M c3615S 2) c3615tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c3615trl c3615trr (by decide +kernel) c3615trl_closed c3615trr_closed
theorem c3615t_closed : every (GhostNGram.checkLocal c3615M c3615S 2) c3615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c3615tl c3615tr (by decide +kernel) c3615tl_closed c3615tr_closed
noncomputable def c3615 : VerifiedNonhalting4 := ⟨c3615M,
  GhostNGram.check_neverHalts c3615M c3615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3615t_closed)⟩
noncomputable def c3616M : Machine 4 := unpackMachine4 5007365297
noncomputable def c3616tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cc00f3303cc30f30c3f0000c003f0c0fc3c3f0
noncomputable def c3616tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc43ff1cffc4cff1c03c40ff1c3fc7cff1
noncomputable def c3616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3616tll c3616tlr
noncomputable def c3616trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3b000e0c03b30f2003cb00f20c3c8000e
noncomputable def c3616trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033f00cf3033cc0333cf3bf3ce000cc00cf
noncomputable def c3616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c3616trl c3616trr
noncomputable def c3616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3616tl c3616tr
noncomputable def c3616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3616t⟩
theorem c3616tll_closed : every (GhostNGram.checkLocal c3616M c3616S 2) c3616tll.values = true := by
  decide +kernel
theorem c3616tlr_closed : every (GhostNGram.checkLocal c3616M c3616S 2) c3616tlr.values = true := by
  decide +kernel
theorem c3616tl_closed : every (GhostNGram.checkLocal c3616M c3616S 2) c3616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3616tll c3616tlr (by decide +kernel) c3616tll_closed c3616tlr_closed
theorem c3616trl_closed : every (GhostNGram.checkLocal c3616M c3616S 2) c3616trl.values = true := by
  decide +kernel
theorem c3616trr_closed : every (GhostNGram.checkLocal c3616M c3616S 2) c3616trr.values = true := by
  decide +kernel
theorem c3616tr_closed : every (GhostNGram.checkLocal c3616M c3616S 2) c3616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c3616trl c3616trr (by decide +kernel) c3616trl_closed c3616trr_closed
theorem c3616t_closed : every (GhostNGram.checkLocal c3616M c3616S 2) c3616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3616tl c3616tr (by decide +kernel) c3616tl_closed c3616tr_closed
noncomputable def c3616 : VerifiedNonhalting4 := ⟨c3616M,
  GhostNGram.check_neverHalts c3616M c3616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3616t_closed)⟩
noncomputable def c3617M : Machine 4 := unpackMachine4 6287365297
noncomputable def c3617tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cc00f3303cc30f30c3f0000c003f0c0fc3c3f0
noncomputable def c3617tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc43ff1cffc4cff1c03c40ff1c3fc7cff1
noncomputable def c3617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3617tll c3617tlr
noncomputable def c3617trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3833ceccf3b30f2003cb00f20c3c8300e
noncomputable def c3617trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033f00cf3033f000f000ccc0330003c00cf
noncomputable def c3617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c3617trl c3617trr
noncomputable def c3617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3617tl c3617tr
noncomputable def c3617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3617t⟩
theorem c3617tll_closed : every (GhostNGram.checkLocal c3617M c3617S 2) c3617tll.values = true := by
  decide +kernel
theorem c3617tlr_closed : every (GhostNGram.checkLocal c3617M c3617S 2) c3617tlr.values = true := by
  decide +kernel
theorem c3617tl_closed : every (GhostNGram.checkLocal c3617M c3617S 2) c3617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3617tll c3617tlr (by decide +kernel) c3617tll_closed c3617tlr_closed
theorem c3617trl_closed : every (GhostNGram.checkLocal c3617M c3617S 2) c3617trl.values = true := by
  decide +kernel
theorem c3617trr_closed : every (GhostNGram.checkLocal c3617M c3617S 2) c3617trr.values = true := by
  decide +kernel
theorem c3617tr_closed : every (GhostNGram.checkLocal c3617M c3617S 2) c3617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c3617trl c3617trr (by decide +kernel) c3617trl_closed c3617trr_closed
theorem c3617t_closed : every (GhostNGram.checkLocal c3617M c3617S 2) c3617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3617tl c3617tr (by decide +kernel) c3617tl_closed c3617tr_closed
noncomputable def c3617 : VerifiedNonhalting4 := ⟨c3617M,
  GhostNGram.check_neverHalts c3617M c3617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3617t_closed)⟩
noncomputable def c3618M : Machine 4 := unpackMachine4 8847365297
noncomputable def c3618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cfc3cf033cccf3f33038cf23fc83cc00c033003c4f0e
noncomputable def c3618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3618t⟩
theorem c3618t_closed : every (GhostNGram.checkLocal c3618M c3618S 1) c3618t.values = true := by
  decide +kernel
noncomputable def c3618 : VerifiedNonhalting4 := ⟨c3618M,
  GhostNGram.check_neverHalts c3618M c3618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3618t_closed)⟩
noncomputable def c3619M : Machine 4 := unpackMachine4 10127365297
noncomputable def c3619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0ec0cc0f100c03cc0cc4cf2
noncomputable def c3619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3619t⟩
theorem c3619t_closed : every (GhostNGram.checkLocal c3619M c3619S 1) c3619t.values = true := by
  decide +kernel
noncomputable def c3619 : VerifiedNonhalting4 := ⟨c3619M,
  GhostNGram.check_neverHalts c3619M c3619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3619t_closed)⟩
noncomputable def c3620M : Machine 4 := unpackMachine4 11407365297
noncomputable def c3620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3038f0e33c83323cc8ff200c80f10fc40cc00c00f00f30c32
noncomputable def c3620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf0c3f30fc33f3f3003f3333f3b033c3cf00f
noncomputable def c3620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3620tl c3620tr
noncomputable def c3620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3620t⟩
theorem c3620tl_closed : every (GhostNGram.checkLocal c3620M c3620S 1) c3620tl.values = true := by
  decide +kernel
theorem c3620tr_closed : every (GhostNGram.checkLocal c3620M c3620S 1) c3620tr.values = true := by
  decide +kernel
theorem c3620t_closed : every (GhostNGram.checkLocal c3620M c3620S 1) c3620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3620tl c3620tr (by decide +kernel) c3620tl_closed c3620tr_closed
noncomputable def c3620 : VerifiedNonhalting4 := ⟨c3620M,
  GhostNGram.check_neverHalts c3620M c3620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3620t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
