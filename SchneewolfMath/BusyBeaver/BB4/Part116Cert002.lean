import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part116
noncomputable def c221M : Machine 4 := unpackMachine4 798569577
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cdc0cbcc1c304cc10334c01f00403c00c0c3030f00c1
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf33fccc33330cfc33cccf0ce00cf00ec3c800e033b033
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 21278593217
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcd3f07fc10f04cc1f3073c10304c01f0040f000c0c30c3c30c1
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccc03fcccfc330cccf33c0cf0ce00cf00ec0c800e0338c33
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 798609297
noncomputable def c223tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f330000303330cccc0f330c0cc0c330000c3303000cc3c330
noncomputable def c223tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30cf0c33cc0c00c33030c030330c0c30033c00ccc030cc0c
noncomputable def c223tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196620) c223tlll c223tllr
noncomputable def c223tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f301003043301ccc04f3010c0073001ccc30f30cfcc30f001
noncomputable def c223tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300dcc0373cc13f307fcc133307ccc10c3040cc1c33043cc1
noncomputable def c223tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c223tlrl c223tlrr
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c223tll c223tlr
noncomputable def c223trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccdff337cccd0f3373ccd033370ccdccc34c0cdf0334cccd
noncomputable def c223trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30ef0c38c00e00c3b030e333cbccf2f00c8c0f2f03c8000e
noncomputable def c223trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c223trll c223trlr
noncomputable def c223trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c333f0cccc33f30cc3c33cc0cc0c33c00ccc0330c0cf0c33
noncomputable def c223trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33cc0cf3c33ccccf3c03ccc0f300ccf0333003cfc0f3
noncomputable def c223trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261171) c223trrl c223trrr
noncomputable def c223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c223trl c223trr
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c223t⟩
theorem c223tlll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlll.values = true := by
  decide +kernel
theorem c223tllr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tllr.values = true := by
  decide +kernel
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196620) c223tlll c223tllr (by decide +kernel) c223tlll_closed c223tllr_closed
theorem c223tlrl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlrl.values = true := by
  decide +kernel
theorem c223tlrr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlrr.values = true := by
  decide +kernel
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c223tlrl c223tlrr (by decide +kernel) c223tlrl_closed c223tlrr_closed
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223trll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trll.values = true := by
  decide +kernel
theorem c223trlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trlr.values = true := by
  decide +kernel
theorem c223trl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c223trll c223trlr (by decide +kernel) c223trll_closed c223trlr_closed
theorem c223trrl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trrl.values = true := by
  decide +kernel
theorem c223trrr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trrr.values = true := by
  decide +kernel
theorem c223trr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261171) c223trrl c223trrr (by decide +kernel) c223trrl_closed c223trrr_closed
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c223trl c223trr (by decide +kernel) c223trl_closed c223trr_closed
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 798609377
noncomputable def c224tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x4dc5c355560844013717455558211004dc5c000360844013717003558211004dc5d8455608440000000d84600c0004dc5c3611808340000000000000c0004dc1c0000003000000004603580c0004dc5d561180834
noncomputable def c224tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x4d370f555555558134dc3d8455555604d370f0d5555558134dc3d1555555604d370f0d8455558134dc3d561155560000000558460793134dc3c00000d5604d370f0000d5558134dc3c00d555560
noncomputable def c224tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 21891093257128004) c224tlll c224tllr
noncomputable def c224tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x134dc3d1558455804d370f555611560000001d561180d784d370f003611560134dc3c3558455800004d345555845c000134d5555611700004d300355845c000134d8455611700004d30d555845c000001c361180d78
noncomputable def c224tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x134dc0d845560f400004c361181c2900001355846070a404d37000035583d00000061180d607400004c000001c2900000080d603100400000184600c4010004dc000003607400004d180d61c29
noncomputable def c224tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 50177) c224tlrl c224tlrr
noncomputable def c224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 5222683775344) c224tll c224tlr
noncomputable def c224trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x134c00d821c690004d30d560871a400004c35584604d000013455611813400004d55584604d0134dc45555560f404d37155555583d0134dc00355560f404d37184555583d0134dc0d555560f400000000d84604d
noncomputable def c224trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x134dc0035583c88000010361180a0e000004558460283804d370000360f2200000061181e1c08000010000000a0e0004d355560871a400134d846021c690004dc0000001c08000011180d60a0e
noncomputable def c224trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 339548664110185) c224trll c224trlr
noncomputable def c224trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x4dc6118086978001370355821a5e0004dc4556086978001371555821a5e0134dc0d84603c8804d371561180f220134dc0d55583c8804d371155560f220134dc5555583c8800137000d821a5e
noncomputable def c224trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x1346021a4dcc0000018460293130000130d821a4dcc00004d5608693730004dc5556115e080000000000293130004dc0036115e080013703558457820004dc4556115e08000002035829313
noncomputable def c224trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 342052370077538) c224trrl c224trrr
noncomputable def c224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 21734150588731170) c224trl c224trr
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 21734138169350205) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 29 4 6 0x5584600d84605555584555580d55586115580035584603580000d85555554555550d55556115550035555584550d84550000d55556114556110d561100361161180d6118085556084556080d5608003608000003000000), (unpackWindows 5 4 6 0x134dc0004dc0004d3000013000000), c224t⟩
theorem c224tlll_closed : every (GhostNGram.checkLocal c224M c224S 3) c224tlll.values = true := by
  decide +kernel
theorem c224tllr_closed : every (GhostNGram.checkLocal c224M c224S 3) c224tllr.values = true := by
  decide +kernel
theorem c224tll_closed : every (GhostNGram.checkLocal c224M c224S 3) c224tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 21891093257128004) c224tlll c224tllr (by decide +kernel) c224tlll_closed c224tllr_closed
theorem c224tlrl_closed : every (GhostNGram.checkLocal c224M c224S 3) c224tlrl.values = true := by
  decide +kernel
theorem c224tlrr_closed : every (GhostNGram.checkLocal c224M c224S 3) c224tlrr.values = true := by
  decide +kernel
theorem c224tlr_closed : every (GhostNGram.checkLocal c224M c224S 3) c224tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 50177) c224tlrl c224tlrr (by decide +kernel) c224tlrl_closed c224tlrr_closed
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 3) c224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 5222683775344) c224tll c224tlr (by decide +kernel) c224tll_closed c224tlr_closed
theorem c224trll_closed : every (GhostNGram.checkLocal c224M c224S 3) c224trll.values = true := by
  decide +kernel
theorem c224trlr_closed : every (GhostNGram.checkLocal c224M c224S 3) c224trlr.values = true := by
  decide +kernel
theorem c224trl_closed : every (GhostNGram.checkLocal c224M c224S 3) c224trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 339548664110185) c224trll c224trlr (by decide +kernel) c224trll_closed c224trlr_closed
theorem c224trrl_closed : every (GhostNGram.checkLocal c224M c224S 3) c224trrl.values = true := by
  decide +kernel
theorem c224trrr_closed : every (GhostNGram.checkLocal c224M c224S 3) c224trrr.values = true := by
  decide +kernel
theorem c224trr_closed : every (GhostNGram.checkLocal c224M c224S 3) c224trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 342052370077538) c224trrl c224trrr (by decide +kernel) c224trrl_closed c224trrr_closed
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 3) c224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 21734150588731170) c224trl c224trr (by decide +kernel) c224trl_closed c224trr_closed
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 3) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 21734138169350205) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 798609477
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0f33330cc0f00330000c33030fc0c03330
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033400c1033043001cccf0f33cfccf03301
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c225tll c225tlr
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc030e000cffcf2333c8fcf200038f0f2fc0c8c0f2300cbf0cd03334cccd3c0cbf0f2
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3300), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 2) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 798609497
noncomputable def c226tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f0f330fccc03330000c3303000cc33330
noncomputable def c226tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf3fc3c00cf33c3c3c0f3f03c0f0f0fc3c
noncomputable def c226tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c226tlll c226tllr
noncomputable def c226tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc37f00d3cc37fcc1fc3040cc13c037f301fc0043301fccf0333ccccf0f33c0c00400c1
noncomputable def c226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246588) c226tll c226tlr
noncomputable def c226trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3373ccd3f337cccdf03340ccd333343ccd
noncomputable def c226trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc38000ef0038ccf2f00c8c0f2f03cbccf2
noncomputable def c226trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c226trll c226trlr
noncomputable def c226trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3cf3cf33f3cff0f3cc3ccf0f30f3cff333ff0ccf333030cc00333c0cff0333f0cc30f3
noncomputable def c226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246542) c226trl c226trr
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c226t⟩
theorem c226tlll_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tlll.values = true := by
  decide +kernel
theorem c226tllr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tllr.values = true := by
  decide +kernel
theorem c226tll_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c226tlll c226tllr (by decide +kernel) c226tlll_closed c226tllr_closed
theorem c226tlr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tlr.values = true := by
  decide +kernel
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246588) c226tll c226tlr (by decide +kernel) c226tll_closed c226tlr_closed
theorem c226trll_closed : every (GhostNGram.checkLocal c226M c226S 2) c226trll.values = true := by
  decide +kernel
theorem c226trlr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226trlr.values = true := by
  decide +kernel
theorem c226trl_closed : every (GhostNGram.checkLocal c226M c226S 2) c226trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c226trll c226trlr (by decide +kernel) c226trll_closed c226trlr_closed
theorem c226trr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226trr.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246542) c226trl c226trr (by decide +kernel) c226trl_closed c226trr_closed
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 2) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 798617297
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073013c04c0100c0c303030301
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc00e00cc0f203370cdc0cb0f2
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 798617377
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3073013c07f013007c0100c0c303030301
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc33c3c800ec33703203cb00e
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 798617477
noncomputable def c229tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22ead9969b0aa6a01da6c22ea80769b0aa6b665a6c2a9a800048c00000000602a9380001808e0e00006022ea800048c
noncomputable def c229tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc806a9ada764cc8bab69d9332a9ad9964cc8bab69da6c2a9a80764cc8baa01d93322ead9964cc
noncomputable def c229tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927786158512) c229tlll c229tllr
noncomputable def c229tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x88000c298bab6659896a9ada766258bab69d98962ea80766257552000ec7411c0003b1daa6a01d9896a9ad996625
noncomputable def c229tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d533b32d55d54b2ccb55045ccb32d541170eccb55002369d9ce53548eccb5575523b32d55354b2ccb55
noncomputable def c229tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2375640889) c229tlrl c229tlrr
noncomputable def c229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328352869149) c229tll c229tlr
noncomputable def c229trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d54ced3b557552cb4ed5411732d3b554d533b4ed541170ed3b55045d3b32d553548ed3b5575523b4ed55354b2d3b55
noncomputable def c229trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x45c000eb693548003ada7552000eb6811c0000382002201d9d85354800038275520000e08002000050e
noncomputable def c229trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74976148309) c229trll c229trlr
noncomputable def c229trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13548ed3ada4d533b32b69d54ceccada045d3b32b69d54b2ccada75523b32b681170eccada4d52cb32b6811732ccada
noncomputable def c229trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a24dd54ced3ada045d3b4eb6811732d3ada045c3b4eb69354b2d3ada7552cb4eb69354ced3ada
noncomputable def c229trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015563168474) c229trrl c229trrr
noncomputable def c229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328368372442) c229trl c229trr
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015630248789) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169daccb00769da6cb4c769cecc65983b300018000), (unpackWindows 8 3 5 0x4711756a9a8011045ceaa53548000), c229t⟩
theorem c229tlll_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlll.values = true := by
  decide +kernel
theorem c229tllr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tllr.values = true := by
  decide +kernel
theorem c229tll_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927786158512) c229tlll c229tllr (by decide +kernel) c229tlll_closed c229tllr_closed
theorem c229tlrl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlrl.values = true := by
  decide +kernel
theorem c229tlrr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlrr.values = true := by
  decide +kernel
theorem c229tlr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2375640889) c229tlrl c229tlrr (by decide +kernel) c229tlrl_closed c229tlrr_closed
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328352869149) c229tll c229tlr (by decide +kernel) c229tll_closed c229tlr_closed
theorem c229trll_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trll.values = true := by
  decide +kernel
theorem c229trlr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trlr.values = true := by
  decide +kernel
theorem c229trl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74976148309) c229trll c229trlr (by decide +kernel) c229trll_closed c229trlr_closed
theorem c229trrl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trrl.values = true := by
  decide +kernel
theorem c229trrr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trrr.values = true := by
  decide +kernel
theorem c229trr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015563168474) c229trrl c229trrr (by decide +kernel) c229trrl_closed c229trrr_closed
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328368372442) c229trl c229trr (by decide +kernel) c229trl_closed c229trr_closed
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 2) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015630248789) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 798617497
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3073013c07f013007c0100c0c3030f0301
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330038033c0cc0f203370cdc0cb0f2
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 798617577
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cdf3040cdc307f010304cc1cc07c010c04c3c00c0c303004f01
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330cccc33f0cf33300cc0cec33800e03cb0f2c03b033
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 798625237
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcaaa01df5372aa8000e31002a01df53799500037290578000f47555e0003d1d002a00038c55598003be88f32000d5701598003be8e65400014300000000180af0e00006032a500001804f32000d5700000003201
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe6540032aed3ccdf5e8ab8f337d7a2ac0005f5e483002a01ea7cb2aa807a9f200000032a4c09e0077cea00003bebd5b9950efaf560008000183b9988efae7905780000e0955e0000382ca9c000183b31e0077cea
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1223667321) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1df401dc0018000), (unpackWindows 12 3 5 0x55780af331e013c8f329e672aa8015e663cca80048000), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 2) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1223667321) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 798625257
noncomputable def c233tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x1555e6400000ca5c5557990000d72970955e64000000a5c5557990000002970025e6400000ca5c25e6510000005cc15799440000017300000000000000c0192841c0000003000157870000000c0157994400000d730
noncomputable def c233tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x97990000176915e64a1000000da1d00055e0000036874000054000001e390000000000031004979928000000c0d0005530000035da157994400035d76855e64a0000001005579928000000c0d
noncomputable def c233tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2190056463349634920) c233tlll c233tllr
noncomputable def c233tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x95550005da79c400005400035da4d55e64a0000033174000954001769e712557990035d76915555e6400d75da455557990000176914955e6400035da455557990000d7691557992800035da4d
noncomputable def c233tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x55e0000001c0955555435d769e710000090035da7a05e64a100000007025555550035da79c402555435d769e715555550005da79c402555400d769e712555550035da79c495555435d769e71
noncomputable def c233tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 672537452752576113) c233tlrl c233tlrr
noncomputable def c233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 672696881914436165) c233tll c233tlr
noncomputable def c233trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x25e0005da7198955e6400d76912a5557990035da44a800000000d76a05655579900000c44a8955e6400033112a55e64a0000da4c48025e6400003112a25579900000c44a9555e6400033112a
noncomputable def c233trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x25555e00001765a895557835d769c6655555e0d75da719802557800005d96a25555e0035da719955557800d769c6625555e0005da7199555578001769c6600955e0035da719802557835d769c66
noncomputable def c233trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 10510781430275174) c233trll c233trlr
noncomputable def c233trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x25501769c55ec00000035da8090300000000000e544c00002405da7157b25555e0035d765a955557800d75d96a00025e0000d765a895557800035d96a55555e0000d765a800005400036937a
noncomputable def c233trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x5555555d769c55ec00095575da7157b0095555d769c55ec95555575da7157b0095550d769c55ec95555435da7157b25555501769c55ed55555405da7157b0002550d769c55ed55555435da7157b
noncomputable def c233trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 10508309075793275) c233trrl c233trrr
noncomputable def c233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1537231055084706154) c233trl c233trr
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1099511631374) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 6 0xd75da0035da0005da0035d70000d7000017000003000000), (unpackWindows 17 4 6 0x55555e25555e00955e00055e00025e55579925579900979955555525555500955500025500001555e64a000009799284000000), c233t⟩
theorem c233tlll_closed : every (GhostNGram.checkLocal c233M c233S 3) c233tlll.values = true := by
  decide +kernel
theorem c233tllr_closed : every (GhostNGram.checkLocal c233M c233S 3) c233tllr.values = true := by
  decide +kernel
theorem c233tll_closed : every (GhostNGram.checkLocal c233M c233S 3) c233tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2190056463349634920) c233tlll c233tllr (by decide +kernel) c233tlll_closed c233tllr_closed
theorem c233tlrl_closed : every (GhostNGram.checkLocal c233M c233S 3) c233tlrl.values = true := by
  decide +kernel
theorem c233tlrr_closed : every (GhostNGram.checkLocal c233M c233S 3) c233tlrr.values = true := by
  decide +kernel
theorem c233tlr_closed : every (GhostNGram.checkLocal c233M c233S 3) c233tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 672537452752576113) c233tlrl c233tlrr (by decide +kernel) c233tlrl_closed c233tlrr_closed
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 3) c233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 672696881914436165) c233tll c233tlr (by decide +kernel) c233tll_closed c233tlr_closed
theorem c233trll_closed : every (GhostNGram.checkLocal c233M c233S 3) c233trll.values = true := by
  decide +kernel
theorem c233trlr_closed : every (GhostNGram.checkLocal c233M c233S 3) c233trlr.values = true := by
  decide +kernel
theorem c233trl_closed : every (GhostNGram.checkLocal c233M c233S 3) c233trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 10510781430275174) c233trll c233trlr (by decide +kernel) c233trll_closed c233trlr_closed
theorem c233trrl_closed : every (GhostNGram.checkLocal c233M c233S 3) c233trrl.values = true := by
  decide +kernel
theorem c233trrr_closed : every (GhostNGram.checkLocal c233M c233S 3) c233trrr.values = true := by
  decide +kernel
theorem c233trr_closed : every (GhostNGram.checkLocal c233M c233S 3) c233trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 10508309075793275) c233trrl c233trrr (by decide +kernel) c233trrl_closed c233trrr_closed
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 3) c233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1537231055084706154) c233trl c233trr (by decide +kernel) c233trl_closed c233trr_closed
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 3) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1099511631374) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 798625337
noncomputable def c234tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f03f3c033f00f3c330f03c3c33cf0cfcc33c30cccc33030000c030300f0c030f0
noncomputable def c234tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcccf33333cccfc33330c33c3330cccf033300c33030fff00ffc33ff030030c30c
noncomputable def c234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c234tll c234tlr
noncomputable def c234trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc320ff34c03203f34c3cd0cf34cfcd3333400cd303343f010f00433010030403cd
noncomputable def c234trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c3303038cff2000380f0e333c83f32303c80f3230cc8333233cc8c3f2
noncomputable def c234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c234trl c234trr
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c234t⟩
theorem c234tll_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tll.values = true := by
  decide +kernel
theorem c234tlr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tlr.values = true := by
  decide +kernel
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c234tll c234tlr (by decide +kernel) c234tll_closed c234tlr_closed
theorem c234trl_closed : every (GhostNGram.checkLocal c234M c234S 2) c234trl.values = true := by
  decide +kernel
theorem c234trr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234trr.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c234trl c234trr (by decide +kernel) c234trl_closed c234trr_closed
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 2) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 798625357
noncomputable def c235tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f03f3c333f03c3c0ff30cc3c33cf03ccc0fc30cccc0f030000c33030cf0c33f30
noncomputable def c235tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0400c10f0073fcc0c0043301cf3333f0ccc3333c0c3ffc3300cccc3333cc
noncomputable def c235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c235tll c235tlr
noncomputable def c235trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c8cc320ff3433cd33f34c0320f33430cd33334cf0d33034c30d30334c3cd
noncomputable def c235trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c3300c38000e030380f0e30fc8c0f2333c8cf3230cc833320fcc8cff2
noncomputable def c235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c235trl c235trr
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c235t⟩
theorem c235tll_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tll.values = true := by
  decide +kernel
theorem c235tlr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tlr.values = true := by
  decide +kernel
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c235tll c235tlr (by decide +kernel) c235tll_closed c235tlr_closed
theorem c235trl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trl.values = true := by
  decide +kernel
theorem c235trr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trr.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c235trl c235trr (by decide +kernel) c235trl_closed c235trr_closed
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 2) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 798625537
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0043f01ccff0cffccfff03ff0cc3f0f0f0000c330300cfc0c3fc
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c3333fc8000e03c38333203cc80fcd3033433cd300c8c3f2
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 2) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 798625557
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x304c0cdcfff030010fc04fff0cc3f0f0f0000c330303cfc333fc
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c3333fc8000e03c3833320fcc83fcd0cf34cfcd300c8c3f2
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 2) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 798633217
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cc1f3040cdf0040c100c0c3030070c1
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33c0ccc33003b00e00cfc33
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 798649377
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03330cf00ec0c800e00cc0fd03070c1300403030c0c0cf0070fd
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 798649577
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f70323307cc103f7c010304c3c00c0c3030070c1
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfc330ccf33300cf033c0380cec338c33
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 8478665217
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc00fcc038000e0c0380033303f400c1003f73030000c030300c004c032
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 2) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 25118665217
noncomputable def c242tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6b72000e3540068000929035a002b2f4000000320100000000601b2380001806e6a00006000d9000389d
noncomputable def c242tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x272f7eb4f9b98800050e6b720002aa8002000050e0013ad3f374004bdf7cdd03640000e09b28800050e
noncomputable def c242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1274346717) c242tll c242tlr
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x13ad69f9c004bdfa7e70012fd69f9c006814f6cb03640029f1dadc800a7c7035a053df9c006a9efbb70000fd3ee9c0006b4fba70000fbdd20c09ceb5ad3e0272a7bf57800069f748300000029a4c0003df7bb7
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42076581182) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x35ad3f5a7bf4f7df5a7bf4f53de053c0050000), (unpackWindows 6 3 5 0x1adc81b2035a00340048000), c242t⟩
theorem c242tll_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tll.values = true := by
  decide +kernel
theorem c242tlr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tlr.values = true := by
  decide +kernel
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1274346717) c242tll c242tlr (by decide +kernel) c242tll_closed c242tlr_closed
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 2) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42076581182) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 23838673217
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c800ef3040fdc3f40c1c304c0100c0c30f004cc1
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3330fc333ccccf33c0ccc33033b0ce00cfc33
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 25118673217
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x38033fff7cfd3ff7032c3f70c103f4c0100c0c300304cfd
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcc3ff0fcff30fcf3f3ffcf0ff
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 798697217
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc103f73c1f3043c13f040c1c304c0100c0c30f004cc1
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf33fccc33330cfc33cccf0ce00cf00ec0c800e033b033
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 798705237
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd30040c1c304ccc00c0c30c033ccc
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc00e00ccff2c0c83f2cfcbff2
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 798705257
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f4c0103070c13333ccc00c0c30f033001
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0ccff2ffc800ef3c83f200cb03233cb3f2
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 798705277
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c3040fdf330c0100c0c303333c01
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc33ffc800e0fcb3f23fcb00e
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 798705337
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff30fccc3cf303f0c03030330c3c33333f0cc3c33cf0cccc00030cc0c33c30cfcc33ff0
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33000380c0e0cfc8c33233cc83ff2300c8c3fd33ff4c0fd0f00400c1333f4cc32
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 2) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 798705537
noncomputable def c250tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff3fffcfcff00ffc0fff3f0fc0cff00ff0000c330303c3f0f3fc
noncomputable def c250tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff04c0fd03f043fc13ff0433c13cf04f0c1fc00400c1fc307f3c1
noncomputable def c250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c250tll c250tlr
noncomputable def c250trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3bc3ce3033bc0ce00f3bf3f20003833f2300cbc0323cfcbc00e
noncomputable def c250trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccfff33fcccc0f330fccff0330cccc003333f3bcfce3c0ccf333
noncomputable def c250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c250trl c250trr
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c250t⟩
theorem c250tll_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tll.values = true := by
  decide +kernel
theorem c250tlr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tlr.values = true := by
  decide +kernel
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c250tll c250tlr (by decide +kernel) c250tll_closed c250tlr_closed
theorem c250trl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trl.values = true := by
  decide +kernel
theorem c250trr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trr.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c250trl c250trr (by decide +kernel) c250trl_closed c250trr_closed
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 2) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 4638713217
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33800ec03bcfdc3f4cfdc0cbcc1c304cc1f00403030c0c0103040fd
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fff3cfccff30f3ff33ccccf33f0cc033c0ccc330ccc3f3
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 5918713217
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032003b0fd33f7cfd03070c100c0c3030040fd
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f0cf0f3f3cf3fcc00fc0cc3f3cfcc0cf
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 18718713217
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe00cfcfdc3f4cfdc0c80c1c304c0100c0c30f0040fd
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfffff3f0ff3f3f0cc3f33fcccff
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 22558713217
noncomputable def c254tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf04cc1f3043c1f0040c100c0c3030070c1
noncomputable def c254tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb3fd3ff7ffd33f7cfdff040fdc3f43fd
noncomputable def c254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c254tll c254tlr
noncomputable def c254trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf03330cfc330f3b3cec0380cec338033
noncomputable def c254trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffcfccff33ccff330fcfff3
noncomputable def c254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c254trl c254trr
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c254t⟩
theorem c254tll_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tll.values = true := by
  decide +kernel
theorem c254tlr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tlr.values = true := by
  decide +kernel
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c254tll c254tlr (by decide +kernel) c254tll_closed c254tlr_closed
theorem c254trl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254trl.values = true := by
  decide +kernel
theorem c254trr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254trr.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c254trl c254trr (by decide +kernel) c254trl_closed c254trr_closed
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 799369377
noncomputable def c255tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333000cc303300ccc033c0f3f0000c030f03c3c0fff0
noncomputable def c255tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3430c10f30403c13cc04ff0133f3030013c00400c1
noncomputable def c255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c255tll c255tlr
noncomputable def c255trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fcbc0f2f33cbc3f200cc833320ff34c032f00c83f32
noncomputable def c255trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333000cc30330f0cc00ce30038c30e33c380cce
noncomputable def c255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c255trl c255trr
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c255t⟩
theorem c255tll_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tll.values = true := by
  decide +kernel
theorem c255tlr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tlr.values = true := by
  decide +kernel
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c255tll c255tlr (by decide +kernel) c255tll_closed c255tlr_closed
theorem c255trl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255trl.values = true := by
  decide +kernel
theorem c255trr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255trr.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c255trl c255trr (by decide +kernel) c255trl_closed c255trr_closed
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 2) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 799409217
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33003830ec3cb032cccb3f20304c013c04cf000c03303fc03cd
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 799425217
noncomputable def c257tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f013ffc030013c0040cf0000c030f03c3c03ff0
noncomputable def c257tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3433cd03f3403c10030430c10f30403cd
noncomputable def c257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65281) c257tll c257tlr
noncomputable def c257trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003bcff20003bc3f2f00c80f3230fc8cff2
noncomputable def c257trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0c330f0cc003333c3800ce033383033
noncomputable def c257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c257trl c257trr
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c257t⟩
theorem c257tll_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tll.values = true := by
  decide +kernel
theorem c257tlr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tlr.values = true := by
  decide +kernel
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65281) c257tll c257tlr (by decide +kernel) c257tll_closed c257tlr_closed
theorem c257trl_closed : every (GhostNGram.checkLocal c257M c257S 2) c257trl.values = true := by
  decide +kernel
theorem c257trr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257trr.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c257trl c257trr (by decide +kernel) c257trl_closed c257trr_closed
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 2) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 11039433217
noncomputable def c258tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f010304c01f004f01f3c0ff000c00f033c3ff0
noncomputable def c258tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3332c3cbfcd00cb032ff043cdf3043c13f04fcd
noncomputable def c258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c258tll c258tlr
noncomputable def c258trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce00cc0cec3383cef03830e003b00e303b30e
noncomputable def c258trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0ffccc00ff0cc3333cccc0f
noncomputable def c258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c258trl c258trr
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c258t⟩
theorem c258tll_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tll.values = true := by
  decide +kernel
theorem c258tlr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tlr.values = true := by
  decide +kernel
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c258tll c258tlr (by decide +kernel) c258tll_closed c258tlr_closed
theorem c258trl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258trl.values = true := by
  decide +kernel
theorem c258trr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258trr.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c258trl c258trr (by decide +kernel) c258trl_closed c258trr_closed
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part116
