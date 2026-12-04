import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c1322M : Machine 4 := unpackMachine4 21251131237
noncomputable def c1322tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x26ac7df912bcf006cc3c0000c7df912b1d80739b0ac76000e6c011d80739b0073c01b30f000031f7e248d54000143009d8003990aa940001430000000018052940000602aa500001804d5400014339ec00039b0
noncomputable def c1322tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1358806cdbd4d54000d8a635500036290012019367635e0d8ff5c0000000c806aa500036290038363fd7011a807354cac6a01cd53009a800354cac6ac7df912355000354cac6a000d53135e0d8ff5c
noncomputable def c1322tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75885411908) c1322tll c1322tlr
noncomputable def c1322trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x46a01b1eaa355006c7aa026a01b1ea800000643824d6239cebb63588e73aed4d5401b1eaa3588073aed001201cebb53588073aed073c01cd9840088e6cdbd4d6239b36f63588e6cdbdaf3c01cd9840088e73aed
noncomputable def c1322trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b1acd8f8f3026b363e3cc11acd8f8f38d62363ef5c0088d8fbd74d62363ef5c0004d8f8f3ac6a363e2ac09a8d8f8ab046a363e2ae35e0e6c7fa003839b1fe935e0e6c7fa0000321d20c0048d8fbd7
noncomputable def c1322tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962051483562) c1322trl c1322trr
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2428938669501) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1cc6c78e6c00d801900018000), (unpackWindows 16 3 5 0xaf3c0e7a35e26bc003958d411a81358d629ac4008c6aa4d5555280048000), c1322t⟩
theorem c1322tll_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tll.values = true := by
  decide +kernel
theorem c1322tlr_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tlr.values = true := by
  decide +kernel
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75885411908) c1322tll c1322tlr (by decide +kernel) c1322tll_closed c1322tlr_closed
theorem c1322trl_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322trl.values = true := by
  decide +kernel
theorem c1322trr_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322trr.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962051483562) c1322trl c1322trr (by decide +kernel) c1322trl_closed c1322trr_closed
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2428938669501) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 25091131237
noncomputable def c1323tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f03cfc3fcf0c33c0fcf000fc0f0f0fc3c000f0000c30030c03c00cf0
noncomputable def c1323tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f0cf3c33c30c00c33030c03c30000cc0030fff003fc30ff0fffc3c00c
noncomputable def c1323tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1323tlll c1323tllr
noncomputable def c1323tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3cc3cf3003cc3f333fcccc0f300cccc3330f0ccc0333c0ccfc333cccc
noncomputable def c1323tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f040fc1f030403c1c0f07ffcc00307cfcc03f330fcc3ff3300c1
noncomputable def c1323tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c1323tlrl c1323tlrr
noncomputable def c1323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c1323tll c1323tlr
noncomputable def c1323trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffdcfff4f3fd0cff733fdfcff43f3dcfcf7333df3f04333dfccf7ff3d
noncomputable def c1323trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc80cf3c3ccbcf323fcc8f332fcccb0332ffff40332f0cc80f32
noncomputable def c1323trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c1323trll c1323trlr
noncomputable def c1323trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcff00fff3cfffffcc3cff3f3ff0ff3f3fcffcf3f33ccfcf303fccfff3
noncomputable def c1323trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffff3ffc3fffcfffff3ff03fff33fff0ffc33ff3cfff0fff
noncomputable def c1323trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197631) c1323trrl c1323trrr
noncomputable def c1323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199923) c1323trl c1323trr
noncomputable def c1323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1323tl c1323tr
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fcc00), c1323t⟩
theorem c1323tlll_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tlll.values = true := by
  decide +kernel
theorem c1323tllr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tllr.values = true := by
  decide +kernel
theorem c1323tll_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1323tlll c1323tllr (by decide +kernel) c1323tlll_closed c1323tllr_closed
theorem c1323tlrl_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tlrl.values = true := by
  decide +kernel
theorem c1323tlrr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tlrr.values = true := by
  decide +kernel
theorem c1323tlr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c1323tlrl c1323tlrr (by decide +kernel) c1323tlrl_closed c1323tlrr_closed
theorem c1323tl_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c1323tll c1323tlr (by decide +kernel) c1323tll_closed c1323tlr_closed
theorem c1323trll_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323trll.values = true := by
  decide +kernel
theorem c1323trlr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323trlr.values = true := by
  decide +kernel
theorem c1323trl_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c1323trll c1323trlr (by decide +kernel) c1323trll_closed c1323trlr_closed
theorem c1323trrl_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323trrl.values = true := by
  decide +kernel
theorem c1323trrr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323trrr.values = true := by
  decide +kernel
theorem c1323trr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197631) c1323trrl c1323trrr (by decide +kernel) c1323trrl_closed c1323trrr_closed
theorem c1323tr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199923) c1323trl c1323trr (by decide +kernel) c1323trl_closed c1323trr_closed
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1323tl c1323tr (by decide +kernel) c1323tl_closed c1323tr_closed
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 8451131257
noncomputable def c1324tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c3f330cc3c0f0f00ccc33330000c3303000cc0f330
noncomputable def c1324tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30cf0c30330cccc30030c3f3c3fcf0cc030c30c
noncomputable def c1324tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c1324tlll c1324tllr
noncomputable def c1324tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30304c0010030700c1cf330fccccc330f0ccfc333fccc
noncomputable def c1324tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333df00f4c33df0cf7ccc1033070cc133304c03d
noncomputable def c1324tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245953) c1324tlrl c1324tlrr
noncomputable def c1324tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c1324tll c1324tlr
noncomputable def c1324trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3f43cfdcf3f4fcfd033f4ccfdfccf4c0fdf03f7ccfd
noncomputable def c1324trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3320c0cb303200cc8f3fdf0ff433fdccff7f3fd
noncomputable def c1324trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1324trll c1324trlr
noncomputable def c1324trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf30f3cf3cf33f3cff3320cccb33323ccc80cf3
noncomputable def c1324trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccf0f33f3ccf3f33ccccf3033fc0cf0333fcccf
noncomputable def c1324trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 207) c1324trrl c1324trrr
noncomputable def c1324tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c1324trl c1324trr
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1324t⟩
theorem c1324tlll_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tlll.values = true := by
  decide +kernel
theorem c1324tllr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tllr.values = true := by
  decide +kernel
theorem c1324tll_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c1324tlll c1324tllr (by decide +kernel) c1324tlll_closed c1324tllr_closed
theorem c1324tlrl_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tlrl.values = true := by
  decide +kernel
theorem c1324tlrr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tlrr.values = true := by
  decide +kernel
theorem c1324tlr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245953) c1324tlrl c1324tlrr (by decide +kernel) c1324tlrl_closed c1324tlrr_closed
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c1324tll c1324tlr (by decide +kernel) c1324tll_closed c1324tlr_closed
theorem c1324trll_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trll.values = true := by
  decide +kernel
theorem c1324trlr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trlr.values = true := by
  decide +kernel
theorem c1324trl_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1324trll c1324trlr (by decide +kernel) c1324trll_closed c1324trlr_closed
theorem c1324trrl_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trrl.values = true := by
  decide +kernel
theorem c1324trrr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trrr.values = true := by
  decide +kernel
theorem c1324trr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 207) c1324trrl c1324trrr (by decide +kernel) c1324trrl_closed c1324trrr_closed
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c1324trl c1324trr (by decide +kernel) c1324trl_closed c1324trr_closed
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 21251131257
noncomputable def c1325tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc330f3f03ffc3300c00fc033f0000c330303c3c333f0
noncomputable def c1325tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f4c001003040fc10ff333fcc0cf3333cc3cf30ffcc
noncomputable def c1325tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c1325tll c1325tlr
noncomputable def c1325trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ff433fdccff40ffdf03f4c3fd0ccf43f3d303f7c3fd
noncomputable def c1325trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03fc0cf3003fcc0ffcc0c803320fff73ffd0c0c80f32
noncomputable def c1325tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c1325trl c1325trr
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 6 3 2 0x3f30fc300), c1325t⟩
theorem c1325tll_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tll.values = true := by
  decide +kernel
theorem c1325tlr_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tlr.values = true := by
  decide +kernel
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c1325tll c1325tlr (by decide +kernel) c1325tll_closed c1325tlr_closed
theorem c1325trl_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325trl.values = true := by
  decide +kernel
theorem c1325trr_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325trr.values = true := by
  decide +kernel
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c1325trl c1325trr (by decide +kernel) c1325trl_closed c1325trr_closed
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 777531277
noncomputable def c1326tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333dc000400c1fc0f7f00c000c3f0303c3c0f0cc
noncomputable def c1326tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ccf0f3fc3cc0332fc3f433fdf00cbc00e
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1326t⟩
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tl.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tr.values = true := by
  decide +kernel
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 783931277
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccff4f3fdfccf4333dcccf433fd00307f0cc0c007f0f0000c0f0f03c33300c1
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf3ff3cf0cf3c00cc0cf3f33cf000ef003bc33200ccb0332000380033
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 790331277
noncomputable def c1328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3df0f4f3d0307f0cf330c3df033cf03033c3000c0c30fcc0f0c
noncomputable def c1328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff303cf00ecc38cf3cccb0320cc8ffd33f7cfdfff70f2
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1328t⟩
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tl.values = true := by
  decide +kernel
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tr.values = true := by
  decide +kernel
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 793531277
noncomputable def c1329tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0c3cc3f3000c0c30f0c3cf0
noncomputable def c1329tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d30f7c3d3cf40c10004c01f00403d
noncomputable def c1329tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1329tll c1329tlr
noncomputable def c1329trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2c0c8332cccbffd33f7cfd3ff4032
noncomputable def c1329trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf30ec038c0ef0380f3
noncomputable def c1329tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1329trl c1329trr
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1329t⟩
theorem c1329tll_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tll.values = true := by
  decide +kernel
theorem c1329tlr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tlr.values = true := by
  decide +kernel
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1329tll c1329tlr (by decide +kernel) c1329tll_closed c1329tlr_closed
theorem c1329trl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329trl.values = true := by
  decide +kernel
theorem c1329trr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329trr.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1329trl c1329trr (by decide +kernel) c1329trl_closed c1329trr_closed
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 815931277
noncomputable def c1330tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333fd00304333d0cff4f001000c0f0f03c333f001
noncomputable def c1330tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3cc0ccf033fc0ccf03ef00f8303ecc0fbf03e
noncomputable def c1330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1330tl c1330tr
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1330t⟩
theorem c1330tl_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tl.values = true := by
  decide +kernel
theorem c1330tr_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tr.values = true := by
  decide +kernel
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1330tl c1330tr (by decide +kernel) c1330tl_closed c1330tr_closed
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 822331277
noncomputable def c1331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd3cf7f3d30f7ccc0307c3dfc33cf0f033f3000c3c3033c0ccc
noncomputable def c1331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cf33e03cfcf3c3c8332cccbffd0ff4ffdc0cb03e
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1331t⟩
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tl.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tr.values = true := by
  decide +kernel
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 825531277
noncomputable def c1332tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc33c0c3c33cf000c3c30fcc0c0c
noncomputable def c1332tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4f3dfcf4c3d0304cc1f307c3d
noncomputable def c1332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1332tll c1332tlr
noncomputable def c1332trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fb332c3cb032f3f4ffdfff4332
noncomputable def c1332trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3ccf8f3efcf8cf3
noncomputable def c1332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1332trl c1332trr
noncomputable def c1332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1332tl c1332tr
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1332t⟩
theorem c1332tll_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tll.values = true := by
  decide +kernel
theorem c1332tlr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tlr.values = true := by
  decide +kernel
theorem c1332tl_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1332tll c1332tlr (by decide +kernel) c1332tll_closed c1332tlr_closed
theorem c1332trl_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332trl.values = true := by
  decide +kernel
theorem c1332trr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332trr.values = true := by
  decide +kernel
theorem c1332tr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1332trl c1332trr (by decide +kernel) c1332trl_closed c1332trr_closed
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1332tl c1332tr (by decide +kernel) c1332tl_closed c1332tr_closed
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 21251131297
noncomputable def c1333t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f0cff40332033cc00c1000c0f0f03c330333d
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1333t⟩
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333t.values = true := by
  decide +kernel
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 771131337
noncomputable def c1334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf033cf000c3c30fcc000c
noncomputable def c1334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccffd0cc8f3df3300c130f4cfd
noncomputable def c1334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1334tl c1334tr
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1334t⟩
theorem c1334tl_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tl.values = true := by
  decide +kernel
theorem c1334tr_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tr.values = true := by
  decide +kernel
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1334tl c1334tr (by decide +kernel) c1334tl_closed c1334tr_closed
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 774331377
noncomputable def c1335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33cccffc03f0cfc3c0cc3c3f3003c3c3000c3030ccc3cf0
noncomputable def c1335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e03ccc0e3ff43320c38c3d3cf43c10304cc13f04cfd
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1335t⟩
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tl.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tr.values = true := by
  decide +kernel
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 790331377
noncomputable def c1336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f033f0cf333cf000c3c30fcc000c
noncomputable def c1336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0e3c380323cf4cfd3ff4332
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1336t⟩
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tl.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tr.values = true := by
  decide +kernel
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 793531377
noncomputable def c1337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf330001f030f0cfc33f30f3c3c3000c0c303cc0c0c
noncomputable def c1337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c380f30cc800e3038cfd3ff4f3d00f4c3d03f4032
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1337t⟩
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tl.values = true := by
  decide +kernel
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tr.values = true := by
  decide +kernel
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 796731377
noncomputable def c1338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfc33ccc0307cf000c3c30fcc3c0c
noncomputable def c1338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0e3c3833233f4ffd00c800e
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1338t⟩
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tl.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tr.values = true := by
  decide +kernel
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 822331377
noncomputable def c1339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf333f0c0333cf000c3c30fcc3c0c
noncomputable def c1339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf8ffd30f4f3d33f4332
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1339t⟩
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tl.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tr.values = true := by
  decide +kernel
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 825531377
noncomputable def c1340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304f0cfc33cccf3c0c0c00c3c30fcc3c0c
noncomputable def c1340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300f8c3e3cf8ffd3cf40fd33f4332
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1340t⟩
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tl.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tr.values = true := by
  decide +kernel
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 828731377
noncomputable def c1341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c1341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccf3e03f80f30cc83f23cf4cfd3ff4c3e
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1341t⟩
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tl.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tr.values = true := by
  decide +kernel
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 9731131397
noncomputable def c1342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf330001f030f0cfc33f30f3c3c3000c0c303cc0c0c
noncomputable def c1342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f0cc80f3003ccfd3ff4f3d00f4c3d03f4032
noncomputable def c1342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1342tl c1342tr
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1342t⟩
theorem c1342tl_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342tl.values = true := by
  decide +kernel
theorem c1342tr_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342tr.values = true := by
  decide +kernel
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1342tl c1342tr (by decide +kernel) c1342tl_closed c1342tr_closed
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 22531131397
noncomputable def c1343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304f0cfc33cccf3c0c0c00c3c30fcc3c0c
noncomputable def c1343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f03cc03f30fcffd3cf40fd33f4332
noncomputable def c1343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1343tl c1343tr
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1343t⟩
theorem c1343tl_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tl.values = true := by
  decide +kernel
theorem c1343tr_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tr.values = true := by
  decide +kernel
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1343tl c1343tr (by decide +kernel) c1343tl_closed c1343tr_closed
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 774331457
noncomputable def c1344tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f003c30f0f3c333000c3030f0c3f30
noncomputable def c1344tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f007f010307cfcffc3c3cfcf3ffc
noncomputable def c1344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c1344tll c1344tlr
noncomputable def c1344trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd3cf7f3d33f4c3d0f04fc1ff07c3d
noncomputable def c1344trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf0efc3bc0efff4332303830e
noncomputable def c1344tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1344trl c1344trr
noncomputable def c1344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1344tl c1344tr
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1344t⟩
theorem c1344tll_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tll.values = true := by
  decide +kernel
theorem c1344tlr_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tlr.values = true := by
  decide +kernel
theorem c1344tl_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c1344tll c1344tlr (by decide +kernel) c1344tll_closed c1344tlr_closed
theorem c1344trl_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344trl.values = true := by
  decide +kernel
theorem c1344trr_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344trr.values = true := by
  decide +kernel
theorem c1344tr_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1344trl c1344trr (by decide +kernel) c1344trl_closed c1344trr_closed
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1344tl c1344tr (by decide +kernel) c1344tl_closed c1344tr_closed
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 790331457
noncomputable def c1345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc1fc040c1f007cfc3004f01f0f003c30f3f3000c3c30f3c3f3c
noncomputable def c1345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc380f3f03800e3038f0efff7cfd3ff7f3df0f4f3d33f4332
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1345t⟩
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tl.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tr.values = true := by
  decide +kernel
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 793531457
noncomputable def c1346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc1fc040c1f3f0f3cfcf3c0130f3f30f3c3c3000c0c303cc3c3c
noncomputable def c1346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33c3bf0e303bffd0ccbc0ef3f40fd33f4f3d30f7c3dfcf4ffd
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1346t⟩
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tl.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tr.values = true := by
  decide +kernel
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 796731457
noncomputable def c1347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f40c1f007f01f307c3cfcf3f3000c3c30f3c3cfc
noncomputable def c1347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0e03cfc0e0038c0e3c3bffd00cbcfdfcf4cfd3ff4332
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1347t⟩
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tl.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tr.values = true := by
  decide +kernel
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 822331457
noncomputable def c1348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1f307c0133f3cfcfc07c3cfcf3f3000c3c30f3c00fc
noncomputable def c1348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e03cfc3e0cc8c3e3cfbcfd3ff7f3df0f4f3d33f7ffd
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1348t⟩
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tl.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tr.values = true := by
  decide +kernel
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 825531457
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf304c3dfc07cfcf0040c13cf0c3cf0f3f3000c3c30f3c3f3c
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e03cfc3e0cc8c3e3cfbcfd3ff40fd3cf7f3d33f7ffd
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 828731457
noncomputable def c1350tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c1350tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7c3d3cf7fc1fc040c1f304c3d
noncomputable def c1350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c1350tll c1350tlr
noncomputable def c1350trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0f8332f3f4ffdfff43f2
noncomputable def c1350trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfffe03cc3fe03f8cfef3f8ffe
noncomputable def c1350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1350trl c1350trr
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1350t⟩
theorem c1350tll_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tll.values = true := by
  decide +kernel
theorem c1350tlr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tlr.values = true := by
  decide +kernel
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c1350tll c1350tlr (by decide +kernel) c1350tll_closed c1350tlr_closed
theorem c1350trl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350trl.values = true := by
  decide +kernel
theorem c1350trr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350trr.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1350trl c1350trr (by decide +kernel) c1350trl_closed c1350trr_closed
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 783931477
noncomputable def c1351tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3fd0cff733fdcccf700c10ccf7f33dcc007f0fc0c007f0f0000c0f0f03c3f000c1
noncomputable def c1351tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3f33ccfcf3033cf0033f00cf0cf3fc03b000ef003bc33200ccb0332000380033
noncomputable def c1351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1351tl c1351tr
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c1351t⟩
theorem c1351tl_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351tl.values = true := by
  decide +kernel
theorem c1351tr_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351tr.values = true := by
  decide +kernel
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1351tl c1351tr (by decide +kernel) c1351tl_closed c1351tr_closed
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 809531477
noncomputable def c1352t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03e033cc33fd00cc8f03efc00400c1000c0f0f03c3f0333d
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1352t⟩
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352t.values = true := by
  decide +kernel
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 815931477
noncomputable def c1353t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0cc0cf300cc8f03efc0f800c10ccf4f0fc000c0f0f0fc00433fd
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1353t⟩
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353t.values = true := by
  decide +kernel
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 822331477
noncomputable def c1354t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf30cff40332fc0f800c1000c0f0f03c3f0333d
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1354t⟩
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354t.values = true := by
  decide +kernel
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 828731477
noncomputable def c1355tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33203fc8333d0cff43ffd3cff0fffc000c0f0f03c3f000c1
noncomputable def c1355tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf303fcc3ffe3fffbfffe3cffbf3fe3c3fbf0fe0cff80ffe
noncomputable def c1355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1355tl c1355tr
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 3 3 2 0xf0c0), c1355t⟩
theorem c1355tl_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355tl.values = true := by
  decide +kernel
theorem c1355tr_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355tr.values = true := by
  decide +kernel
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1355tl c1355tr (by decide +kernel) c1355tl_closed c1355tr_closed
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 21251131497
noncomputable def c1356t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f0cff40332033cc00c1000c0f0f03c3f0333d
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1356t⟩
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356t.values = true := by
  decide +kernel
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 25091131497
noncomputable def c1357tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x332033cc333d0cff43ffd3cff0fffc000c0f0f03c3f000c1
noncomputable def c1357tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3fffc0fcf0fffc3fff3ff
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 3 3 2 0xf0c0), c1357t⟩
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357tl.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357tr.values = true := by
  decide +kernel
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 771131537
noncomputable def c1358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3cfcf0cfcf3c03f000c3c30fcc3ff0
noncomputable def c1358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccfd3ff43320f04c3d3ff3ffc0304f3d
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1358t⟩
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tl.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tr.values = true := by
  decide +kernel
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 790331577
noncomputable def c1359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff033cfcf3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c1359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccce3f380f33ff433230f4f3d33f40f2
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1359t⟩
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tl.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tr.values = true := by
  decide +kernel
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 793531577
noncomputable def c1360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff0cfcf0f3f3cf3f3cf03fc3f3000c3c3033c3ff0
noncomputable def c1360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce03cccce00c83320f38cfd0ff433d0304c3d3cf4ffd
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1360t⟩
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tl.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tr.values = true := by
  decide +kernel
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 796731577
noncomputable def c1361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c1361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c38cce3f380323cf4cfd3ff4332
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1361t⟩
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tl.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tr.values = true := by
  decide +kernel
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 822331577
noncomputable def c1362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3f3cf3f03fcf3c3ff000c3c30fcc3c3c
noncomputable def c1362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe3ff80f33ff433230f4f3d33f43f2
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1362t⟩
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tl.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tr.values = true := by
  decide +kernel
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 825531577
noncomputable def c1363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3f3c33f3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c1363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe03cc33233f83fe33f43fd0f04c3d3cf4ffd
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1363t⟩
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tl.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tr.values = true := by
  decide +kernel
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 828731577
noncomputable def c1364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c1364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ff80f30cc83f23cf4cfd3ff4cfe
noncomputable def c1364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1364tl c1364tr
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1364t⟩
theorem c1364tl_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tl.values = true := by
  decide +kernel
theorem c1364tr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tr.values = true := by
  decide +kernel
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1364tl c1364tr (by decide +kernel) c1364tl_closed c1364tr_closed
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 8451131597
noncomputable def c1365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f033cfcf3cf000c3c30fcc3ff0
noncomputable def c1365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0cc80f3333ccfd0304c3d3cf4ffd
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1365t⟩
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tl.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tr.values = true := by
  decide +kernel
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 9731131597
noncomputable def c1366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff0cfcf0f3f3cf3f3cf03fc3f3000c3c3033c3ff0
noncomputable def c1366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c0f300c8332333ccfd0ff433d0304c3d3cf4ffd
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1366t⟩
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tl.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tr.values = true := by
  decide +kernel
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 21251131597
noncomputable def c1367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3f3cf3f03fcf3c3ff000c3c30fcc3c3c
noncomputable def c1367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03cc3f333fcffd30f4f3d33f4332
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1367t⟩
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tl.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tr.values = true := by
  decide +kernel
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 22531131597
noncomputable def c1368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3f3c33f3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c1368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc33203cccff33f43fd0f04c3d3cf4ffd
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1368t⟩
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tl.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tr.values = true := by
  decide +kernel
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 774339217
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc133073f0f007f0103c30f000c3030ccc03f0
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc0e0c38f0e30f4f3d0f04fc1ff04332
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 8457539217
noncomputable def c1370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1fc040c1c307c0100c0330c007301
noncomputable def c1370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf0e03ccf323cf4c320cc8c0e
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1370t⟩
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tl.values = true := by
  decide +kernel
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tr.values = true := by
  decide +kernel
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 21257539217
noncomputable def c1371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c307cc1f00730100c03f0c007f01
noncomputable def c1371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0e3c380f330c8332ff04c3d3cf4f32
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1371t⟩
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tl.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tr.values = true := by
  decide +kernel
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 790339237
noncomputable def c1372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e03cc33230f4f3d303bf01030400c00c0330f007cc1
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1372t⟩
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  decide +kernel
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 790339257
noncomputable def c1373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33038f0e00c8c3d3cf43320304301fc0400100c000cf007cc1
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1373t⟩
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  decide +kernel
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 790339277
noncomputable def c1374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e03cc3323cf403230380c1f307c0100c000cfc04c3d
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1374t⟩
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  decide +kernel
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 790339297
noncomputable def c1375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1fc040c13307c0100c000c3004f01
noncomputable def c1375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33c380330cccc0e3cf4332003830e
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1375t⟩
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tl.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tr.values = true := by
  decide +kernel
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 790339337
noncomputable def c1376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c380f33cf433230380c1f307c0100c000cfc04c3d
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1376t⟩
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  decide +kernel
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 790339357
noncomputable def c1377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c380f30cc8f3d00c8c0ef307f01030400100c000cf004c3d
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1377t⟩
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  decide +kernel
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 790339377
noncomputable def c1378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e03cc3323cf403230380c1f307c0100c000cfc04c3d
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1378t⟩
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  decide +kernel
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 790339397
noncomputable def c1379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf0e00cc00e3cf4332303bcc1fc040c1f0040300030c013c04c3d
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1379t⟩
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  decide +kernel
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 790339437
noncomputable def c1380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33038f0e03f4c3d3cf43320307c01fc04f3000c0c3000f3cc1
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1380t⟩
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  decide +kernel
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 790339457
noncomputable def c1381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33038f0e0cc8c3d3cf400e0304f01fc04c0100c003cf007cc1
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1381t⟩
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  decide +kernel
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 790339497
noncomputable def c1382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc0f33c383323038c3330f40c1f307c0100c003cfc04f3d
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1382t⟩
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  decide +kernel
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 790339537
noncomputable def c1383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33038f0e3cf7fc130f4332f307f01030403c00c00f0f0043c1
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1383t⟩
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  decide +kernel
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 790339557
noncomputable def c1384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c380f33cf433230380c1f307c0100c003cfc04c3d
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1384t⟩
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  decide +kernel
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 790339577
noncomputable def c1385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d0307c01fc07cc13cf3c3c0cf003c00c033030f3f3c
noncomputable def c1385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccccefc380cef338c0ef038332fcf4cfd03c8f0e
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1385t⟩
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tl.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tr.values = true := by
  decide +kernel
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 790339597
noncomputable def c1386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c380f33cf433230380c1f307c0100c003cfc04c3d
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1386t⟩
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  decide +kernel
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 793539217
noncomputable def c1387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf307f010307c0100c00013004f01
noncomputable def c1387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0e3c3833230f4f3d00c800e
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1387t⟩
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tl.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tr.values = true := by
  decide +kernel
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 796739217
noncomputable def c1388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e03cc00e00c8332303bcc130f7f0100c3c010304f3d
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1388t⟩
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  decide +kernel
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 2079939217
noncomputable def c1389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3003cc0e3cf43323c380c1f307c0100c0330fc04c3d
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1389t⟩
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  decide +kernel
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 8479939217
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc00f0cc8c0e3c3bcc130f7f0100c3c010304f3d
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 21279939217
noncomputable def c1391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c380f30cc8c3d3cf4c0e0f040c1f307c0100c00f0fc07fc1
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1391t⟩
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  decide +kernel
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 822339237
noncomputable def c1392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f010c300ccf0043f000c033003c000c
noncomputable def c1392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cc8c3e3cf8c3df3043c1ff04f3d
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1392t⟩
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tl.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tr.values = true := by
  decide +kernel
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 822339257
noncomputable def c1393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc10f07f010304cc13007c0100c00f00330f01
noncomputable def c1393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e03cc03e30f833e0cf4f3dff0403d30f4332
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1393t⟩
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tl.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tr.values = true := by
  decide +kernel
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 822339277
noncomputable def c1394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1f307c0100c00f00333f01
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc33e3cf803e30f4f3d0cc8c3e
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1394t⟩
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tl.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 822339337
noncomputable def c1395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e03cc33230f4f3d30fbf0103040cc00c0330f007cc1
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1395t⟩
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  decide +kernel
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 822339357
noncomputable def c1396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f30cc8f3d00c8c3ef307f010307c0100c00cc0c04c3d
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1396t⟩
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  decide +kernel
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 822339377
noncomputable def c1397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f33cf433230f80c1f307c0100c00ccfc04c3d
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1397t⟩
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  decide +kernel
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 822339397
noncomputable def c1398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10304cc1f307c0100c00f00333f01
noncomputable def c1398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cf8f3e0ccc332ff04c3d3cf4c3e
noncomputable def c1398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1398tl c1398tr
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1398t⟩
theorem c1398tl_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tl.values = true := by
  decide +kernel
theorem c1398tr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tr.values = true := by
  decide +kernel
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1398tl c1398tr (by decide +kernel) c1398tl_closed c1398tr_closed
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 822339437
noncomputable def c1399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc040c1f3f00fc33f3c013cf0c3cf0f3f3000c3c30f3c3f3c
noncomputable def c1399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf80f3f0f833230f8f3e3ff4cfdf3f4f3d30f7c3dfcf7ffd
noncomputable def c1399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1399tl c1399tr
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1399t⟩
theorem c1399tl_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tl.values = true := by
  decide +kernel
theorem c1399tr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tr.values = true := by
  decide +kernel
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1399tl c1399tr (by decide +kernel) c1399tl_closed c1399tr_closed
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 822339457
noncomputable def c1400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f33cf433230f80c1f307c0100c00fcfc04c3d
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1400t⟩
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  decide +kernel
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 822339477
noncomputable def c1401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f33cf433230f80c1f307c0100c00fcfc04c3d
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1401t⟩
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  decide +kernel
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 822339537
noncomputable def c1402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330f8f3e3cf7fc130f4332f307f0103040fc00c03f0f0043c1
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1402t⟩
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  decide +kernel
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 822339557
noncomputable def c1403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f30cc8c3d3cf4c3e0f040c1f307c0100c00fcfc07fc1
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1403t⟩
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  decide +kernel
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 822339577
noncomputable def c1404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f7fc130f7cc1fc040c10f07ffc0ff0ffc33f00300fc00fcf3f3c01
noncomputable def c1404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfffe03cc3fe3cfbf3e3ff8c3e0cc83f23ff7f3d33f7cfdfff7c3e
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1404t⟩
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tl.values = true := by
  decide +kernel
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tr.values = true := by
  decide +kernel
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 825539217
noncomputable def c1405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f303f433230fbcc130f7f0100c3c010304f3d
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1405t⟩
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  decide +kernel
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 828739217
noncomputable def c1406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd33f4f3dfcf7cfd30f7cc1ff07f0100c3c010307c3d
noncomputable def c1406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccffef3f83fefffbf3e03fbc3e0fc8c3e3cf8cfe
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1406t⟩
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tl.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tr.values = true := by
  decide +kernel
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 8511939217
noncomputable def c1407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033cc3e3cf43323cf80c1f307c0100c0330fc04c3d
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1407t⟩
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  decide +kernel
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 21311939217
noncomputable def c1408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3cf80f30cc8c3d3cf4c3e0f040c1f307c0100c03f0fc07fc1
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1408t⟩
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  decide +kernel
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 2051147237
noncomputable def c1409tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc03030ccc303f000c033003c000c
noncomputable def c1409tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f73c130f70c10f333cc03043c1
noncomputable def c1409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1409tll c1409tlr
noncomputable def c1409trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3fccbcf2ffcb332fcf7c320cc8f32
noncomputable def c1409trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3f0cf33cfcf3033cccf
noncomputable def c1409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1409trl c1409trr
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1409t⟩
theorem c1409tll_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tll.values = true := by
  decide +kernel
theorem c1409tlr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tlr.values = true := by
  decide +kernel
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1409tll c1409tlr (by decide +kernel) c1409tll_closed c1409tlr_closed
theorem c1409trl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409trl.values = true := by
  decide +kernel
theorem c1409trr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409trr.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1409trl c1409trr (by decide +kernel) c1409trl_closed c1409trr_closed
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 2051147257
noncomputable def c1410tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30103330cc000430c00c000cc03330c
noncomputable def c1410tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323cf7f3d00cbc3dc30403d30f433d
noncomputable def c1410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1410tll c1410tlr
noncomputable def c1410trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f333cbcf203ccf32f0c8332cccbf32
noncomputable def c1410trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccff3cc0cfc33fccf
noncomputable def c1410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1410trl c1410trr
noncomputable def c1410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1410tl c1410tr
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1410t⟩
theorem c1410tll_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tll.values = true := by
  decide +kernel
theorem c1410tlr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tlr.values = true := by
  decide +kernel
theorem c1410tl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1410tll c1410tlr (by decide +kernel) c1410tll_closed c1410tlr_closed
theorem c1410trl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410trl.values = true := by
  decide +kernel
theorem c1410trr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410trr.values = true := by
  decide +kernel
theorem c1410tr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1410trl c1410trr (by decide +kernel) c1410trl_closed c1410trr_closed
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1410tl c1410tr (by decide +kernel) c1410tl_closed c1410tr_closed
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 2051147297
noncomputable def c1411tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cc8f0f2c0ccbf33d00cc8c332cccf700c10ccf7c0cc000c0c0cc00304f33d
noncomputable def c1411tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cffcf3c33cfff3cf000fccf3c3cf3cf3ccccf3033cf0cf3f33ccfcf3
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1411t⟩
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tl.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tr.values = true := by
  decide +kernel
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 2051147377
noncomputable def c1412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80c130f4f3d0c3330c00c000cc0330cc
noncomputable def c1412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03cc0cf333ff32f0c83323ccbcf2
noncomputable def c1412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1412tl c1412tr
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1412t⟩
theorem c1412tl_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tl.values = true := by
  decide +kernel
theorem c1412tr_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tr.values = true := by
  decide +kernel
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1412tl c1412tr (by decide +kernel) c1412tl_closed c1412tr_closed
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 3366347217
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd303f430fdcc3f400c1000c0f030fc0c0333d
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3c0cf30cf3cf03e00cc8f0f2cc0fbf03e
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 5894347217
noncomputable def c1414tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc003bf0f20003bc332c0cc8c3323c3cbf33dcccf4f33dc030400300c00400c10ccf40332
noncomputable def c1414tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cff033f000f3033c33cf3f3cc3cf3cf3ccccf3033cf0cf3f33cffcf3
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1414t⟩
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tl.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tr.values = true := by
  decide +kernel
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
