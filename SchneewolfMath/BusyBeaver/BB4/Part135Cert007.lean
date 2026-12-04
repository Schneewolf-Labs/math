import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c1160M : Machine 4 := unpackMachine4 12353835237
noncomputable def c1160tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc0fc30ff0c00330fc0c00c30000c300303c0c30c30
noncomputable def c1160tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c300f00c3c330f03fcc3ff30fccc00f30c3cc000f0
noncomputable def c1160tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c1160tllll c1160tlllr
noncomputable def c1160tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc003f0c0fc033f0cf3c0fcf0033c30cf00f3c3fcf0
noncomputable def c1160tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0033fff000033000c0ffc33ff0fcfc00ff0c3fc0fff0
noncomputable def c1160tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c1160tllrl c1160tllrr
noncomputable def c1160tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c1160tlll c1160tllr
noncomputable def c1160tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03330f0cf3c3000ccc0c33c30cc3033cc0c00c300f0c
noncomputable def c1160tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f33fccc00f3303ccc3333cccc3c333f0cc03330fccc
noncomputable def c1160tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245964) c1160tlrll c1160tlrlr
noncomputable def c1160tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330400c1c0307c0c1f3f30ffccfcf300fccc3f33ffcc
noncomputable def c1160tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c337cfc10c33730cdf0f040fc1f330403c1c0f070fc1
noncomputable def c1160tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199873) c1160tlrrl c1160tlrrr
noncomputable def c1160tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c1160tlrl c1160tlrr
noncomputable def c1160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3084) c1160tll c1160tlr
noncomputable def c1160trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf37c3cd0cf3733cdff33403cd0f3373ccd3f33703cd
noncomputable def c1160trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cbffcd0c0cb30320ff373fcd03f370fcdf3f34ffcd
noncomputable def c1160trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c1160trlll c1160trllr
noncomputable def c1160trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccb33323cccbf332c0ccbc332cf0cbfc3200cc83332
noncomputable def c1160trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffcb33f2fcfc83ff23fccbff32f3cc83f32cfcc833f2
noncomputable def c1160trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200498) c1160trlrl c1160trlrr
noncomputable def c1160trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c1160trll c1160trlr
noncomputable def c1160trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0cf0c33f30ccfc333c0cff033000cf0033f00cc0c33
noncomputable def c1160trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03fc00f0c03f300fffccc000fc3ccfcf333fccf000f
noncomputable def c1160trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c1160trrll c1160trrlr
noncomputable def c1160trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c3ffc0f00c3f030f0f03f3c0f0303f0c0ff303cfc0f
noncomputable def c1160trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc3c3f0fcfc3cff0f03c3f0f0fccc3cf30ffcc3fcf0f
noncomputable def c1160trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13071) c1160trrrl c1160trrrr
noncomputable def c1160trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258063) c1160trrl c1160trrr
noncomputable def c1160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262130) c1160trl c1160trr
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 7 3 2 0x3f3f30fcc00), c1160t⟩
theorem c1160tllll_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tllll.values = true := by
  decide +kernel
theorem c1160tlllr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tlllr.values = true := by
  decide +kernel
theorem c1160tlll_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c1160tllll c1160tlllr (by decide +kernel) c1160tllll_closed c1160tlllr_closed
theorem c1160tllrl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tllrl.values = true := by
  decide +kernel
theorem c1160tllrr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tllrr.values = true := by
  decide +kernel
theorem c1160tllr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c1160tllrl c1160tllrr (by decide +kernel) c1160tllrl_closed c1160tllrr_closed
theorem c1160tll_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c1160tlll c1160tllr (by decide +kernel) c1160tlll_closed c1160tllr_closed
theorem c1160tlrll_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tlrll.values = true := by
  decide +kernel
theorem c1160tlrlr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tlrlr.values = true := by
  decide +kernel
theorem c1160tlrl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245964) c1160tlrll c1160tlrlr (by decide +kernel) c1160tlrll_closed c1160tlrlr_closed
theorem c1160tlrrl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tlrrl.values = true := by
  decide +kernel
theorem c1160tlrrr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tlrrr.values = true := by
  decide +kernel
theorem c1160tlrr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199873) c1160tlrrl c1160tlrrr (by decide +kernel) c1160tlrrl_closed c1160tlrrr_closed
theorem c1160tlr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c1160tlrl c1160tlrr (by decide +kernel) c1160tlrl_closed c1160tlrr_closed
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3084) c1160tll c1160tlr (by decide +kernel) c1160tll_closed c1160tlr_closed
theorem c1160trlll_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trlll.values = true := by
  decide +kernel
theorem c1160trllr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trllr.values = true := by
  decide +kernel
theorem c1160trll_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c1160trlll c1160trllr (by decide +kernel) c1160trlll_closed c1160trllr_closed
theorem c1160trlrl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trlrl.values = true := by
  decide +kernel
theorem c1160trlrr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trlrr.values = true := by
  decide +kernel
theorem c1160trlr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200498) c1160trlrl c1160trlrr (by decide +kernel) c1160trlrl_closed c1160trlrr_closed
theorem c1160trl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c1160trll c1160trlr (by decide +kernel) c1160trll_closed c1160trlr_closed
theorem c1160trrll_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trrll.values = true := by
  decide +kernel
theorem c1160trrlr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trrlr.values = true := by
  decide +kernel
theorem c1160trrl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c1160trrll c1160trrlr (by decide +kernel) c1160trrll_closed c1160trrlr_closed
theorem c1160trrrl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trrrl.values = true := by
  decide +kernel
theorem c1160trrrr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trrrr.values = true := by
  decide +kernel
theorem c1160trrr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13071) c1160trrrl c1160trrrr (by decide +kernel) c1160trrrl_closed c1160trrrr_closed
theorem c1160trr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258063) c1160trrl c1160trrr (by decide +kernel) c1160trrl_closed c1160trrr_closed
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262130) c1160trl c1160trr (by decide +kernel) c1160trl_closed c1160trr_closed
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 14913835237
noncomputable def c1161tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc033f0ccfc330f0000c300300c3c3f0f0
noncomputable def c1161tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333000cf0033fff00ffc33ff03ffc0000c
noncomputable def c1161tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1161tlll c1161tllr
noncomputable def c1161tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf030400c1c0304ffccc3f33cfccfff33f3ccf0f30f3cc00f33c0cc3c333f0ccc0f300fcc
noncomputable def c1161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196812) c1161tll c1161tlr
noncomputable def c1161trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff370fcdf3f37f3cdc0f37c3cd3cf340fcd
noncomputable def c1161trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc8f332fcccb03323ff37ffcd00ccbc332
noncomputable def c1161trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c1161trll c1161trlr
noncomputable def c1161trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcff3f3f3fcffcf3f03cff0f3f0fcfcff33c3ccfcf33fffcbf3f20ffcb3ff203ccfff33
noncomputable def c1161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c1161trl c1161trr
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1161t⟩
theorem c1161tlll_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tlll.values = true := by
  decide +kernel
theorem c1161tllr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tllr.values = true := by
  decide +kernel
theorem c1161tll_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1161tlll c1161tllr (by decide +kernel) c1161tlll_closed c1161tllr_closed
theorem c1161tlr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tlr.values = true := by
  decide +kernel
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196812) c1161tll c1161tlr (by decide +kernel) c1161tll_closed c1161tlr_closed
theorem c1161trll_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trll.values = true := by
  decide +kernel
theorem c1161trlr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trlr.values = true := by
  decide +kernel
theorem c1161trl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c1161trll c1161trlr (by decide +kernel) c1161trll_closed c1161trlr_closed
theorem c1161trr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trr.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c1161trl c1161trr (by decide +kernel) c1161trl_closed c1161trr_closed
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 17473835237
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cd3cf37f0cc00307c0c1fc3c3c00c000c300300c3c0f0cc
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcfc0f330fcfcff3f0cfc8f3f200cc8f332fcccbf3f2
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 21313835237
noncomputable def c1163tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14a780039b08dd40001430003800399000013c6f8914a5000050c000000006014a50000180ba940000601375000050c
noncomputable def c1163tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f59d66c13778e759b08dde39d66c14a78e759b04dde000e6c237780039b0001e39d66c2ea78e759b0
noncomputable def c1163tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206058883504) c1163tllll c1163tlllr
noncomputable def c1163tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x151bcf1be444dd53c6f9123754f1be44026f3c6f9114a54f1be44ba9f59d66c1377d6759b08ddf59d66c2ea54f1be44
noncomputable def c1163tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26e39d55314a50e7554cba9439d553151b800354c5294000d532ea5000354c026e000d532f1b800354c
noncomputable def c1163tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237280333380) c1163tllrl c1163tllrr
noncomputable def c1163tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1419443132848) c1163tlll c1163tllr
noncomputable def c1163tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23750073554bc6f59d55314a500735544dd401cd55009bd67554cbc6e39d55314a5567554cba9559d553151bd67554c
noncomputable def c1163tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbf3d3aceb801cf4eb3ae0573d3aceb815cf0073ae04dd53acd5523754eb3554073c01ceb82fcf0073ae0
noncomputable def c1163tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1418763908436) c1163tlrll c1163tlrlr
noncomputable def c1163tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4df959e3db14ae5678f6cbab959e3db237e0e78f6c52b839e3db2eae0e78f6c4df839e3db000e5678f6c
noncomputable def c1163tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xba9401cf0f63750003629529401cf0f6ea500036290000000c8040000073c1d5294000d8a53750003629
noncomputable def c1163tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2439095226220) c1163tlrrl c1163tlrrr
noncomputable def c1163tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3773271916) c1163tlrl c1163tlrr
noncomputable def c1163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1450506147148) c1163tll c1163tlr
noncomputable def c1163trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23754eb3c3d52953acf0f6ea54eb3c3d4dd53acf0f6f1b8073c3d8dd401cf0f409b8073c3d546e01cf0f40004eb3c3d
noncomputable def c1163trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3959d59e537e0e756798df839d59e54ae0e75679546f3acf0f6f1bceb3c3d003839d59e6eae0e75679
noncomputable def c1163trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41824238653) c1163trlll c1163trllr
noncomputable def c1163trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9b806c7aaba9401b1ea9375006c7aa8dd401b1ea80000064382bab959d59e537e56756798df959d59e54a5006c7aa
noncomputable def c1163trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x52a33acef8a3788073be200133acef8aea88073be2bc6e01b1ea80048073be252a201cef893788073be2
noncomputable def c1163trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1450491430826) c1163trlrl c1163trlrr
noncomputable def c1163trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1421187962489) c1163trll c1163trlr
noncomputable def c1163trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x151bceac7f24dd53ab1fca3754eac7f2026f3ab1fc94a54eac7f24de33acef8a378ceb3be200013ab1fcaea54eac7f2
noncomputable def c1163trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x546e39e22ae3750e788ab026e39e22aeea50e788ab000039e120c0005678483529439e22ad3750e788ab
noncomputable def c1163trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237279877106) c1163trrll c1163trrlr
noncomputable def c1163trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1239e377d51bd6788abbc6f59e22ae37556788ab529559e22aeea556788ab4dd559e22ac09bd6788ab
noncomputable def c1163trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8de359e377eea8d678ddf4de359e377c004d678ddfbaa239e377d3788e78ddf8de239e377d4a8d678ddf
noncomputable def c1163trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1419636084191) c1163trrrl c1163trrrr
noncomputable def c1163trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237212555435) c1163trrl c1163trrr
noncomputable def c1163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206409829346) c1163trl c1163trr
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1337077480509) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xacf039e2b3a8e759d6601cc0018000), (unpackWindows 18 3 5 0x237e26fcbab8a57000e5e37546e04de378a6f1baa2a54637526eaba94a5280048000), c1163t⟩
theorem c1163tllll_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tllll.values = true := by
  decide +kernel
theorem c1163tlllr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tlllr.values = true := by
  decide +kernel
theorem c1163tlll_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206058883504) c1163tllll c1163tlllr (by decide +kernel) c1163tllll_closed c1163tlllr_closed
theorem c1163tllrl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tllrl.values = true := by
  decide +kernel
theorem c1163tllrr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tllrr.values = true := by
  decide +kernel
theorem c1163tllr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237280333380) c1163tllrl c1163tllrr (by decide +kernel) c1163tllrl_closed c1163tllrr_closed
theorem c1163tll_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1419443132848) c1163tlll c1163tllr (by decide +kernel) c1163tlll_closed c1163tllr_closed
theorem c1163tlrll_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tlrll.values = true := by
  decide +kernel
theorem c1163tlrlr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tlrlr.values = true := by
  decide +kernel
theorem c1163tlrl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1418763908436) c1163tlrll c1163tlrlr (by decide +kernel) c1163tlrll_closed c1163tlrlr_closed
theorem c1163tlrrl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tlrrl.values = true := by
  decide +kernel
theorem c1163tlrrr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tlrrr.values = true := by
  decide +kernel
theorem c1163tlrr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2439095226220) c1163tlrrl c1163tlrrr (by decide +kernel) c1163tlrrl_closed c1163tlrrr_closed
theorem c1163tlr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3773271916) c1163tlrl c1163tlrr (by decide +kernel) c1163tlrl_closed c1163tlrr_closed
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1450506147148) c1163tll c1163tlr (by decide +kernel) c1163tll_closed c1163tlr_closed
theorem c1163trlll_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trlll.values = true := by
  decide +kernel
theorem c1163trllr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trllr.values = true := by
  decide +kernel
theorem c1163trll_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41824238653) c1163trlll c1163trllr (by decide +kernel) c1163trlll_closed c1163trllr_closed
theorem c1163trlrl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trlrl.values = true := by
  decide +kernel
theorem c1163trlrr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trlrr.values = true := by
  decide +kernel
theorem c1163trlr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1450491430826) c1163trlrl c1163trlrr (by decide +kernel) c1163trlrl_closed c1163trlrr_closed
theorem c1163trl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1421187962489) c1163trll c1163trlr (by decide +kernel) c1163trll_closed c1163trlr_closed
theorem c1163trrll_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trrll.values = true := by
  decide +kernel
theorem c1163trrlr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trrlr.values = true := by
  decide +kernel
theorem c1163trrl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237279877106) c1163trrll c1163trrlr (by decide +kernel) c1163trrll_closed c1163trrlr_closed
theorem c1163trrrl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trrrl.values = true := by
  decide +kernel
theorem c1163trrrr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trrrr.values = true := by
  decide +kernel
theorem c1163trrr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1419636084191) c1163trrrl c1163trrrr (by decide +kernel) c1163trrrl_closed c1163trrrr_closed
theorem c1163trr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237212555435) c1163trrl c1163trrr (by decide +kernel) c1163trrl_closed c1163trrr_closed
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206409829346) c1163trl c1163trr (by decide +kernel) c1163trl_closed c1163trr_closed
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1337077480509) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 8513835257
noncomputable def c1164tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0c3fc3ff00033f3033c3c3000c0c303cc3cf0
noncomputable def c1164tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc340cdc3073c1c034301cc04001f333fccc0040c1
noncomputable def c1164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1164tll c1164tlr
noncomputable def c1164trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf3230cbc320cc8fcdff343cd3337ccdcf34032
noncomputable def c1164trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cf33fccc30f30cfc33f3c8ff2ffc8333
noncomputable def c1164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1164trl c1164trr
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1164t⟩
theorem c1164tll_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tll.values = true := by
  decide +kernel
theorem c1164tlr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tlr.values = true := by
  decide +kernel
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1164tll c1164tlr (by decide +kernel) c1164tll_closed c1164tlr_closed
theorem c1164trl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164trl.values = true := by
  decide +kernel
theorem c1164trr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164trr.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1164trl c1164trr (by decide +kernel) c1164trl_closed c1164trr_closed
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 9793835257
noncomputable def c1165tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cccff33c0c3fc3ff0fc33f3033c3c3000c0c303cc3cf0
noncomputable def c1165tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd333730d3037c0d03373c100340c1c007301c30700d
noncomputable def c1165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1165tll c1165tlr
noncomputable def c1165trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf23fcbf320cc8f3233c803230c8fcd0f373cdff37c32
noncomputable def c1165trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303fc0f0c3cf33fccfc3300ccc330ccc00f
noncomputable def c1165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1165trl c1165trr
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1165t⟩
theorem c1165tll_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tll.values = true := by
  decide +kernel
theorem c1165tlr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tlr.values = true := by
  decide +kernel
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1165tll c1165tlr (by decide +kernel) c1165tll_closed c1165tlr_closed
theorem c1165trl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165trl.values = true := by
  decide +kernel
theorem c1165trr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165trr.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1165trl c1165trr (by decide +kernel) c1165trl_closed c1165trr_closed
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 21313835257
noncomputable def c1166tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cccffc3c0cfc30cf0f3c3f3000c3c3003c0ff0
noncomputable def c1166tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30dcc373c1003700d03070c1ff33001cc043c1
noncomputable def c1166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1166tll c1166tlr
noncomputable def c1166trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc8cf2f0c83323cc8fcdff343cd3337ccdcf34c32
noncomputable def c1166trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcf33fccc33f30cfc333fcbff200cc333
noncomputable def c1166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1166trl c1166trr
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1166t⟩
theorem c1166tll_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tll.values = true := by
  decide +kernel
theorem c1166tlr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tlr.values = true := by
  decide +kernel
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1166tll c1166tlr (by decide +kernel) c1166tll_closed c1166tlr_closed
theorem c1166trl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166trl.values = true := by
  decide +kernel
theorem c1166trr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166trr.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1166trl c1166trr (by decide +kernel) c1166trl_closed c1166trr_closed
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 22593835257
noncomputable def c1167tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf333ff0f033f0c33c3cf000c3c30fcc0ff0
noncomputable def c1167tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333730d03370cdc3073c1c007301030700d
noncomputable def c1167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1167tll c1167tlr
noncomputable def c1167trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c83323ccbf32ff34c320f373cd3f37c32
noncomputable def c1167trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff330cfcf3ff0cc3333fcbff230ccf33
noncomputable def c1167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1167trl c1167trr
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1167t⟩
theorem c1167tll_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tll.values = true := by
  decide +kernel
theorem c1167tlr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tlr.values = true := by
  decide +kernel
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1167tll c1167tlr (by decide +kernel) c1167tll_closed c1167tlr_closed
theorem c1167trl_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167trl.values = true := by
  decide +kernel
theorem c1167trr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167trr.values = true := by
  decide +kernel
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1167trl c1167trr (by decide +kernel) c1167trl_closed c1167trr_closed
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 840235277
noncomputable def c1168tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0337000100307f00c000c330300c3c0f0cc
noncomputable def c1168tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cccf333fcccc33f2f00c80332fc3cbc00e
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1168t⟩
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tl.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tr.values = true := by
  decide +kernel
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 843435277
noncomputable def c1169tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc3c033f00c3c33030f0000c03030cc0c330f0
noncomputable def c1169tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c032c0f37c3cdc00cbc0cdc030400cdc033403cd
noncomputable def c1169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1169tll c1169tlr
noncomputable def c1169trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00e0cfcb33f2fcfcb30f2c0ccbc3320c3cbf0f2
noncomputable def c1169trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff33c3ccfcf333fccff333c0ccfc3333cccc0f33
noncomputable def c1169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c1169trl c1169trr
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1169t⟩
theorem c1169tll_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tll.values = true := by
  decide +kernel
theorem c1169tlr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tlr.values = true := by
  decide +kernel
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1169tll c1169tlr (by decide +kernel) c1169tll_closed c1169tlr_closed
theorem c1169trl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169trl.values = true := by
  decide +kernel
theorem c1169trr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169trr.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c1169trl c1169trr (by decide +kernel) c1169trl_closed c1169trr_closed
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 869035277
noncomputable def c1170t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cccf333fcccc33f200ccbf0f2f00f803cd00307c0cdfc0300030cc0c030f03c333c032
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1170t⟩
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170t.values = true := by
  decide +kernel
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 872235277
noncomputable def c1171t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc03320cfcbc03ecc00400c1000c030f03c33003cd
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c1171t⟩
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171t.values = true := by
  decide +kernel
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 888235277
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9b800d729000001cf07400035dbf258dd4000f07409b81aee6c0000000c80795e0003c1dbf2a00038d2f1b800050c000e000e642bc3800018000000000602ea38000180ac6e000143009b800354c
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbc6e01e22aefca80788f30000edf920c004b5dbbfa000039e120eb1b80788ab8de2000ef8800481aeddee562000ef89375000068ee5780000e0800000643824df80036ae80048073be2
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2436588635010) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1aed8073035c00340018000), (unpackWindows 11 3 5 0x9bf395e5e37ac6e04defcac6f1e5631ba80048000), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2436588635010) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 891435277
noncomputable def c1173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3400c1f0337f00c000c330300c3c0f0cc
noncomputable def c1173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cccf333fcccc33f200cc8f0f2fc3cbc03e
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1173t⟩
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tl.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tr.values = true := by
  decide +kernel
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 3393835297
noncomputable def c1174tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x40c1f033cccff33cf03fc3c3000c0c3033c3ff0
noncomputable def c1174tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff37ccd0f373cd03370cd0f073c10034ccd
noncomputable def c1174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1174tll c1174tlr
noncomputable def c1174trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff200cccf2f3c8ff2ccc8f32c0c8c320ccbf32
noncomputable def c1174trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f30f3c3ff0ffccf00f0ccf3333ccc30f
noncomputable def c1174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1174trl c1174trr
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1174t⟩
theorem c1174tll_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tll.values = true := by
  decide +kernel
theorem c1174tlr_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tlr.values = true := by
  decide +kernel
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1174tll c1174tlr (by decide +kernel) c1174tll_closed c1174tlr_closed
theorem c1174trl_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174trl.values = true := by
  decide +kernel
theorem c1174trr_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174trr.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1174trl c1174trr (by decide +kernel) c1174trl_closed c1174trr_closed
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 4673835297
noncomputable def c1175tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcdc033400c13c333f0ccc030730f00c030f030000c030300c3c0f00c
noncomputable def c1175tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cc800f200ccb033230ccbc3cdc00cb03cdcc33403cd30f373032
noncomputable def c1175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1175tll c1175tlr
noncomputable def c1175trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccfc333f00cc0333c0cccf3f2fcfc833f20c3cb30f2ccfc8c033
noncomputable def c1175trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c3fc30ff003c030fc0c3f3f333fccfcf33c3ccccf330fccfff33
noncomputable def c1175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c1175trl c1175trr
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1175t⟩
theorem c1175tll_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tll.values = true := by
  decide +kernel
theorem c1175tlr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tlr.values = true := by
  decide +kernel
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1175tll c1175tlr (by decide +kernel) c1175tll_closed c1175tlr_closed
theorem c1175trl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175trl.values = true := by
  decide +kernel
theorem c1175trr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175trr.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c1175trl c1175trr (by decide +kernel) c1175trl_closed c1175trr_closed
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 8513835297
noncomputable def c1176t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf303c030f03ccc03320cfcbc00f0c334f0cc003040c30000c0f0300c3c003cd
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0ccc00), (unpackWindows 3 3 2 0xf0c0), c1176t⟩
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176t.values = true := by
  decide +kernel
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 12353835297
noncomputable def c1177tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x27f6d7676009ff6739d8027faece76009a800354400000000602aff8000180000e000e24009fce739d8
noncomputable def c1177tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x190e08004ebb3b7d00136d76df4004ce73b7d0000000c8040000071b1d4d5e000edf4004f673b7d
noncomputable def c1177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42831032032) c1177tll c1177tlr
noncomputable def c1177trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1db6920c0000e3648300013b6920c004ebb6fea001201c6b68004ce76fea0013d9dbfa8004db58fea
noncomputable def c1177trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x123b6b15c09a800c7ab026a01db4fc0006bb6d274d54000183c0004e76d270001d9db49c0005b58d27
noncomputable def c1177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 112305283) c1177trl c1177trr
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329158164402) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5b5d1db56d635db76769cec01db5d9f6739ce601c40018000), (unpackWindows 4 3 5 0x26a9abc0048000), c1177t⟩
theorem c1177tll_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tll.values = true := by
  decide +kernel
theorem c1177tlr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tlr.values = true := by
  decide +kernel
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42831032032) c1177tll c1177tlr (by decide +kernel) c1177tll_closed c1177tlr_closed
theorem c1177trl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trl.values = true := by
  decide +kernel
theorem c1177trr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trr.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 112305283) c1177trl c1177trr (by decide +kernel) c1177trl_closed c1177trr_closed
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329158164402) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 14913835297
noncomputable def c1178tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333ff03033c0c33c3cf000c0c30f0c0ff0
noncomputable def c1178tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cd03370cdff300c1c304ccd
noncomputable def c1178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1178tll c1178tlr
noncomputable def c1178trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcf23fcbff23ccbf3230c8332ccc8cf2
noncomputable def c1178trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcf3ffcff0ffc0fc33fccccf33fccf33f
noncomputable def c1178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1178trl c1178trr
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1178t⟩
theorem c1178tll_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tll.values = true := by
  decide +kernel
theorem c1178tlr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tlr.values = true := by
  decide +kernel
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1178tll c1178tlr (by decide +kernel) c1178tll_closed c1178tlr_closed
theorem c1178trl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178trl.values = true := by
  decide +kernel
theorem c1178trr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178trr.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1178trl c1178trr (by decide +kernel) c1178trl_closed c1178trr_closed
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 17473835297
noncomputable def c1179tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd0030430cdcc334f00c000c0f0300c3c0f0cc
noncomputable def c1179tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33f03ccfc03f00cfc33f200cc830f2cc3cbc033
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c1179t⟩
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tl.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tr.values = true := by
  decide +kernel
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 21313835297
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf04ffcc00304fccc3ffc0f0cc3cf30f3f03f3c033f0033c000300c3c0f0f00f3c03ff0
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cffff33ffc3fff3cffc03f03cffc0ff0ffc80f320cfc83fcd0cf340fcd00cc80f33
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 833835337
noncomputable def c1181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccccf23fc83cdff300c10ccbf0cf030f0c003003033c0ff03033ccc
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1181t⟩
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  decide +kernel
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 2113835357
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff33f0cf330ff000c033033c3c0c
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cff20ccc3323034f0d0f34cf2
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 8513835357
noncomputable def c1183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cff20ccc3323c343cd33c80c1f333fccf03003033c0ff0fc30c0d
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1183t⟩
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  decide +kernel
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 9793835357
noncomputable def c1184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x7f0cf333fcc33c0ff000c0c303cc3c0c
noncomputable def c1184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf23fc83330f340323034f0d0334332
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1184t⟩
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tl.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tr.values = true := by
  decide +kernel
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 11073835357
noncomputable def c1185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307f0cf333fcc33c0ff000c0c303cc3c0c
noncomputable def c1185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33c8ff20ccc0323c340cd0f34332
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1185t⟩
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tl.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tr.values = true := by
  decide +kernel
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 21313835357
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1fc33cccff30ff000c00f033c3c0c
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff20ccc3323034f0d0f34cf2
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 22593835357
noncomputable def c1187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff20ccc3323c343cd33c80c1f333fccf03003033c0ff0fc30c0d
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1187t⟩
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  decide +kernel
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 23873835357
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xdff300c1fc33c0c3c33cccffc3cf03fc3f3000c3c3033c0c0c
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f00cccf23fc83333cc8c320cc83cd3c34ccd3f340f2
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 837035377
noncomputable def c1189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff333f03fc3c0cc3c0cf000c303003c03f0
noncomputable def c1189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e0cccff2303830e0f3433233043c13f04cf2
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1189t⟩
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tl.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tr.values = true := by
  decide +kernel
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 843435377
noncomputable def c1190tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cd0033700cd00304f0ccfc33300c13c03330f0cc0333030000c030300c3c3f00c
noncomputable def c1190tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f2f03c830f2f0ccb033230cc8c0f2f00cb0032300c8c3cd00f3703cdf0f340332
noncomputable def c1190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c1190tll c1190tlr
noncomputable def c1190trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f30eccc38f30efc03b300e3c038330ef003bf3f23003b33f2fc3c833f23cfc8300e
noncomputable def c1190trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff33cfcccff33f3ccf0f3333ccc3f33fcccf33333cccfc333c0cccc3330cccc0f33
noncomputable def c1190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c1190trl c1190trr
noncomputable def c1190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1190tl c1190tr
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1190t⟩
theorem c1190tll_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tll.values = true := by
  decide +kernel
theorem c1190tlr_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tlr.values = true := by
  decide +kernel
theorem c1190tl_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c1190tll c1190tlr (by decide +kernel) c1190tll_closed c1190tlr_closed
theorem c1190trl_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190trl.values = true := by
  decide +kernel
theorem c1190trr_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190trr.values = true := by
  decide +kernel
theorem c1190tr_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c1190trl c1190trr (by decide +kernel) c1190trl_closed c1190trr_closed
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1190tl c1190tr (by decide +kernel) c1190tl_closed c1190tr_closed
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 853035377
noncomputable def c1191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33c0cfc33ccc33c0ff000c0c303cc000c
noncomputable def c1191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333fc8c0e3c3833203343cd00c8cf2
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1191t⟩
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tl.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tr.values = true := by
  decide +kernel
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 859435377
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307f0cf333fcc33c0ff000c0c303cc3c0c
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330038c0e3c38cf20f340320cc8ff2
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 872235377
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307fccf007c0c00c0cf03fc3ccc
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc3e3cf8cf2ff043cd0cc8ff2
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 885035377
noncomputable def c1194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccc3e3cf8cf20f343323fcbfcc0333cccf03003033c0ff0fc300c1
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1194t⟩
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  decide +kernel
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 888235377
noncomputable def c1195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccc3e3cf8cf20f343323fc80c1f333fccf03003033c0ff0fc300cd
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1195t⟩
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  decide +kernel
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 891435377
noncomputable def c1196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300c13333ccc3f33c0c3c30ff000c0cf03033f0c
noncomputable def c1196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0cccc3e0cf8f3e0fc8ff20cc80f233c803e
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1196t⟩
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  decide +kernel
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 8513835397
noncomputable def c1197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcc0307f0c0033c0cf333cf03fc3f3000c3c3033c3ff0
noncomputable def c1197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf0f00cc333303cf3233c8c320f34fcd0cc8ff2
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1197t⟩
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tl.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tr.values = true := by
  decide +kernel
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 9793835397
noncomputable def c1198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc1ff30001fc33ff0f033cccf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f303c30f00cccf23fc83330cc803230c83cd0334ccd3f34f32
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1198t⟩
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tl.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tr.values = true := by
  decide +kernel
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 21313835397
noncomputable def c1199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc33330fccf20f343323fcbfcc0333cccf03003033c0ff0fc300c1
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1199t⟩
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  decide +kernel
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 22593835397
noncomputable def c1200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc33330fccf20f343323fc80c1f333fccf03003033c0ff0fc300cd
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1200t⟩
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  decide +kernel
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 8513835437
noncomputable def c1201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf3cfc30f3ff000f3c3cf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0ccccf23fc830fff343cd3f34ccd03040cdf334332
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1201t⟩
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tl.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tr.values = true := by
  decide +kernel
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 9793835437
noncomputable def c1202tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c1202tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0034c0df034001fcf3cfcfff00c1
noncomputable def c1202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1202tll c1202tlr
noncomputable def c1202trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf230c83323ccbfcdf3343cd3f34032
noncomputable def c1202trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0f00cc333003fc0f
noncomputable def c1202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1202trl c1202trr
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1202t⟩
theorem c1202tll_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tll.values = true := by
  decide +kernel
theorem c1202tlr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tlr.values = true := by
  decide +kernel
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1202tll c1202tlr (by decide +kernel) c1202tll_closed c1202tlr_closed
theorem c1202trl_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202trl.values = true := by
  decide +kernel
theorem c1202trr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202trr.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1202trl c1202trr (by decide +kernel) c1202trl_closed c1202trr_closed
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 21313835437
noncomputable def c1203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfc03f0cfc3cf0c3cf0f3f3c3fc0cf0f3c3f3000c3c3003c3ff0
noncomputable def c1203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0ccccf23fc833fff343cd3f34ccd03043c1f334332
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1203t⟩
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tl.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tr.values = true := by
  decide +kernel
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 22593835437
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00c1f0f3f3cf3f3cf03fc3f3000c3c3033c3ff0
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f3fc83330cfffcd0cc83cd3337ccd3f34cf2
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 3393835457
noncomputable def c1205tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc0f0fcfcfc03ff03ffc3f0f00cfc030f0000c3f0303c3c0f3f0
noncomputable def c1205tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f07f00df0f040fc133f07c0c100f0400c13fff3c00130304c3c1
noncomputable def c1205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c1205tll c1205tlr
noncomputable def c1205trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc833323ff37ffcd3c0cbf3cd03f3433cdfc33403cd3cf343fcd
noncomputable def c1205trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3cff0f0cc3cf30f03c3c3ff203cccff3203cc83f320cfc8f00f
noncomputable def c1205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c1205trl c1205trr
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1205t⟩
theorem c1205tll_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tll.values = true := by
  decide +kernel
theorem c1205tlr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tlr.values = true := by
  decide +kernel
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c1205tll c1205tlr (by decide +kernel) c1205tll_closed c1205tlr_closed
theorem c1205trl_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205trl.values = true := by
  decide +kernel
theorem c1205trr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205trr.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c1205trl c1205trr (by decide +kernel) c1205trl_closed c1205trr_closed
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 12353835457
noncomputable def c1206tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc0f0fc0f3c0fcf03cfc0ff300c3c0fc30000c0f0303ccc0f0f0
noncomputable def c1206tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccdff337ff0d0c337f0cdfc037fc0d3cff0fffc00307f30d
noncomputable def c1206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64764) c1206tll c1206tlr
noncomputable def c1206trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f20ffc803320ccc83f32fff3430320cf37f3cd0ff343c32
noncomputable def c1206trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3fc3cfc0f00c3cf30f0c03cf00f030cc0f330003c3c0f
noncomputable def c1206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1206trl c1206trr
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1206t⟩
theorem c1206tll_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tll.values = true := by
  decide +kernel
theorem c1206tlr_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tlr.values = true := by
  decide +kernel
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64764) c1206tll c1206tlr (by decide +kernel) c1206tll_closed c1206tlr_closed
theorem c1206trl_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206trl.values = true := by
  decide +kernel
theorem c1206trr_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206trr.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1206trl c1206trr (by decide +kernel) c1206trl_closed c1206trr_closed
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 14913835457
noncomputable def c1207tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff00cfc0f3f0fcfc0f0f0000c3f0300c3c3f0f0
noncomputable def c1207tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc337f00d3c334fffcfffc0f0fc3cff000c1
noncomputable def c1207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1207tll c1207tlr
noncomputable def c1207trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc8ffcdfff340fcd0cf34f3cdfcf343fcd
noncomputable def c1207trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfc0f3f0fcfc333f0ffc80f333c0fcf33f
noncomputable def c1207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1207trl c1207trr
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1207t⟩
theorem c1207tll_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tll.values = true := by
  decide +kernel
theorem c1207tlr_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tlr.values = true := by
  decide +kernel
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1207tll c1207tlr (by decide +kernel) c1207tll_closed c1207tlr_closed
theorem c1207trl_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207trl.values = true := by
  decide +kernel
theorem c1207trr_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207trr.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1207trl c1207trr (by decide +kernel) c1207trl_closed c1207trr_closed
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 21313835457
noncomputable def c1208tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfc003f030fc3c3f033f0000c000f00c3c03ff0
noncomputable def c1208tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f037f00d0f034300d3fff000c100f04f00d
noncomputable def c1208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c1208tll c1208tlr
noncomputable def c1208trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3203f37ffcd00cc803cd3cc34ff0dfc337f3cd
noncomputable def c1208trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfc3c3f3ccfc303f0ffc80f33000fcf03f
noncomputable def c1208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1208trl c1208trr
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261133) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1208t⟩
theorem c1208tll_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tll.values = true := by
  decide +kernel
theorem c1208tlr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tlr.values = true := by
  decide +kernel
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c1208tll c1208tlr (by decide +kernel) c1208tll_closed c1208tlr_closed
theorem c1208trl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208trl.values = true := by
  decide +kernel
theorem c1208trr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208trr.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1208trl c1208trr (by decide +kernel) c1208trl_closed c1208trr_closed
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261133) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 22593835457
noncomputable def c1209tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc0d003040cc1fc034f0fc000c030f00f3c0fcfc
noncomputable def c1209tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcf03f3f0fc33f20c33403cd00cc80f33
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258829) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1209t⟩
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tl.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tr.values = true := by
  decide +kernel
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258829) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 872235477
noncomputable def c1210t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03e03ccc03320cfc8f03efc00400c1000c030f03c3f003cd
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1210t⟩
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210t.values = true := by
  decide +kernel
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 885035477
noncomputable def c1211t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3300cc833f2fc0f800c1000c030f03c3f003cd
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1211t⟩
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211t.values = true := by
  decide +kernel
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 891435477
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc80ff20030403cd00cc8f3fc0fff0f0fc000c030f00cff0fffc
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffe03ccc0ffe0fff8fffe0cff8f3fefc0f8f0fefc3fbf3fe
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 3393835497
noncomputable def c1213tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc007c3cf3f3ffcf3c0ff000c3c3033c3ff0
noncomputable def c1213tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cdc0370cdc3043c1cf04ccd
noncomputable def c1213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1213tll c1213tlr
noncomputable def c1213trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cfcf23fcbff23ccbf3230cbc320cc8cf2
noncomputable def c1213trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33fc0f0cccf33fccc30f
noncomputable def c1213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1213trl c1213trr
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1213t⟩
theorem c1213tll_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tll.values = true := by
  decide +kernel
theorem c1213tlr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tlr.values = true := by
  decide +kernel
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1213tll c1213tlr (by decide +kernel) c1213tll_closed c1213tlr_closed
theorem c1213trl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213trl.values = true := by
  decide +kernel
theorem c1213trr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213trr.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1213trl c1213trr (by decide +kernel) c1213trl_closed c1213trr_closed
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
