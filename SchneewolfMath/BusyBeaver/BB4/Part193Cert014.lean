import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c1215M : Machine 4 := unpackMachine4 3893031297
noncomputable def c1215tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf0cc3c00cf0c33c3c0f0000c03030303c030f0
noncomputable def c1215tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0c0fc0c3f0f0fc3fcf00f3c33cf03f3c003f0
noncomputable def c1215tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249072) c1215tllll c1215tlllr
noncomputable def c1215tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0f3fc03ff0cffc30ff03cfc3f3f003fc0cff0
noncomputable def c1215tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf333cccc0f3330ccc0c33330cc03330cccc
noncomputable def c1215tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1215tllrl c1215tllrr
noncomputable def c1215tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c1215tlll c1215tllr
noncomputable def c1215tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfcc03f330fcc33f30f3ccff33033ccccf33f3cc
noncomputable def c1215tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc403f1c0fc400f1cff30ffccfff3300f1
noncomputable def c1215tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c1215tlrll c1215tlrlr
noncomputable def c1215tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff1c3fc4cff1f3fc7f3f10cfc733f13cfc40ff1
noncomputable def c1215tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f3703cd30f3700cd3ffc7fff10033403cd
noncomputable def c1215tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c1215tlrrl c1215tlrrr
noncomputable def c1215tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c1215tlrl c1215tlrr
noncomputable def c1215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64716) c1215tll c1215tlr
noncomputable def c1215trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcd33f37cfcd0ff340fcdccf34f3cdfcf370fcd
noncomputable def c1215trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf32f0cc80f32c3ccb0332fff37003200cc8c332
noncomputable def c1215trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1215trlll c1215trllr
noncomputable def c1215trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff2c0fc8c3f2f0fcbff320fccb3f323fcc803f2
noncomputable def c1215trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfbfff2c00fb3ff233fcbcff20ffc8fff2
noncomputable def c1215trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c1215trlrl c1215trlrr
noncomputable def c1215trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249650) c1215trll c1215trlr
noncomputable def c1215trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfeffcf800fec03fb3f3e33cfbcf3e0fcf8ff3e
noncomputable def c1215trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfffbcffe0fffb0ffe00ffb03fe03ff8cffe
noncomputable def c1215trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199934) c1215trrll c1215trrlr
noncomputable def c1215trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccff3c3cc0cff033f0f0fffff8c00f03c3ccf0f
noncomputable def c1215trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f3f0fcf33f3fc3cf00f3f03cf30f3c0fcf
noncomputable def c1215trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249039) c1215trrrl c1215trrrr
noncomputable def c1215trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65534) c1215trrl c1215trrr
noncomputable def c1215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200510) c1215trl c1215trr
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1215t⟩
theorem c1215tllll_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tllll.values = true := by
  decide +kernel
theorem c1215tlllr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tlllr.values = true := by
  decide +kernel
theorem c1215tlll_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249072) c1215tllll c1215tlllr (by decide +kernel) c1215tllll_closed c1215tlllr_closed
theorem c1215tllrl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tllrl.values = true := by
  decide +kernel
theorem c1215tllrr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tllrr.values = true := by
  decide +kernel
theorem c1215tllr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1215tllrl c1215tllrr (by decide +kernel) c1215tllrl_closed c1215tllrr_closed
theorem c1215tll_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c1215tlll c1215tllr (by decide +kernel) c1215tlll_closed c1215tllr_closed
theorem c1215tlrll_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tlrll.values = true := by
  decide +kernel
theorem c1215tlrlr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tlrlr.values = true := by
  decide +kernel
theorem c1215tlrl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c1215tlrll c1215tlrlr (by decide +kernel) c1215tlrll_closed c1215tlrlr_closed
theorem c1215tlrrl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tlrrl.values = true := by
  decide +kernel
theorem c1215tlrrr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tlrrr.values = true := by
  decide +kernel
theorem c1215tlrr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c1215tlrrl c1215tlrrr (by decide +kernel) c1215tlrrl_closed c1215tlrrr_closed
theorem c1215tlr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c1215tlrl c1215tlrr (by decide +kernel) c1215tlrl_closed c1215tlrr_closed
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64716) c1215tll c1215tlr (by decide +kernel) c1215tll_closed c1215tlr_closed
theorem c1215trlll_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trlll.values = true := by
  decide +kernel
theorem c1215trllr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trllr.values = true := by
  decide +kernel
theorem c1215trll_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1215trlll c1215trllr (by decide +kernel) c1215trlll_closed c1215trllr_closed
theorem c1215trlrl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trlrl.values = true := by
  decide +kernel
theorem c1215trlrr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trlrr.values = true := by
  decide +kernel
theorem c1215trlr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c1215trlrl c1215trlrr (by decide +kernel) c1215trlrl_closed c1215trlrr_closed
theorem c1215trl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249650) c1215trll c1215trlr (by decide +kernel) c1215trll_closed c1215trlr_closed
theorem c1215trrll_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trrll.values = true := by
  decide +kernel
theorem c1215trrlr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trrlr.values = true := by
  decide +kernel
theorem c1215trrl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199934) c1215trrll c1215trrlr (by decide +kernel) c1215trrll_closed c1215trrlr_closed
theorem c1215trrrl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trrrl.values = true := by
  decide +kernel
theorem c1215trrrr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trrrr.values = true := by
  decide +kernel
theorem c1215trrr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249039) c1215trrrl c1215trrrr (by decide +kernel) c1215trrrl_closed c1215trrrr_closed
theorem c1215trr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65534) c1215trrl c1215trrr (by decide +kernel) c1215trrl_closed c1215trrr_closed
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200510) c1215trl c1215trr (by decide +kernel) c1215trl_closed c1215trr_closed
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 3896231297
noncomputable def c1216tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xf4214d66535854f3d66534d6074214d66535854f3c00d34d60f4210000d3580073c00d34d6001cf5994d35841c556653213000074d66501441c5400d321310707000003000000000000c010307000003000001c0003405074210000d358
noncomputable def c1216tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1d00034d6851d07135995954f41c4d6656550001d94d358f400070d34d63d7153c34d358f5c54f6534d63d71520000b7cc4741c0000d61d3d0700003587400004d6645017153d359b41f000000000c5011d03000035875c5484d66df31
noncomputable def c1216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 498418069983356) c1216tll c1216tlr
noncomputable def c1216trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x765358f420001c34d63d09c54f0d358f420074000d684c9071500b7cf2241c5566df3c8907154d35993e5483000002c380000003147020000166451c08740c000007020074166535a1553d05994d6853d07000001c0800004d35991e
noncomputable def c1216trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x153d04d359c6f715213599313c01d04d359c6754f40000070bd53d05995a172007400000303dc5480000cc4f54f4000d685c9520c4d359b660074000d685c8741c6534d55a1d07034d35568f41c0d34d55a3d07194d3556801d05995a172
noncomputable def c1216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 498419767807810) c1216trl c1216trr
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 373627798476421) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x4d66d35994d35966536534c34d30034c000b0000c0000), (unpackWindows 10 3 6 0x3d070741c41c5553d000741c54f1d031c5480001c0000), c1216t⟩
theorem c1216tll_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tll.values = true := by
  decide +kernel
theorem c1216tlr_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tlr.values = true := by
  decide +kernel
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 498418069983356) c1216tll c1216tlr (by decide +kernel) c1216tll_closed c1216tlr_closed
theorem c1216trl_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216trl.values = true := by
  decide +kernel
theorem c1216trr_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216trr.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 498419767807810) c1216trl c1216trr (by decide +kernel) c1216trl_closed c1216trr_closed
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 373627798476421) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 3969839297
noncomputable def c1217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c40cdc337ccc00c0c3033300f1
noncomputable def c1217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cf03fc0c303cfc8ff2ffcb303
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1217t⟩
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tl.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tr.values = true := by
  decide +kernel
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 4033839297
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3203cb0f103370cd3333ccc00c0c3030300f1
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f3033c0ff03ffcb0030fcb3f23fc8303
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 4097839297
noncomputable def c1219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80cdc334032f3300f100c0c3033330f1
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c0c3c30c00fcc0cf033fcbff20c0ff03
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1219t⟩
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tl.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 4225839297
noncomputable def c1220tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x49032813b94000e474003c6566b872ab2b363200000003281000e000dc50003c90371400000000601ca380001800000d9206000038e566b8
noncomputable def c1220tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1dcd8cacac077000050f01dcd92143c0770072b2b00008194e08ee559b2aa23b9566c6554ee5000038200000194e0800059b2403
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78436637) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1195872b3632b36401cacd8cacd6c91240c0018000), (unpackWindows 4 3 5 0x1dc77280038000), c1220t⟩
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220tl.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220tr.values = true := by
  decide +kernel
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78436637) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 4353839297
noncomputable def c1221tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb45a01d33a01688074464b5a201d11900768074ce8000e000dc52d168003cc8000000006010a38000180728e0000602d688003464
noncomputable def c1221tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x194e0ad688e99a358a140000e08ee50000382b5a201e68d40038e99a358a14000e874ee50003a1d05a201e68d41688e99a35
noncomputable def c1221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1221tll c1221tlr
noncomputable def c1221trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb450000143c00b0e998d205ac3a6634ad6b0e998d2000e3a69ae816b00798d2b5a201c9a881688e9a6a2b5a23a69a8ad6b00798d2
noncomputable def c1221trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb450000e54c00b5334b4705ad4cd2d1ed6b5334b47002c3cd2d1c16b0f34b4700014cd2c7ed140074d2b01dc01d34aed6b0f34b47
noncomputable def c1221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31943820559) c1221trl c1221trr
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 96771450530) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe9900f201d00018000), (unpackWindows 11 3 5 0x16b5816b0016b5a20b440771dca8a1568a00038000), c1221t⟩
theorem c1221tll_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tll.values = true := by
  decide +kernel
theorem c1221tlr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tlr.values = true := by
  decide +kernel
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1221tll c1221tlr (by decide +kernel) c1221tll_closed c1221tlr_closed
theorem c1221trl_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221trl.values = true := by
  decide +kernel
theorem c1221trr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221trr.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31943820559) c1221trl c1221trr (by decide +kernel) c1221trl_closed c1221trr_closed
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 96771450530) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 4417839297
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xee5000038200000194e08ee5000381d00243856174009561585d04ae01c2b8012bc2b0ae000000000601ca38000180000e000dc500000003281
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x10ac312c000430c91f01dc01c30ac0038e1863b00010c2100c000561840300255862ec800021084030001842100c077000050f
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2430700466) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1586070c56151c2b0ac00384308c21084200018000), (unpackWindows 5 3 5 0x1201dc77280038000), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2430700466) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 4673839297
noncomputable def c1223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c803230c8ccd03370cdf3340f13333ccc303003030c3c30f0330f1
noncomputable def c1223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3f00f3ccff330c3c333ffcb033cfc8cf2f3c83f23fcb333
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1223t⟩
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tl.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tr.values = true := by
  decide +kernel
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 4737839297
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320fc80cdc334032f3300f100c0c3033330f1
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf3f3cf00fccccf333fcbff20ccff33
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 4993839297
noncomputable def c1225tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ccfcc3030cccc333330c000c030300cc30f30c
noncomputable def c1225tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf2033cb0cf2333cb00cd003c700f1003370032
noncomputable def c1225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c1225tll c1225tlr
noncomputable def c1225trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f230fcbc3f20cfc803f2cf3c8fcf2ff3cb03f2
noncomputable def c1225trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00f303cfc0f33003cc333fcfc80333c0ccfc333
noncomputable def c1225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1225trl c1225trr
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1225t⟩
theorem c1225tll_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tll.values = true := by
  decide +kernel
theorem c1225tlr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tlr.values = true := by
  decide +kernel
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c1225tll c1225tlr (by decide +kernel) c1225tll_closed c1225tlr_closed
theorem c1225trl_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225trl.values = true := by
  decide +kernel
theorem c1225trr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225trr.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1225trl c1225trr (by decide +kernel) c1225trl_closed c1225trr_closed
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 3905855297
noncomputable def c1226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff2c00f3f200c83f23fc80fd03c70f1333003030c0c0cf3330fd
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1226t⟩
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  decide +kernel
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 3969855297
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c40f1c3c4ccc00c0c303033ccc
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c00c3f200c80f2c3cb3f2
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 4033855297
noncomputable def c1228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff2c00f3f200c83f23fc80fd03c70f1333003030c0c0cf3330fd
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1228t⟩
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  decide +kernel
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 4097855297
noncomputable def c1229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4ccc00c0c303033ccc
noncomputable def c1229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c003c00cff200c83f2cfcbff2
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1229t⟩
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tl.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tr.values = true := by
  decide +kernel
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 4225855297
noncomputable def c1230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ccc03c70f13033c0c00c0c30f0c0ccc
noncomputable def c1230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c00c3f233f7cfd00cb3f2
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1230t⟩
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tl.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tr.values = true := by
  decide +kernel
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 4353855297
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ccc03c70f13033c0c00c0c30f0c0ccc
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cff2ffcb003f0c83f2f3f403230cb3f2
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 4417855297
noncomputable def c1232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0f103f70fd3333ccc00c0c3030300f1
noncomputable def c1232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0fc00cc03cfc8ff2ffcbc03
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1232t⟩
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tl.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tr.values = true := by
  decide +kernel
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 4545855297
noncomputable def c1233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff2c0cf3f200c83f23fc80fd03c70f1333003030c0c0cf3330fd
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1233t⟩
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  decide +kernel
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 4673855297
noncomputable def c1234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ccc03c70f13033c0c00c0c30f0c0ccc
noncomputable def c1234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cff2ffcb03330c83f233f7cfd00cb3f2
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1234t⟩
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  decide +kernel
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 4737855297
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4ccc00c0c303033ccc
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc33f0cfff20fcb3f23fcb033
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 4865855297
noncomputable def c1236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ccc03c70f1f3c0c0c00c0c3033c0ccc
noncomputable def c1236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cff2ffcb03300c83f2cff4ffdfff73f2
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1236t⟩
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tl.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tr.values = true := by
  decide +kernel
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 4993855297
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3300f1c3c7c0c00c0c303030ccc
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c0cc3f200c8cf2f3cb3f2
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 3848263297
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d30f40f1c3c403df330c3100c0c303333c31
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccec03c0cec338ccecfc8ff2c3f40320fcbff2
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 3851463297
noncomputable def c1239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f130f7ccc00c0c303333c31
noncomputable def c1239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc038ccef338ff200c83f2cfcbff2
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1239t⟩
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tl.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tr.values = true := by
  decide +kernel
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 3854663297
noncomputable def c1240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f130f7ccc00c0c303333c31
noncomputable def c1240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cccef338ff200c83f2cfcbff2
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1240t⟩
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tl.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tr.values = true := by
  decide +kernel
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 3867463297
noncomputable def c1241tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xee5000399d0000000ca05ca9800048d000f9842f40003e730bc001db9cc2f015348000281000f0cc2f000039730bc001da5cc2f00003800371400000000601ca380001803bb602c2f00076c330bc0
noncomputable def c1241tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x134e739cc104d30ce7304f34c339cc104d25ce7304134e619cc13cd39867304f349739cc104d202e7304134c330cc104d39cc3305d348005cc10001985e674003e6179b504d25cc3304f3480b9cc1
noncomputable def c1241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69302685) c1241tll c1241tlr
noncomputable def c1241trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ca9800582600010850e080006610a1e00000194e0807716179ed3b940000e08000661038200279cc1374009c3304dd01e70cc137400997304dd3ba602c1374009e6104dd01e65cc1374079e7304dd
noncomputable def c1241trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x77000050f00019cc2138003e73084e01dc5cc2138003e6106ba3b9402c2138000433084e01e79ce6098079c33982600279ce6098079973982600279866098009973982600270ce60980771610daa
noncomputable def c1241tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1024753113126) c1241trl c1241trr
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1044993252545) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x673986725ce730c80b9ce610cc0b986610016000140018000), (unpackWindows 8 3 5 0x3ba6e54c079801301dc77280038000), c1241t⟩
theorem c1241tll_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tll.values = true := by
  decide +kernel
theorem c1241tlr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tlr.values = true := by
  decide +kernel
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69302685) c1241tll c1241tlr (by decide +kernel) c1241tll_closed c1241tlr_closed
theorem c1241trl_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241trl.values = true := by
  decide +kernel
theorem c1241trr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241trr.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1024753113126) c1241trl c1241trr (by decide +kernel) c1241trl_closed c1241trr_closed
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1044993252545) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 3880263297
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c70f130f7ccc00c0c303333c31
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffc8cfef3fb3f2c3f40320fc8ff2
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 3883463297
noncomputable def c1243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc3c4c3df0f7cccf0c7c3000c0c3033300f1
noncomputable def c1243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec03fff2f0f8cfe0fcb3f2f3f4032f0c8ff2
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1243t⟩
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  decide +kernel
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 3886663297
noncomputable def c1244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f130f40fdf333c3100c0c3033300f1
noncomputable def c1244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33fbcfec03cff2c0c83f2cfcbff2
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1244t⟩
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tl.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tr.values = true := by
  decide +kernel
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 3893063297
noncomputable def c1245tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333ccffc0cccf3303f0cfc00f000c0c30c3c0ff0
noncomputable def c1245tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f4ff1ffc4c3dc3c43f1ff33c3103c73f1
noncomputable def c1245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1245tll c1245tlr
noncomputable def c1245trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc803e0fcb3f23fc8ffdfff43fd33f7cfdcff4032
noncomputable def c1245trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00f033f0cfcff8ffe33fbcfe0ffbffe
noncomputable def c1245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1245trl c1245trr
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1245t⟩
theorem c1245tll_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tll.values = true := by
  decide +kernel
theorem c1245tlr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tlr.values = true := by
  decide +kernel
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1245tll c1245tlr (by decide +kernel) c1245tll_closed c1245tlr_closed
theorem c1245trl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245trl.values = true := by
  decide +kernel
theorem c1245trr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245trr.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1245trl c1245trr (by decide +kernel) c1245trl_closed c1245trr_closed
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 3896263297
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd30f7c3d03f7c3103c4ccc00c0c30f3330f1
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fb00f3fcbff233f80320fc8ffd0ff73fdfff73f2
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 3845071297
noncomputable def c1247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c40fd03c70f133c70cc3330c3000c30300333ccc
noncomputable def c1247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00fcf38fceff3bff2303b3f200c83f23fc83ce
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1247t⟩
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tl.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tr.values = true := by
  decide +kernel
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 3851471297
noncomputable def c1248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff2303b3f2c0c83f23fcb0fdc3c40fdf33003030c0ccc03c4032
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1248t⟩
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  decide +kernel
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 3864271297
noncomputable def c1249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f40fd00f703d30f7ccc03c7c3000c0c3033330f1
noncomputable def c1249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b00f3fcbff2303bc320fc803233f7cfd30cb3f2
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1249t⟩
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tl.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tr.values = true := by
  decide +kernel
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 3867471297
noncomputable def c1250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f403203f70fd33f7ccc03c7c3000c0c3033330f1
noncomputable def c1250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec03c00ec038c0ecfc8ff230cbc320fcbff2
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1250t⟩
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tl.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tr.values = true := by
  decide +kernel
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 3870671297
noncomputable def c1251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc0e003cff20fcb3f2ffcb0fdc3c40fdf33003030c0ccc03c4032
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1251t⟩
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  decide +kernel
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 3877071297
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4ccc00c0c30f0c3ccc
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffc8c3ef0fb3f2f3f40320fc8ff2
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 3880271297
noncomputable def c1253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfdc3c7c3d03f7cccf0c7c3000c0c3033300f1
noncomputable def c1253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec03cc3ef0f8cfecfc8ff200cbc320fcbff2
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1253t⟩
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  decide +kernel
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 3883471297
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f103f70fd3333ccc00c0c30f0c00f1
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffc8c3ef0fb3f200cbc320fc8ff2
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 3893071297
noncomputable def c1255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3300f1c3c70cc00c0c300330ccc
noncomputable def c1255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc3e003cff200c83f2cfcbff2
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1255t⟩
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tl.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tr.values = true := by
  decide +kernel
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 3896271297
noncomputable def c1256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fffc8c3ecfc80320fc8ff203f40f1c3c4ccc00c0c30f3330fd
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1256t⟩
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  decide +kernel
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 3899471297
noncomputable def c1257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f7ccc00c0c3033300f1
noncomputable def c1257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c0fec3fbff20fcb3f23fc8c3e
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1257t⟩
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tl.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tr.values = true := by
  decide +kernel
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 3841879297
noncomputable def c1258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303fff2c03f3f2c0c83f23fcb0fdc3c40fdf33003030c0ccc03c4032
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1258t⟩
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  decide +kernel
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 3851495297
noncomputable def c1259tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf30cccf3303cccfc0ff000c0c300fc3ff0
noncomputable def c1259tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd3fc7ff103f43f1ff300f1c3c73f1
noncomputable def c1259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1259tll c1259tlr
noncomputable def c1259trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x338ff2ffc800e00c83f2cff4ffdfff73f2
noncomputable def c1259trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3ffce0f3b3ce3f3b00f
noncomputable def c1259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1259trl c1259trr
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1259t⟩
theorem c1259tll_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tll.values = true := by
  decide +kernel
theorem c1259tlr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tlr.values = true := by
  decide +kernel
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1259tll c1259tlr (by decide +kernel) c1259tll_closed c1259tlr_closed
theorem c1259trl_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259trl.values = true := by
  decide +kernel
theorem c1259trr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259trr.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1259trl c1259trr (by decide +kernel) c1259trl_closed c1259trr_closed
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 3867495297
noncomputable def c1260tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30cfcc33c303f0c3fc303c0c3f030000c03030cc0c03c30
noncomputable def c1260tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f0ccfc303f030fc3c3f00f3c33cf0ffcc030f0cc3c003f0
noncomputable def c1260tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c1260tllll c1260tlllr
noncomputable def c1260tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cccc3333ff03ffc3fff033fc3cff0fcfc00ff0c3fc03ff0
noncomputable def c1260tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccc3f3333cc3cf33f3cc30f33c3cccf33003ccc0f3033cc
noncomputable def c1260tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c1260tllrl c1260tllrr
noncomputable def c1260tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c1260tlll c1260tllr
noncomputable def c1260tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff1f3fc700f103fc70ff13ff33ffccf3f303fcccff3000f1
noncomputable def c1260tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fdfc3f7c0fd0c3f730fd003f700fdcffc4fff1fffc4c0fd
noncomputable def c1260tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1260tlrll c1260tlrlr
noncomputable def c1260tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fdf0ff7fcfd00ff703fd0f3f73cfdc33f4ccfdf33f4fcfd
noncomputable def c1260tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300cbfffd000cb00320fff73ffdc3ff4cffdf3ff4fffd
noncomputable def c1260tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1260tlrrl c1260tlrrr
noncomputable def c1260tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1260tlrl c1260tlrr
noncomputable def c1260tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c1260tll c1260tlr
noncomputable def c1260trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c323f0c8cc32f30c83c32fc0c80c320c0cb30323c0cb0c32
noncomputable def c1260trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f323fcc8cf32f3cc83f32f0cc80f3200ccb033230ccb0f32
noncomputable def c1260trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c1260trlll c1260trllr
noncomputable def c1260trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff23ffc8cff2f3fc83ff2f0fc80ff200fcb03f230fcb0ff2
noncomputable def c1260trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3038f00efc0380c0ef0038300e0003b000e3003b300e
noncomputable def c1260trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262130) c1260trlrl c1260trlrr
noncomputable def c1260trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c1260trll c1260trlr
noncomputable def c1260trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0ecfc3b0f0e33c3bcf0e3f03bfc0ef30383c0ecf0380f0e
noncomputable def c1260trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfcef3f3b03ce03f3b0fce0333b0cceffc3800cec033803ce
noncomputable def c1260trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65294) c1260trrll c1260trrlr
noncomputable def c1260trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0cf0333c00cfc033cc0cf3003ccc0fcff38ffcefff38cf0f
noncomputable def c1260trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f3c0fcfc3f3ccfcfc0f3cc3cf3333fcccf00f3fc3cf
noncomputable def c1260trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199887) c1260trrrl c1260trrrr
noncomputable def c1260trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c1260trrl c1260trrr
noncomputable def c1260tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c1260trl c1260trr
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1260t⟩
theorem c1260tllll_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tllll.values = true := by
  decide +kernel
theorem c1260tlllr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tlllr.values = true := by
  decide +kernel
theorem c1260tlll_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c1260tllll c1260tlllr (by decide +kernel) c1260tllll_closed c1260tlllr_closed
theorem c1260tllrl_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tllrl.values = true := by
  decide +kernel
theorem c1260tllrr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tllrr.values = true := by
  decide +kernel
theorem c1260tllr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c1260tllrl c1260tllrr (by decide +kernel) c1260tllrl_closed c1260tllrr_closed
theorem c1260tll_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c1260tlll c1260tllr (by decide +kernel) c1260tlll_closed c1260tllr_closed
theorem c1260tlrll_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tlrll.values = true := by
  decide +kernel
theorem c1260tlrlr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tlrlr.values = true := by
  decide +kernel
theorem c1260tlrl_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1260tlrll c1260tlrlr (by decide +kernel) c1260tlrll_closed c1260tlrlr_closed
theorem c1260tlrrl_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tlrrl.values = true := by
  decide +kernel
theorem c1260tlrrr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tlrrr.values = true := by
  decide +kernel
theorem c1260tlrr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1260tlrrl c1260tlrrr (by decide +kernel) c1260tlrrl_closed c1260tlrrr_closed
theorem c1260tlr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1260tlrl c1260tlrr (by decide +kernel) c1260tlrl_closed c1260tlrr_closed
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c1260tll c1260tlr (by decide +kernel) c1260tll_closed c1260tlr_closed
theorem c1260trlll_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trlll.values = true := by
  decide +kernel
theorem c1260trllr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trllr.values = true := by
  decide +kernel
theorem c1260trll_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c1260trlll c1260trllr (by decide +kernel) c1260trlll_closed c1260trllr_closed
theorem c1260trlrl_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trlrl.values = true := by
  decide +kernel
theorem c1260trlrr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trlrr.values = true := by
  decide +kernel
theorem c1260trlr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262130) c1260trlrl c1260trlrr (by decide +kernel) c1260trlrl_closed c1260trlrr_closed
theorem c1260trl_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c1260trll c1260trlr (by decide +kernel) c1260trll_closed c1260trlr_closed
theorem c1260trrll_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trrll.values = true := by
  decide +kernel
theorem c1260trrlr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trrlr.values = true := by
  decide +kernel
theorem c1260trrl_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65294) c1260trrll c1260trrlr (by decide +kernel) c1260trrll_closed c1260trrlr_closed
theorem c1260trrrl_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trrrl.values = true := by
  decide +kernel
theorem c1260trrrr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trrrr.values = true := by
  decide +kernel
theorem c1260trrr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199887) c1260trrrl c1260trrrr (by decide +kernel) c1260trrrl_closed c1260trrrr_closed
theorem c1260trr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c1260trrl c1260trrr (by decide +kernel) c1260trrl_closed c1260trrr_closed
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c1260trl c1260trr (by decide +kernel) c1260trl_closed c1260trr_closed
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 3880295297
noncomputable def c1261tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333ccc330cccf330ff0ffc03f000c0c30cfc00cc
noncomputable def c1261tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f4ff1ffc4c3dc3c43f1ff30c3103c73f1
noncomputable def c1261tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1261tll c1261tlr
noncomputable def c1261trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff200f83f2cfc8ff23ff7ffdf3f43fdcff4032
noncomputable def c1261trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00f033f0cf3ffbffec3f83fecff800f
noncomputable def c1261tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1261trl c1261trr
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1261t⟩
theorem c1261tll_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tll.values = true := by
  decide +kernel
theorem c1261tlr_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tlr.values = true := by
  decide +kernel
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1261tll c1261tlr (by decide +kernel) c1261tll_closed c1261tlr_closed
theorem c1261trl_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261trl.values = true := by
  decide +kernel
theorem c1261trr_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261trr.values = true := by
  decide +kernel
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1261trl c1261trr (by decide +kernel) c1261trl_closed c1261trr_closed
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 3883495297
noncomputable def c1262tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf30fcc3333ccc0f333f03fc3c3000c0c300fc3ff0
noncomputable def c1262tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40fdc3f4cfdcfc4ff103c70f10fc7ff1
noncomputable def c1262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1262tll c1262tlr
noncomputable def c1262trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e3fcbff200fbc320fc80323ff7ffd30cb3f2
noncomputable def c1262trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00f033f0cfcff8ffe33fbcfe0ffbffe
noncomputable def c1262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1262trl c1262trr
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1262t⟩
theorem c1262tll_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tll.values = true := by
  decide +kernel
theorem c1262tlr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tlr.values = true := by
  decide +kernel
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1262tll c1262tlr (by decide +kernel) c1262tll_closed c1262tlr_closed
theorem c1262trl_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262trl.values = true := by
  decide +kernel
theorem c1262trr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262trr.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1262trl c1262trr (by decide +kernel) c1262trl_closed c1262trr_closed
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 3893095297
noncomputable def c1263tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330ff0ffc0cccc3c03f000c0c3003c33f0
noncomputable def c1263tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73f13fc7ff103c70f1cf30fccff303f1
noncomputable def c1263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1263tll c1263tlr
noncomputable def c1263trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfb3f23fcbff2fff40320ff73fd3ff43f2
noncomputable def c1263trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3fffe0ffb3fe3ffb00f
noncomputable def c1263tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1263trl c1263trr
noncomputable def c1263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1263tl c1263tr
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1263t⟩
theorem c1263tll_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tll.values = true := by
  decide +kernel
theorem c1263tlr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tlr.values = true := by
  decide +kernel
theorem c1263tl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1263tll c1263tlr (by decide +kernel) c1263tll_closed c1263tlr_closed
theorem c1263trl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263trl.values = true := by
  decide +kernel
theorem c1263trr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263trr.values = true := by
  decide +kernel
theorem c1263tr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1263trl c1263trr (by decide +kernel) c1263trl_closed c1263trr_closed
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1263tl c1263tr (by decide +kernel) c1263tl_closed c1263tr_closed
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 3896295297
noncomputable def c1264tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf30cccf3303cccfc0ff000c0c300fc3ff0
noncomputable def c1264tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd3fc7ff103f43f1ff300f1c3c73f1
noncomputable def c1264tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1264tll c1264tlr
noncomputable def c1264trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ecfc8ff2ffc8032cff4ffdfff43f2
noncomputable def c1264trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3fffe0ffb3fe3ffb00f
noncomputable def c1264tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1264trl c1264trr
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1264t⟩
theorem c1264tll_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tll.values = true := by
  decide +kernel
theorem c1264tlr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tlr.values = true := by
  decide +kernel
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1264tll c1264tlr (by decide +kernel) c1264tll_closed c1264tlr_closed
theorem c1264trl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264trl.values = true := by
  decide +kernel
theorem c1264trr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264trr.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1264trl c1264trr (by decide +kernel) c1264trl_closed c1264trr_closed
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 3845103297
noncomputable def c1265tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03f7c3f1003f703f1c03c403f130fc7f3ccccf30f3cccc33000300c0c030cc0cf3000f1
noncomputable def c1265tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf033cc00f3033ffff2cffc8fff2c003bcff2c3fc8cff2f0fc803f2c0fc8c3f203fc83ff2
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1265t⟩
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tl.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tr.values = true := by
  decide +kernel
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 3851503297
noncomputable def c1266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd3fc43f1cfc7ff103c4fccff30ccc00c0c30f3330f1
noncomputable def c1266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfff3b3ce3f3b00fc33800e0338ff20fcb3f2ffc83ce
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1266t⟩
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tl.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tr.values = true := by
  decide +kernel
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 3867503297
noncomputable def c1267tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc33c303f0c3fc303c0c3f030000c03030cc0c03c30
noncomputable def c1267tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc0f3f0fcfc03ff0cf3c033f03fcc3ff30cc3c333f0
noncomputable def c1267tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212784) c1267tllll c1267tlllr
noncomputable def c1267tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3333cc3cf33f3cc0f3333cccfffc030cccc33033cc
noncomputable def c1267tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f1c0fc4c3f1f0fc700f13ff33ffcc003c403f1
noncomputable def c1267tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c1267tllrl c1267tllrr
noncomputable def c1267tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1267tlll c1267tllr
noncomputable def c1267tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc43ff1cffc4fff1c3fc4cff13cfc7f3f103fc7cff1
noncomputable def c1267tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cfd3c3f7f0fd033f430fdc03f4c0fdf03f730fd
noncomputable def c1267tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1267tlrll c1267tlrlr
noncomputable def c1267tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff703fd30ff7c3fd3f3f7fcfdf33f43cfdcf3f403fd
noncomputable def c1267tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffdf3ff43ffdcfff70ffd3cff7f3fd03ff4cffd
noncomputable def c1267tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c1267tlrrl c1267tlrrr
noncomputable def c1267tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1267tlrl c1267tlrr
noncomputable def c1267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1267tll c1267tlr
noncomputable def c1267trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30c8f032fc0c80c32f00c83032000cb0032300cb3032
noncomputable def c1267trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ccbc33203ccb0f323f0cbfc32f30c83c32cf0c8c332
noncomputable def c1267trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1267trlll c1267trllr
noncomputable def c1267trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc8c3f2f0fc80ff2ffcc803f20fccb3f323fccb03f2
noncomputable def c1267trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00e0003b000e30038fff2f3fc83ff2cffcbfff2
noncomputable def c1267trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1267trlrl c1267trlrr
noncomputable def c1267trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249650) c1267trll c1267trlr
noncomputable def c1267trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f03bcc0e0f03b3c0e0303b0c0ecc038f00efc038cc0e
noncomputable def c1267trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cecfc38ff0effc3bcf0e03c3b0f0e33c383f0e
noncomputable def c1267trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261134) c1267trrll c1267trrlr
noncomputable def c1267trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003f3fce3ff3bffce33f3bcfcec0f380fcec3f383fce
noncomputable def c1267trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfcf30f3fc3cf33f3ccccf33c3cc0cff033fcccf
noncomputable def c1267trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52239) c1267trrrl c1267trrrr
noncomputable def c1267trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199886) c1267trrl c1267trrr
noncomputable def c1267tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1267trl c1267trr
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1267t⟩
theorem c1267tllll_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tllll.values = true := by
  decide +kernel
theorem c1267tlllr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tlllr.values = true := by
  decide +kernel
theorem c1267tlll_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212784) c1267tllll c1267tlllr (by decide +kernel) c1267tllll_closed c1267tlllr_closed
theorem c1267tllrl_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tllrl.values = true := by
  decide +kernel
theorem c1267tllrr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tllrr.values = true := by
  decide +kernel
theorem c1267tllr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c1267tllrl c1267tllrr (by decide +kernel) c1267tllrl_closed c1267tllrr_closed
theorem c1267tll_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1267tlll c1267tllr (by decide +kernel) c1267tlll_closed c1267tllr_closed
theorem c1267tlrll_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tlrll.values = true := by
  decide +kernel
theorem c1267tlrlr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tlrlr.values = true := by
  decide +kernel
theorem c1267tlrl_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1267tlrll c1267tlrlr (by decide +kernel) c1267tlrll_closed c1267tlrlr_closed
theorem c1267tlrrl_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tlrrl.values = true := by
  decide +kernel
theorem c1267tlrrr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tlrrr.values = true := by
  decide +kernel
theorem c1267tlrr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c1267tlrrl c1267tlrrr (by decide +kernel) c1267tlrrl_closed c1267tlrrr_closed
theorem c1267tlr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1267tlrl c1267tlrr (by decide +kernel) c1267tlrl_closed c1267tlrr_closed
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1267tll c1267tlr (by decide +kernel) c1267tll_closed c1267tlr_closed
theorem c1267trlll_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267trlll.values = true := by
  decide +kernel
theorem c1267trllr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267trllr.values = true := by
  decide +kernel
theorem c1267trll_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1267trlll c1267trllr (by decide +kernel) c1267trlll_closed c1267trllr_closed
theorem c1267trlrl_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267trlrl.values = true := by
  decide +kernel
theorem c1267trlrr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267trlrr.values = true := by
  decide +kernel
theorem c1267trlr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1267trlrl c1267trlrr (by decide +kernel) c1267trlrl_closed c1267trlrr_closed
theorem c1267trl_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249650) c1267trll c1267trlr (by decide +kernel) c1267trll_closed c1267trlr_closed
theorem c1267trrll_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267trrll.values = true := by
  decide +kernel
theorem c1267trrlr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267trrlr.values = true := by
  decide +kernel
theorem c1267trrl_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261134) c1267trrll c1267trrlr (by decide +kernel) c1267trrll_closed c1267trrlr_closed
theorem c1267trrrl_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267trrrl.values = true := by
  decide +kernel
theorem c1267trrrr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267trrrr.values = true := by
  decide +kernel
theorem c1267trrr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52239) c1267trrrl c1267trrrr (by decide +kernel) c1267trrrl_closed c1267trrrr_closed
theorem c1267trr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199886) c1267trrl c1267trrr (by decide +kernel) c1267trrl_closed c1267trrr_closed
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1267trl c1267trr (by decide +kernel) c1267trl_closed c1267trr_closed
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 3877103297
noncomputable def c1268tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03f7c3f1003f703f1c03c403f130fc7f3ccccf30f3cccc33000300c0c030cc0cf3000f1
noncomputable def c1268tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf033cc00f3033ffff2cffc8fff2c00fbcff2c3fc8cff2f0fc803f2c0fc8c3f203fc83ff2
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1268t⟩
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268tl.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268tr.values = true := by
  decide +kernel
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
