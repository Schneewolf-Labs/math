import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def c1214M : Machine 4 := unpackMachine4 15002247237
noncomputable def c1214tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3f000fc303f033cc00f30c3cc3cf30330c00c30c30c0c030000c30030f00c3cc30
noncomputable def c1214tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc0c030330c0c3c030300ccc033f00c30030000cc0030cff003fc30ff0f3fc3c00c
noncomputable def c1214tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246768) c1214tllll c1214tlllr
noncomputable def c1214tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cc0033300cc3fc303f0ccfc33ff0c33c300f0cc3c30fc0c0f0333c0cff033cf0c
noncomputable def c1214tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3cc00f3303cc3f3303ccccf333fccc333300cccc3330f0cc0c33330ccfc333cccc
noncomputable def c1214tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245964) c1214tllrl c1214tllrr
noncomputable def c1214tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248844) c1214tlll c1214tllr
noncomputable def c1214tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f1003c700f13ff303fcccff33ffcc33f300fccc3f30f3cc0cf3333ccfcf33cfcc
noncomputable def c1214tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff103fc70ff13f3c43cf1cf3c7fcf1333c40cf1c33c4f0f10c3c730f1fc3c7ccf1
noncomputable def c1214tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c1214tlrll c1214tlrlr
noncomputable def c1214tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc020300b0c023c0083002cc00bf002300080002c0008fff10ffc73ff1fffc7c002
noncomputable def c1214tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0b03c23fc083f02cfc0bff0233c080f02c3c08fc020f00b3c02ff00bcf02
noncomputable def c1214tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248834) c1214tlrrl c1214tlrrr
noncomputable def c1214tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c1214tlrl c1214tlrr
noncomputable def c1214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c1214tll c1214tlr
noncomputable def c1214trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3000efff08000ecff0bcfc20ff08ffc2c3f0bf3c203f0b33c2f0f0833c23cf08cfc2
noncomputable def c1214trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f0eff0380f0ecf03bcc0e0f038fc0ec303bf00e0303b300ef0038300e3c038cc0e
noncomputable def c1214trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c1214trlll c1214trllr
noncomputable def c1214trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fcefcf380fceccf3bc3ce0cf38f3cec0f3bff0e00f3b3f0ef3c383f0e3fc38c3ce
noncomputable def c1214trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0cc0c33cc0cfc0330c0ccf033c00cfffce000cf3fcef3f383fce3ff38c033
noncomputable def c1214trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c1214trlrl c1214trlrr
noncomputable def c1214trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c1214trll c1214trlr
noncomputable def c1214trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33fccfff330fccccf33f3ccf3f3303cccfc33ff0cc3c33330cfcc33cf0cf0f33
noncomputable def c1214trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3ffcffff30ffcccff3f3fcf3ff303fccf3f3fcfcc33f330fcfc3f3ccfcf0ff3
noncomputable def c1214trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197619) c1214trrll c1214trrlr
noncomputable def c1214trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff3f3fffcff0f3fcccfff33ff3cff033fcf0fffc3fc30ff303ffc0ffcc3ff0cff
noncomputable def c1214trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff0fffccffff3fff3fff03ffcf3fffcffc33ff30fffc3ffccfff0fff
noncomputable def c1214trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197631) c1214trrrl c1214trrrr
noncomputable def c1214trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196863) c1214trrl c1214trrr
noncomputable def c1214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199731) c1214trl c1214trr
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1214t⟩
theorem c1214tllll_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tllll.values = true := by
  decide +kernel
theorem c1214tlllr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tlllr.values = true := by
  decide +kernel
theorem c1214tlll_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246768) c1214tllll c1214tlllr (by decide +kernel) c1214tllll_closed c1214tlllr_closed
theorem c1214tllrl_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tllrl.values = true := by
  decide +kernel
theorem c1214tllrr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tllrr.values = true := by
  decide +kernel
theorem c1214tllr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245964) c1214tllrl c1214tllrr (by decide +kernel) c1214tllrl_closed c1214tllrr_closed
theorem c1214tll_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248844) c1214tlll c1214tllr (by decide +kernel) c1214tlll_closed c1214tllr_closed
theorem c1214tlrll_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tlrll.values = true := by
  decide +kernel
theorem c1214tlrlr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tlrlr.values = true := by
  decide +kernel
theorem c1214tlrl_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c1214tlrll c1214tlrlr (by decide +kernel) c1214tlrll_closed c1214tlrlr_closed
theorem c1214tlrrl_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tlrrl.values = true := by
  decide +kernel
theorem c1214tlrrr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tlrrr.values = true := by
  decide +kernel
theorem c1214tlrr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248834) c1214tlrrl c1214tlrrr (by decide +kernel) c1214tlrrl_closed c1214tlrrr_closed
theorem c1214tlr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c1214tlrl c1214tlrr (by decide +kernel) c1214tlrl_closed c1214tlrr_closed
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c1214tll c1214tlr (by decide +kernel) c1214tll_closed c1214tlr_closed
theorem c1214trlll_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214trlll.values = true := by
  decide +kernel
theorem c1214trllr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214trllr.values = true := by
  decide +kernel
theorem c1214trll_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c1214trlll c1214trllr (by decide +kernel) c1214trlll_closed c1214trllr_closed
theorem c1214trlrl_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214trlrl.values = true := by
  decide +kernel
theorem c1214trlrr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214trlrr.values = true := by
  decide +kernel
theorem c1214trlr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c1214trlrl c1214trlrr (by decide +kernel) c1214trlrl_closed c1214trlrr_closed
theorem c1214trl_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c1214trll c1214trlr (by decide +kernel) c1214trll_closed c1214trlr_closed
theorem c1214trrll_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214trrll.values = true := by
  decide +kernel
theorem c1214trrlr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214trrlr.values = true := by
  decide +kernel
theorem c1214trrl_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197619) c1214trrll c1214trrlr (by decide +kernel) c1214trrll_closed c1214trrlr_closed
theorem c1214trrrl_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214trrrl.values = true := by
  decide +kernel
theorem c1214trrrr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214trrrr.values = true := by
  decide +kernel
theorem c1214trrr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197631) c1214trrrl c1214trrrr (by decide +kernel) c1214trrrl_closed c1214trrrr_closed
theorem c1214trr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196863) c1214trrl c1214trrr (by decide +kernel) c1214trrl_closed c1214trrr_closed
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199731) c1214trl c1214trr (by decide +kernel) c1214trl_closed c1214trr_closed
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 15130247237
noncomputable def c1215tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xd100d7744c461910000040c345180000372c645180000372cc3228000001808a30e0000040c0000000000180461c80000018001a2800000180000d10000040c
noncomputable def c1215tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xd1000035a10000000003281000001aef32818a30e000035a16451800d779d001a280006bc5c6459100d7744c0000000d779d03451800d779d08b2280006bc5c
noncomputable def c1215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 920914016826444) c1215tll c1215tlr
noncomputable def c1215trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x6451800d7aa32345915de6b622645915de6b6223451800d7aa32000005de653020000000d7aa1a01a281aef35e18b2281aef35e10000000065302000d15de6b622
noncomputable def c1215trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x8a3140006bbeb01a2c1aef38af8b22c1aef38af000140006bbeb0000600003897000061aef3897645180006b63a000060006bd468a30c0006bd468a30c000038af
noncomputable def c1215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 920394312103482) c1215trl c1215trr
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1233175305008545) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0xd771aef30006b0000300000), (unpackWindows 14 4 5 0x6451834518461916459134591000d18a30e8a30c8b22c01a2c8b22801a280000600000), c1215t⟩
theorem c1215tll_closed : every (GhostNGram.checkLocal c1215M c1215S 3) c1215tll.values = true := by
  decide +kernel
theorem c1215tlr_closed : every (GhostNGram.checkLocal c1215M c1215S 3) c1215tlr.values = true := by
  decide +kernel
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 3) c1215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 920914016826444) c1215tll c1215tlr (by decide +kernel) c1215tll_closed c1215tlr_closed
theorem c1215trl_closed : every (GhostNGram.checkLocal c1215M c1215S 3) c1215trl.values = true := by
  decide +kernel
theorem c1215trr_closed : every (GhostNGram.checkLocal c1215M c1215S 3) c1215trr.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 3) c1215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 920394312103482) c1215trl c1215trr (by decide +kernel) c1215trl_closed c1215trr_closed
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 3) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1233175305008545) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 15194247237
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc4cf10fc40f1cf30fccc3c4ccc03330ccc030030c0c000c30303cc
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff3f3c3cc3f303ff3ce3f083ce0f08302cc08f02cf080f3
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 15258247237
noncomputable def c1217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x302c3c4cf13f303cccf300f1c330c0c033000c00c3030c030ccc
noncomputable def c1217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc3f3cfcf0ff03cc3cecf3b3c23c083c23f0b0f3
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1217t⟩
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tl.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tr.values = true := by
  decide +kernel
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 15322247237
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x302c3c4cf13f303cccf300f1c330c0c033000c00c3030c030ccc
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff3fcc3f3cfcc0ff03cc3cecf3b3c23c083c23f0b0f3
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 14173447237
noncomputable def c1219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c73cc3f30ccc03330cc0f3300ccfc000cc3c0030c0c00f00fc0c0c
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffcf030c0f30303fc3cecf08fc23fc4cf10fc73f10f0b3ce
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1219t⟩
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tl.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 14237447237
noncomputable def c1220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c4cf13f303cccf300f1c330c0c033000c00c3030c030ccc
noncomputable def c1220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffcc0cf03c3fc3cecf3b3c2cfc43c23f08303
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1220t⟩
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tl.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tr.values = true := by
  decide +kernel
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 14301447237
noncomputable def c1221t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff00f0803ce03c0c00f1000c0c0300c03030f1
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1221t⟩
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221t.values = true := by
  decide +kernel
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 14365447237
noncomputable def c1222t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc03ce03c0c03c3003c430f1000c0c0300c03003c2
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1222t⟩
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222t.values = true := by
  decide +kernel
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 14493447237
noncomputable def c1223tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc30cff00c0303c0c330c0cf30000c0c030030c0c3f0
noncomputable def c1223tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff03f380f03003fc03c20c3c43cf10ffc403ce
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1223t⟩
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 2) c1223tl.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 2) c1223tr.values = true := by
  decide +kernel
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 2) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 14621447237
noncomputable def c1224tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c30303f0cfc000cccc00f000c30300cc30f0
noncomputable def c1224tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c73cc3f300f1c330ccccc30f0c03303cc
noncomputable def c1224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1224tll c1224tlr
noncomputable def c1224trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e0f3b3c23f0800ec008c02cfc4ff100083c2
noncomputable def c1224trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0c0f303000f003300cf03
noncomputable def c1224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1224trl c1224trr
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1224t⟩
theorem c1224tll_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tll.values = true := by
  decide +kernel
theorem c1224tlr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tlr.values = true := by
  decide +kernel
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1224tll c1224tlr (by decide +kernel) c1224tll_closed c1224tlr_closed
theorem c1224trl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224trl.values = true := by
  decide +kernel
theorem c1224trr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224trr.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1224trl c1224trr (by decide +kernel) c1224trl_closed c1224trr_closed
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 14685447237
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4300c0f0303f0c33cc0c3f0000c0c030330c0cff0
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc0c0303c0c00ff00f380fce0f3c43ff100f080003
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 14877447237
noncomputable def c1226t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc00ff00f0803ce03f3830f10cfc4300c000c0c030003c43ff1
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1226t⟩
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226t.values = true := by
  decide +kernel
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 14941447237
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c2fcf0b30f100f0833c2cc03000f1000c0c0300c03030f1
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03ffff33003fcc0ff0fccf3f3330f3bc3ce03cccff33
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 15197447237
noncomputable def c1228t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc0f33003fc03ce0ffc403c203f3830f10fc3000f133fc00030300c0c3f00c0300cf1
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1228t⟩
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228t.values = true := by
  decide +kernel
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 15325447237
noncomputable def c1229tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c30303f0cfc000cccc00f000c30300cc30f0
noncomputable def c1229tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c73cc3f300f1c330ccccc30f0c03303cc
noncomputable def c1229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1229tll c1229tlr
noncomputable def c1229trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc3cecf383330f0b3c20fc73f13fc4fc2
noncomputable def c1229trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0fcf3f303cf0f333ccff3
noncomputable def c1229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1229trl c1229trr
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1229t⟩
theorem c1229tll_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tll.values = true := by
  decide +kernel
theorem c1229tlr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tlr.values = true := by
  decide +kernel
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1229tll c1229tlr (by decide +kernel) c1229tll_closed c1229tlr_closed
theorem c1229trl_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229trl.values = true := by
  decide +kernel
theorem c1229trr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229trr.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1229trl c1229trr (by decide +kernel) c1229trl_closed c1229trr_closed
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 14115847237
noncomputable def c1230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffcff80ff3f083c2cf083fec3c4ccc03c700c00c30303030cf1
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1230t⟩
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  decide +kernel
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 14119079237
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c4cf10334c0c00c303030c00f1
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00ff03f03fc3fe0f0b3c23f0b3fe
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 14119111237
noncomputable def c1232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c20cf83fe03c4cf100c30303030ccd
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1232t⟩
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  decide +kernel
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 14119159237
noncomputable def c1233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfffffbc3f0ffbcfd0f08ffef3c40f133c7c3000c30303030cfd
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1233t⟩
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  decide +kernel
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 14119199237
noncomputable def c1234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c70f133c4c0c00c3030c030ccc
noncomputable def c1234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff3fecf08fc20ff80ff
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1234t⟩
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  decide +kernel
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 14186247237
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f0bcf1f0083c203c70f100c30303030cf1
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffffec00c0ff0ffb3fef0f8cfef3f8ffe
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 14314247237
noncomputable def c1236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf08fc2000bc020f0b0f133c4c0c00c303003c7cf1
noncomputable def c1236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffffe000f0030ffb3fef0f8cfef3f8ffe
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1236t⟩
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tl.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tr.values = true := by
  decide +kernel
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 14378247237
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f0bcf1f0083c203c70f100c30303030cf1
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffffe000f0030ffb3fef0f8cfef3f8ffe
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 14570247237
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08cf1f3c7c0230c7c3100c303030300f1
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3ffbffec00fcfef0f80fe33f83fe
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 14634247237
noncomputable def c1239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00bcf130080f100c30303030cf1
noncomputable def c1239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffffec00c3fef0f8cfef3f8ffe
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1239t⟩
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tl.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tr.values = true := by
  decide +kernel
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 14890247237
noncomputable def c1240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc2ff083c2f3c7c02cf080f1c3c4c0c00c303030c4cf1
noncomputable def c1240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff3ffbffec0cfcfe0ffb0fef0f80fe33fb3fe
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1240t⟩
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tl.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tr.values = true := by
  decide +kernel
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 14954247237
noncomputable def c1241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf0bcf1300bc0203c70f100c30303030cf1
noncomputable def c1241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcffefffb033f3f83feff0bc3e33fb3fe
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1241t⟩
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tl.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tr.values = true := by
  decide +kernel
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 15018247237
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0bfc2f0083c2cf0b0f133c4c0c00c303003c7cf1
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff03330cfc33cff8ffe33fbcfe0ffbffe
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 15210247237
noncomputable def c1243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffffec0cc3fe33fbcfe3ff83c2f3c7c0203c4030c0c0c0c33c7c3e
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1243t⟩
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  decide +kernel
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 15338247237
noncomputable def c1244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc2cf08fc2f008cf1f3c43c203c4cccf33300c00c303030330f1
noncomputable def c1244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc3ffcf303fc3ffc0ccffefff83fe33fbcfecff8cf3
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1244t⟩
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tl.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tr.values = true := by
  decide +kernel
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 14125447237
noncomputable def c1245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ff80fff3c40f133c4c0c00c3030f0303c2
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1245t⟩
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  decide +kernel
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 14131847237
noncomputable def c1246tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x345140000372c000d10000040c451910000040c0000000d77998a3228000001800000000000180451c80000018001a28000001808a28e0000040c
noncomputable def c1246tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1aef328101a280006ba5c8b2280006ba5c00000000032813459100d7744c3451400d779b06451400d779b0000d100d7744c6459100d7744c
noncomputable def c1246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1764802061940524) c1246tll c1246tlr
noncomputable def c1246trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x645915de6b622000005de65302000d15de6b622345915de6b6228b2281aef35d1000d1000035a145191000035a101a281aef35d10000000065302
noncomputable def c1246trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8b22c1aef38af8a28c000038af01a2c1aef38af0000600003897645140006b63a000060006bbc68a28c0006bbc6000061aef3897
noncomputable def c1246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 920377132234298) c1246trl c1246trr
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2430530582754721) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0xd771aef30006b0000300000), (unpackWindows 14 4 5 0x6451434514451916459134591000d18a28e8a28c8b22c01a2c8b22801a280000600000), c1246t⟩
theorem c1246tll_closed : every (GhostNGram.checkLocal c1246M c1246S 3) c1246tll.values = true := by
  decide +kernel
theorem c1246tlr_closed : every (GhostNGram.checkLocal c1246M c1246S 3) c1246tlr.values = true := by
  decide +kernel
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 3) c1246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1764802061940524) c1246tll c1246tlr (by decide +kernel) c1246tll_closed c1246tlr_closed
theorem c1246trl_closed : every (GhostNGram.checkLocal c1246M c1246S 3) c1246trl.values = true := by
  decide +kernel
theorem c1246trr_closed : every (GhostNGram.checkLocal c1246M c1246S 3) c1246trr.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 3) c1246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 920377132234298) c1246trl c1246trr (by decide +kernel) c1246trl_closed c1246trr_closed
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 3) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2430530582754721) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 14135047237
noncomputable def c1247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c73cc33303cc3f30c0c033000c00c3030c0330cc
noncomputable def c1247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffcff80ffc3ff3c23f08ff10fc73f10f083fe
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1247t⟩
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tl.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tr.values = true := by
  decide +kernel
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 14138247237
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc3f330cc33303ccc030c0c00c303000300cc
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff3fe03ff0ffcf08fc2c3c4cf10f083fe
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 14205447237
noncomputable def c1249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c73cc33303cc3f30c0c033000c00c3030c0330cc
noncomputable def c1249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff3f0c0ffc3ff3fe0f0cfc20f0b3c20ffb3c3
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1249t⟩
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tl.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tr.values = true := by
  decide +kernel
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 14333447237
noncomputable def c1250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c4cf13f303cccf300f1c330c0c033000c00c3030c030ccc
noncomputable def c1250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffcf0cfc3c3fc3fecff80fecf08fc2c3f83c3
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1250t⟩
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tl.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tr.values = true := by
  decide +kernel
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 14397447237
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c73cc33303cc3f30c0c033000c00c3030c0330cc
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff3f0c0ffc3ff3fe0f0cfc20f0b3c20ffb3c3
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 14525447237
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4300c0fc30c3f0000c0c03003cc0cff0
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc0fc3003fc03fe033c43ff100f080ffe
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 14653447237
noncomputable def c1253tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c30303f0cfc000cccc00f000c30300cc30f0
noncomputable def c1253tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c73cc3f300f1c330ccccc30f0c03303cc
noncomputable def c1253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1253tll c1253tlr
noncomputable def c1253trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e0ffb3c23f0833ecc08f02cfc4ff10c083c2
noncomputable def c1253trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0f0f3c3030f0c3330cfc3
noncomputable def c1253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1253trl c1253trr
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1253t⟩
theorem c1253tll_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tll.values = true := by
  decide +kernel
theorem c1253tlr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tlr.values = true := by
  decide +kernel
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1253tll c1253tlr (by decide +kernel) c1253tll_closed c1253tlr_closed
theorem c1253trl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253trl.values = true := by
  decide +kernel
theorem c1253trr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253trr.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1253trl c1253trr (by decide +kernel) c1253trl_closed c1253trr_closed
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 14717447237
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf10c3c4300c0f0303f0c33cc0c3f0000c0c030330c0cff0
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc0f0303f0c00ff03ff800030ffc403c200ff80c03
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 14845447237
noncomputable def c1255tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33300ccc33300c00c30300030c0c
noncomputable def c1255tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7fcc0f333cc3f300f1
noncomputable def c1255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1255tll c1255tlr
noncomputable def c1255trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefff83fecf08fc2ff0b3fe
noncomputable def c1255trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ff3fcfff303fc3ff
noncomputable def c1255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1255trl c1255trr
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1255t⟩
theorem c1255tll_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tll.values = true := by
  decide +kernel
theorem c1255tlr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tlr.values = true := by
  decide +kernel
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1255tll c1255tlr (by decide +kernel) c1255tll_closed c1255tlr_closed
theorem c1255trl_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255trl.values = true := by
  decide +kernel
theorem c1255trr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255trr.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1255trl c1255trr (by decide +kernel) c1255trl_closed c1255trr_closed
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 14973447237
noncomputable def c1256tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc03330cc333300c00c30300030c0c
noncomputable def c1256tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08cf1f3c40f1cf30fccff330f1
noncomputable def c1256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1256tll c1256tlr
noncomputable def c1256trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cff8ffefffbcfe3f0bfc233f83fe
noncomputable def c1256trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ff3fcfff303fc3ff
noncomputable def c1256tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1256trl c1256trr
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1256t⟩
theorem c1256tll_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tll.values = true := by
  decide +kernel
theorem c1256tlr_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tlr.values = true := by
  decide +kernel
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1256tll c1256tlr (by decide +kernel) c1256tll_closed c1256tlr_closed
theorem c1256trl_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256trl.values = true := by
  decide +kernel
theorem c1256trr_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256trr.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1256trl c1256trr (by decide +kernel) c1256trl_closed c1256trr_closed
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 15037447237
noncomputable def c1257tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccf0300ccc33300c00c30300030c0c
noncomputable def c1257tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2c3c4cf1f3c7fcc0f333cc3f300f1
noncomputable def c1257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1257tll c1257tlr
noncomputable def c1257trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fff83f3cfcf3fe3f0bfc20ff8ffe
noncomputable def c1257trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c1257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1257trl c1257trr
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1257t⟩
theorem c1257tll_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tll.values = true := by
  decide +kernel
theorem c1257tlr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tlr.values = true := by
  decide +kernel
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1257tll c1257tlr (by decide +kernel) c1257tll_closed c1257tlr_closed
theorem c1257trl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257trl.values = true := by
  decide +kernel
theorem c1257trr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257trr.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1257trl c1257trr (by decide +kernel) c1257trl_closed c1257trr_closed
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 15165447237
noncomputable def c1258tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x34dd31b77542c000d30000040cc59d30000040c000d31b77540cb3a6800000180000001b7751800000000000180c5a080000018001a6800000180462d00000040c
noncomputable def c1258tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x6eea328134d180006db6c74d180006db6c000000000328134d181b7755d89a3160000383401a6800dbbc549ba6800dbbc5474d181b7755d8
noncomputable def c1258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2055893931217964) c1258tll c1258tlr
noncomputable def c1258trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x74dd3dd56d72200000dd465302000d3dd56d72234dd3dd56d7229ba686eeab6e1000d3000036a1c59d3000036a101a686eeab6e10000000065302
noncomputable def c1258trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x9a31600dbbabb462ce000039b701a6e6eeab9b79ba6e6eeab9b7000066eea3997000060006ddce462ce0006ddce00006000039970000000dbba9b
noncomputable def c1258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2712589675452226) c1258trl c1258trr
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1234545399576225) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0xdbb1b7750006d6eeab6eea30000300000), (unpackWindows 15 4 5 0x74d1834d189a316c59d374dd334dd3000d3462d0462ce9ba6e01a6e9ba6801a680000600000), c1258t⟩
theorem c1258tll_closed : every (GhostNGram.checkLocal c1258M c1258S 3) c1258tll.values = true := by
  decide +kernel
theorem c1258tlr_closed : every (GhostNGram.checkLocal c1258M c1258S 3) c1258tlr.values = true := by
  decide +kernel
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 3) c1258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2055893931217964) c1258tll c1258tlr (by decide +kernel) c1258tll_closed c1258tlr_closed
theorem c1258trl_closed : every (GhostNGram.checkLocal c1258M c1258S 3) c1258trl.values = true := by
  decide +kernel
theorem c1258trr_closed : every (GhostNGram.checkLocal c1258M c1258S 3) c1258trr.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 3) c1258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2712589675452226) c1258trl c1258trr (by decide +kernel) c1258trl_closed c1258trr_closed
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 3) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1234545399576225) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 15229447237
noncomputable def c1259tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x646d40000372c000d10000040cb51910000040c346d40000372ca3228000001800000000000180b51c80000018001a28000001808da8e0000040c
noncomputable def c1259tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xb5191000035a1000001af332818da8e000035a1000d1000035a18b2360006ba643459100d79b4c6459100d79b4c01a360006ba640000000003281
noncomputable def c1259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 897662294860) c1259tll c1259tlr
noncomputable def c1259trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x345915e66b65a000060006bcc68da8c0006bcc6000d15e66b65a346d40006b63a8b2361af335d10000000065302000005e665302646d40006b63a
noncomputable def c1259trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x646d400d799b38b22c1af338af346d400d799b38da8c000038af0000600003897000061af338970000000d7999b01a2c1af338af
noncomputable def c1259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1765340516628058) c1259trl c1259trr
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 28819682702801) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0xd791af330006b0000300000), (unpackWindows 14 4 5 0x8b23601a36646d4346d4b51916459134591000d18da8e8da8c8b22c01a2c0000600000), c1259t⟩
theorem c1259tll_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259tll.values = true := by
  decide +kernel
theorem c1259tlr_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259tlr.values = true := by
  decide +kernel
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 897662294860) c1259tll c1259tlr (by decide +kernel) c1259tll_closed c1259tlr_closed
theorem c1259trl_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259trl.values = true := by
  decide +kernel
theorem c1259trr_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259trr.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1765340516628058) c1259trl c1259trr (by decide +kernel) c1259trl_closed c1259trr_closed
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 28819682702801) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 15293447237
noncomputable def c1260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c73cc33303cc3f30c0c033000c00c3030c0330cc
noncomputable def c1260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff3fcc0ffc3ff3fe0fccfc20f0b3c20ffb3f3
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1260t⟩
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  decide +kernel
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 15357447237
noncomputable def c1261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c73cc33303cc3f30c0c033000c00c3030c0330cc
noncomputable def c1261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff3fcc0ffc3ff3fe0fccfc20f0b3c20ffb3f3
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1261t⟩
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tl.values = true := by
  decide +kernel
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tr.values = true := by
  decide +kernel
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 14080655257
noncomputable def c1262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cd303003100c0c300033031
noncomputable def c1262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00ff03f03ff3c2c308cc20f08fc2
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1262t⟩
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tl.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tr.values = true := by
  decide +kernel
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 14083871257
noncomputable def c1263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03fcfc20f0b3c2003b0cdc3c40cdc0c403030c0c0c03c4cc2
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1263t⟩
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  decide +kernel
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 14087071257
noncomputable def c1264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b0f103370cd00c703100c0c3030300f1
noncomputable def c1264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00ff03f03fcfc233083c2cf0800e
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1264t⟩
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tl.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tr.values = true := by
  decide +kernel
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 14103071257
noncomputable def c1265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b0f103370cd00c703100c0c3030300f1
noncomputable def c1265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00ff03f03fcfc233083c2cf0800e
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1265t⟩
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tl.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tr.values = true := by
  decide +kernel
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 14115871257
noncomputable def c1266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03fcfc20f0b3c200fb0cdc3c40cdc0c403030c0c0c03c4cc2
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1266t⟩
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  decide +kernel
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 14131871257
noncomputable def c1267tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x69d6356a10000dfdca0400067f728134d00000a04d3446b1ae834dc002ebc0000000328101a75cfd170000573fb9801a756fd170069800040c000000006026e98000180000156fee60d342eb1ae8
noncomputable def c1267tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x367f7997000c000e65c00337f79979a3405d639800346adfce000cbae7f38d37000099701a60015c880007ee53029bb80001638d342eb9d7d34dc000f934d3446add7d00000194c0a68d56358b6
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28321471673) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x573fab7ebae73fbb7f7ac6a05d6358aeb18d5a002c0018000), (unpackWindows 5 3 5 0xd334dc69a00030000), c1267t⟩
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tl.values = true := by
  decide +kernel
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tr.values = true := by
  decide +kernel
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28321471673) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 14135071257
noncomputable def c1268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03fcfc20f0b3c200fb0cdc3c40cdc0c403030c0c0c03c4cc2
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1268t⟩
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  decide +kernel
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 14138271257
noncomputable def c1269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c3c40cdc33703100c0c3030300f1
noncomputable def c1269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00ff03f03fcfc233083c2cf0803e
noncomputable def c1269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1269tl c1269tr
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1269t⟩
theorem c1269tl_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tl.values = true := by
  decide +kernel
theorem c1269tr_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tr.values = true := by
  decide +kernel
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1269tl c1269tr (by decide +kernel) c1269tl_closed c1269tr_closed
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 14080679257
noncomputable def c1270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03fcfc20f0b3c200ff0cdc3c40cdc0c403030c0c0c03c4cc2
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1270t⟩
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  decide +kernel
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 14080695257
noncomputable def c1271tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f1033c4c0310cc33330c003c733300c0300330000c330300ccc3300c
noncomputable def c1271tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff333fc00ffccf08c03f303ff30c200f08cccd303340ccd0c30833c2
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1271t⟩
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tl.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tr.values = true := by
  decide +kernel
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 14090303257
noncomputable def c1272tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x36a239ce7c0068ce739f036a201ce7c00688e739f0062239ce7c3da880039f001a201ce7c22c8800018000000000601d45800018001a2000103018880739f0
noncomputable def c1272tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1b439cf9140034e73e4537b401cf9140030e73e45003039cf917cea0003e2d01a201f2ec4000000328136a339ce7c0d140000281000139f2e64d160003e45
noncomputable def c1272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 105443178992) c1272tll c1272tlr
noncomputable def c1272trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc3e5fd1806f007c75e00013e5f068068800562201bc3e5f4e80034e7cbe900000194c080004e7cbe101b539cf914de7007cbd101bc39f2fa40004f97302
noncomputable def c1272trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc4e7c8df01b539f237c00c0e7c8df01b439f237c0034e7c8df000c000e25cded007c8df000d3e5f5ebcea000058f3458000225c0030e7c8df
noncomputable def c1272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 955361802866) c1272trl c1272trr
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3303489093) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9cf839f003e4e731ce601cc0018000), (unpackWindows 10 3 5 0x6f1bda01b40063cea00d1379c68b00030000), c1272t⟩
theorem c1272tll_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tll.values = true := by
  decide +kernel
theorem c1272tlr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tlr.values = true := by
  decide +kernel
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 105443178992) c1272tll c1272tlr (by decide +kernel) c1272tll_closed c1272tlr_closed
theorem c1272trl_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272trl.values = true := by
  decide +kernel
theorem c1272trr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272trr.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 955361802866) c1272trl c1272trr (by decide +kernel) c1272trl_closed c1272trr_closed
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3303489093) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 14122303257
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc308f0c2003c4c0cdf033433313ccc4300c000c33030300c7f331
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03f003fcfcfeff3f8c03ffccf80cfe00f08333e3ccf83cfe
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258242) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258242) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 14144711257
noncomputable def c1274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302c3c40cdc334031c0c400c00c0c3030300f1
noncomputable def c1274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc30c03fc0ff3c23f08cc2030b0c20f080c3
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1274t⟩
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tl.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tr.values = true := by
  decide +kernel
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 14208711257
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0b30200080cdc337002c3c703103c4c0c00c0c3000c400d
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03f030f0c3c0ff3c23f08cc2030b0c20f08003
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 14336711257
noncomputable def c1276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080cdc334302c0c40f100c0c3030330f1
noncomputable def c1276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ff3f080c333083c2cf0b0c3
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1276t⟩
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tl.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tr.values = true := by
  decide +kernel
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 14464711257
noncomputable def c1277tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30300ccc0303330000c3303000cc33330
noncomputable def c1277tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33334c0cd033340cf1300c400f1303c4ccf1
noncomputable def c1277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c1277tll c1277tlr
noncomputable def c1277tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333fcc0ff033fcc03f0330cccc3003fc00c30cf0b33c2cc3083302ccc0830c200f08c0c3
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1277t⟩
theorem c1277tll_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tll.values = true := by
  decide +kernel
theorem c1277tlr_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tlr.values = true := by
  decide +kernel
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c1277tll c1277tlr (by decide +kernel) c1277tll_closed c1277tlr_closed
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tr.values = true := by
  decide +kernel
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 14592711257
noncomputable def c1278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080cdc334302c0c40f100c0c3030330f1
noncomputable def c1278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc30f03f03fcfc233083c2cf080c3
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1278t⟩
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tl.values = true := by
  decide +kernel
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tr.values = true := by
  decide +kernel
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 14656711257
noncomputable def c1279tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3031ccc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c1279tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc083cdcf34c02cc340cdc3c73f1c0370cd
noncomputable def c1279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1279tll c1279tlr
noncomputable def c1279trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f003300c303cf08fc23c08cc20f08003
noncomputable def c1279trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff00ff03fc30c3c3cf0f33f
noncomputable def c1279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1279trl c1279trr
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1279t⟩
theorem c1279tll_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tll.values = true := by
  decide +kernel
theorem c1279tlr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tlr.values = true := by
  decide +kernel
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1279tll c1279tlr (by decide +kernel) c1279tll_closed c1279tlr_closed
theorem c1279trl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279trl.values = true := by
  decide +kernel
theorem c1279trr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279trr.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1279trl c1279trr (by decide +kernel) c1279trl_closed c1279trr_closed
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 14784711257
noncomputable def c1280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080cdc334302c0c40f100c0c3030330f1
noncomputable def c1280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc3cf03f03fcfc233083c2cf080f3
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1280t⟩
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tl.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tr.values = true := by
  decide +kernel
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 15104711257
noncomputable def c1281tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc0ffc0300c0c33033f0000c330300c3c00ff0
noncomputable def c1281tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3403cd30f34c00d300c400f103fc4c0cd
noncomputable def c1281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c1281tll c1281tlr
noncomputable def c1281trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cc03c203f083f020c008330203c0830c2
noncomputable def c1281trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc00ff00ffccff300fccc3f303fccc03f
noncomputable def c1281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1281trl c1281trr
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1281t⟩
theorem c1281tll_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tll.values = true := by
  decide +kernel
theorem c1281tlr_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tlr.values = true := by
  decide +kernel
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c1281tll c1281tlr (by decide +kernel) c1281tll_closed c1281tlr_closed
theorem c1281trl_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281trl.values = true := by
  decide +kernel
theorem c1281trr_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281trr.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1281trl c1281trr (by decide +kernel) c1281trl_closed c1281trr_closed
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 15232711257
noncomputable def c1282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080cdc334302c0c40f100c0c3030330f1
noncomputable def c1282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc3cf03f03fcfc233083c2cf080f3
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1282t⟩
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tl.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tr.values = true := by
  decide +kernel
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 15296711257
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c08302cc0b3cd03370cd300b0f1c0c40f1333003030c0c0c3f3300d
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0ff3f33fcc0ff33cc0f3c3ccfc20f0b3c2c0cc3f3
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 14272719257
noncomputable def c1284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3080cdc3340c2c0c40f100c0c3030330f1
noncomputable def c1284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ff0c0f3030f0b3c23f08f03
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1284t⟩
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tl.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tr.values = true := by
  decide +kernel
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part188
