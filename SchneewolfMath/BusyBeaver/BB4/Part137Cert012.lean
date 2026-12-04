import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c471M : Machine 4 := unpackMachine4 17358939217
noncomputable def c471tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc07f301cffc03301ccc0433f0ccfc030f0000c33030cc3c03ff0
noncomputable def c471tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cdf0337ff010030700c10fc073f01c3c04cf01f3c04ff01
noncomputable def c471tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3841) c471tlll c471tllr
noncomputable def c471tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cb0c32cc0c8f032fc0cb0fcd33f37c3cdc0f34c3cd03f37cfcd
noncomputable def c471tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3332ccccb033230ccbc3323f0cbfc32f30c83c32cf0c80332
noncomputable def c471tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c471tlrl c471tlrr
noncomputable def c471tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c471tll c471tlr
noncomputable def c471trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc8fff23c3cbf0f23cfcbff320c3cb3f32fccc83f323fccb30f2
noncomputable def c471trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc0eff03bcc0e0f03b3c0e0303b0c0ecc038f00efc038cc0e
noncomputable def c471trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262130) c471trll c471trlr
noncomputable def c471trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc333f0ccfc03300ccf0333cff3bffcefc33b33cefcf38c033
noncomputable def c471trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffff3fffc0ff30fffc3ff300ffc03fc3ccccf33f3cccc0ff
noncomputable def c471trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c471trrl c471trrr
noncomputable def c471tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c471trl c471trr
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c471t⟩
theorem c471tlll_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlll.values = true := by
  decide +kernel
theorem c471tllr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tllr.values = true := by
  decide +kernel
theorem c471tll_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3841) c471tlll c471tllr (by decide +kernel) c471tlll_closed c471tllr_closed
theorem c471tlrl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlrl.values = true := by
  decide +kernel
theorem c471tlrr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlrr.values = true := by
  decide +kernel
theorem c471tlr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c471tlrl c471tlrr (by decide +kernel) c471tlrl_closed c471tlrr_closed
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c471tll c471tlr (by decide +kernel) c471tll_closed c471tlr_closed
theorem c471trll_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trll.values = true := by
  decide +kernel
theorem c471trlr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trlr.values = true := by
  decide +kernel
theorem c471trl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262130) c471trll c471trlr (by decide +kernel) c471trll_closed c471trlr_closed
theorem c471trrl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trrl.values = true := by
  decide +kernel
theorem c471trrr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trrr.values = true := by
  decide +kernel
theorem c471trr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c471trrl c471trrr (by decide +kernel) c471trrl_closed c471trrr_closed
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c471trl c471trr (by decide +kernel) c471trl_closed c471trr_closed
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 2) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 18638939217
noncomputable def c472tlll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0x12d4aede234b2f00ebad922d659c029c3ba0019d6ea84b52b83245acb012d4ae75534b2f00e60f80000ce9229c342000033a4800000000000180078a120000006004e34480000018000105a0019d66a0
noncomputable def c472tllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 10 0x1c7800648a0a4000000000308010e3c500000c90968271a000032425a70eeb76eddbc400109e5acb397180ebadc469659c029c3ba0ceb76f10a70ee9d6eddbc400109ed2cb39718
noncomputable def c472tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 16584391737829120) c472tlll c472tllr
noncomputable def c472tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0x26d0a675bc4690d9b429b76f11a434000200ceb370b500003d9671a42e66d0a60ceaa690d001cc00067541f6853860019d5485000001d66e0d10400000ce5b8344100003833aa111852cda00c916609d
noncomputable def c472tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 10 0xe96a44696605740074ad2cc07d510e96a122d6605743a5a8a9a59815d4b3681d54d1e5352cda0de234794d0e966922cc1d5043a59aa9a3c75410e966c468f1d5040074a5acc07d51
noncomputable def c472tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 2295019041085) c472tlrl c472tlrr
noncomputable def c472tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 174801320682859573) c472tll c472tlr
noncomputable def c472trll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 11 0x75422201e00000338d208078000012dc1a0e02001c780000050380000e000031e12a14e1b76ede25d400000001840e02001d734b2ce35b6853860ceb78975a14e19d6ede25d400000cdc1a0e02
noncomputable def c472trlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 10 0x1d2b478eaa4d83a59a5acb3a12e0e966b4b2ce84b80074a5983aa9360e96680067683380074a0ceb39ae2000039d66e129a80000ece5b84a6a00003d980f972580074b659cb9ae2
noncomputable def c472trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 965446217790) c472trll c472trlr
noncomputable def c472trrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 10 0xa14e1833aaaeb4d2cda048b59a6cf4b3682a69669b3d2cda111a59a6cfa14e1800649096d2cda0000034e77a09c6800000480e6d04e000001a0f001cc000648f94c000200cea85a8b
noncomputable def c472trrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 10 0x9b429b788d21d9c00021659c69f239b42983245a1d9e6d0a67553487670e96a4468f2bbac0075c5acc0b6fba14e1b76f12eb4c3a5a848b30aeeb0e96a2a68f2bbac0075cd2cc0b6fb
noncomputable def c472trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 181613376550779603) c472trrl c472trrr
noncomputable def c472tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 16027855876002307) c472trl c472trr
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 129491866455405) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 29 3 7 0x111a5954d2c922d66cb397659c66ede21d6f11a59805acc088d1e2a68f19cb70759b86eddb9d6edc19d6ede2343aa9a34b2ccb59660ceb324598033aa819d500019d0648b0006480000600000), (unpackWindows 15 3 7 0x74b526d0a6966d00e966d0a70c0075d36827001d2800e60000200038fa09c6871e280000e00000), c472t⟩
theorem c472tlll_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlll.values = true := by
  decide +kernel
theorem c472tllr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tllr.values = true := by
  decide +kernel
theorem c472tll_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 16584391737829120) c472tlll c472tllr (by decide +kernel) c472tlll_closed c472tllr_closed
theorem c472tlrl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlrl.values = true := by
  decide +kernel
theorem c472tlrr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlrr.values = true := by
  decide +kernel
theorem c472tlr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 2295019041085) c472tlrl c472tlrr (by decide +kernel) c472tlrl_closed c472tlrr_closed
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 174801320682859573) c472tll c472tlr (by decide +kernel) c472tll_closed c472tlr_closed
theorem c472trll_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trll.values = true := by
  decide +kernel
theorem c472trlr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trlr.values = true := by
  decide +kernel
theorem c472trl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 965446217790) c472trll c472trlr (by decide +kernel) c472trll_closed c472trlr_closed
theorem c472trrl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trrl.values = true := by
  decide +kernel
theorem c472trrr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trrr.values = true := by
  decide +kernel
theorem c472trr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 181613376550779603) c472trrl c472trrr (by decide +kernel) c472trrl_closed c472trrr_closed
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 16027855876002307) c472trl c472trr (by decide +kernel) c472trl_closed c472trr_closed
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 2) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 129491866455405) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 21198939217
noncomputable def c473tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5555400216ca073d54d335b283d55400216ca073d500335b280000000000c00f289000003001cf54000d6ca073d50d335b28
noncomputable def c473tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x184434d34de076110000d3780184400d34de0f5554d385b285555400e16ca0f5550d385b285555434e16ca155554d385b28
noncomputable def c473tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 269745424718632) c473tllll c473tlllr
noncomputable def c473tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1db59658f401cf00379c290001d659658f400006d65961d0000000031004000059658401000016596587473ca0000de25
noncomputable def c473tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x73db5965954f55559659655555556596595401cf596596550076000d3791400180d34de450006134d3791473d559659655
noncomputable def c473tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30965863997) c473tllrl c473tllrr
noncomputable def c473tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6671379518328) c473tlll c473tllr
noncomputable def c473tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x73c335b5955555585b596550073c035b595473d585b596553d555b596595555556d6596550073e16d65954f55585b59655
noncomputable def c473tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3d555385b595555550e16d6551cf55385b595473d50e16d6551cf54085b5954f5550216d65555554085b5954f5550e16d655
noncomputable def c473tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1989859006037) c473tlrll c473tlrlr
noncomputable def c473tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1d65963c4801cf00000a0e0001c00033c480000596107020001c34de718400004d379c610000000c41c0800004de70702
noncomputable def c473tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1cf556596556873d54d34ca4e0073d6596556873d50034ca4e00001379c607800070de7183e1cf540003293873d50d34ca4e
noncomputable def c473tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 31900143378) c473tlrrl c473tlrrr
noncomputable def c473tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 375299847411285) c473tlrl c473tlrr
noncomputable def c473tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127360500602453) c473tll c473tlr
noncomputable def c473trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3d554d6d6556801cf35b5955a1cf54d6d65568f5556d65955a555556596556801cf6d65955a1cf55b596556955556d65955a
noncomputable def c473trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1cf54335b5568f55500d6d55a55554035b5569555585b5955a0073e16d6556873d585b5955a3d55616d6556873d500d6d55a
noncomputable def c473trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 375299438384474) c473trlll c473trllr
noncomputable def c473trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1cf54385b5568f5550216d55a55554085b556955554cd6d55a55554335b556873d54cd6d55a3d555335b556873d50216d55a
noncomputable def c473trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5555400cd29b9555500034a6e3d55400cd29b955554e16d55a55554385b556873d54e16d55a3d555385b5568f55500034a6e
noncomputable def c473trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 269745657402714) c473trlrl c473trlrr
noncomputable def c473trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 269745636431194) c473trll c473trlr
noncomputable def c473trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3d55434e129b8f55500384a6e5555400e129b8f55500084a6e5555434cd29b8f5554d334a6e5555534cd29b9555500084a6e
noncomputable def c473trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1cf280000240c01cf0d34d57a0073d34d355e800074d378f723d55534e129b955554d384a6e0001c34de3dc801cf0034d57a
noncomputable def c473trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 375298759084654) c473trrll c473trrlr
noncomputable def c473trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3d52834d3353cf54a0000cd4f3d52800d3353d554a0d34e13755528000084dd554a0000e1375552800d384dd554a4d34e137
noncomputable def c473trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5552934d3861d554a0034e1875552834d3861d554a000021870076000de45cc00180d3791730006134de45cd554a0000e187
noncomputable def c473trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 269699471691087) c473trrrl c473trrrr
noncomputable def c473trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 269698176388367) c473trrl c473trrr
noncomputable def c473tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 269745642490478) c473trl c473trr
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 269746920854874) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 26 3 6 0x4d38434e10038400214d37834de00379385b0e16c085b4cd6c335b00d6e16d635b59b5965965934d30d34c00d34d33434cd00334000d0000c0000), (unpackWindows 9 3 6 0x1d80006155553d55473d50073c73ca0001c0000), c473t⟩
theorem c473tllll_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tllll.values = true := by
  decide +kernel
theorem c473tlllr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tlllr.values = true := by
  decide +kernel
theorem c473tlll_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 269745424718632) c473tllll c473tlllr (by decide +kernel) c473tllll_closed c473tlllr_closed
theorem c473tllrl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tllrl.values = true := by
  decide +kernel
theorem c473tllrr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tllrr.values = true := by
  decide +kernel
theorem c473tllr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30965863997) c473tllrl c473tllrr (by decide +kernel) c473tllrl_closed c473tllrr_closed
theorem c473tll_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6671379518328) c473tlll c473tllr (by decide +kernel) c473tlll_closed c473tllr_closed
theorem c473tlrll_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tlrll.values = true := by
  decide +kernel
theorem c473tlrlr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tlrlr.values = true := by
  decide +kernel
theorem c473tlrl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1989859006037) c473tlrll c473tlrlr (by decide +kernel) c473tlrll_closed c473tlrlr_closed
theorem c473tlrrl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tlrrl.values = true := by
  decide +kernel
theorem c473tlrrr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tlrrr.values = true := by
  decide +kernel
theorem c473tlrr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 31900143378) c473tlrrl c473tlrrr (by decide +kernel) c473tlrrl_closed c473tlrrr_closed
theorem c473tlr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 375299847411285) c473tlrl c473tlrr (by decide +kernel) c473tlrl_closed c473tlrr_closed
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127360500602453) c473tll c473tlr (by decide +kernel) c473tll_closed c473tlr_closed
theorem c473trlll_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trlll.values = true := by
  decide +kernel
theorem c473trllr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trllr.values = true := by
  decide +kernel
theorem c473trll_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 375299438384474) c473trlll c473trllr (by decide +kernel) c473trlll_closed c473trllr_closed
theorem c473trlrl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trlrl.values = true := by
  decide +kernel
theorem c473trlrr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trlrr.values = true := by
  decide +kernel
theorem c473trlr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 269745657402714) c473trlrl c473trlrr (by decide +kernel) c473trlrl_closed c473trlrr_closed
theorem c473trl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 269745636431194) c473trll c473trlr (by decide +kernel) c473trll_closed c473trlr_closed
theorem c473trrll_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trrll.values = true := by
  decide +kernel
theorem c473trrlr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trrlr.values = true := by
  decide +kernel
theorem c473trrl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 375298759084654) c473trrll c473trrlr (by decide +kernel) c473trrll_closed c473trrlr_closed
theorem c473trrrl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trrrl.values = true := by
  decide +kernel
theorem c473trrrr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trrrr.values = true := by
  decide +kernel
theorem c473trrr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 269699471691087) c473trrrl c473trrrr (by decide +kernel) c473trrrl_closed c473trrrr_closed
theorem c473trr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 269698176388367) c473trrl c473trrr (by decide +kernel) c473trrl_closed c473trrr_closed
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 269745642490478) c473trl c473trr (by decide +kernel) c473trl_closed c473trr_closed
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 2) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 269746920854874) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 23758939217
noncomputable def c474tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf010fc04f301cffc03301fcc0433f0ccfc030f0000c33030cc3c03ff0
noncomputable def c474tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3320cccbcfcd03f34cfcd030c803cd30f34c0cdffc0400c1f0337c3cd
noncomputable def c474tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65281) c474tll c474tlr
noncomputable def c474trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc0eff0380c0e3c03bf00e0f03bf3f23ffcbf0f20c3c8f0f23cfcbfff2
noncomputable def c474trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3fff3fffc03f33ccfcf33f03fcc333f0ccfc033fcf3bffce00ccc0f33
noncomputable def c474tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c474trl c474trr
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 6 3 2 0xfcf0fc300), c474t⟩
theorem c474tll_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tll.values = true := by
  decide +kernel
theorem c474tlr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tlr.values = true := by
  decide +kernel
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65281) c474tll c474tlr (by decide +kernel) c474tll_closed c474tlr_closed
theorem c474trl_closed : every (GhostNGram.checkLocal c474M c474S 2) c474trl.values = true := by
  decide +kernel
theorem c474trr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474trr.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c474trl c474trr (by decide +kernel) c474trl_closed c474trr_closed
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 2) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 718947217
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b03333c8f32fccbcf20cc80cdc3340c100c0c30c307332
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 3278955217
noncomputable def c476tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf0400103070c1f3c0ff000c0c3033c3ff0
noncomputable def c476tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320cc8032c0c8c32cf34fcd03370cd0f37fcd
noncomputable def c476tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c476tll c476tlr
noncomputable def c476trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0cfc0ef33bfcef3c8ff23ccbf3233cbff2
noncomputable def c476trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3cf0ffc3f0cfc03c30fccccf33fccf30f
noncomputable def c476tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c476trl c476trr
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c476t⟩
theorem c476tll_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tll.values = true := by
  decide +kernel
theorem c476tlr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tlr.values = true := by
  decide +kernel
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c476tll c476tlr (by decide +kernel) c476tll_closed c476tlr_closed
theorem c476trl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476trl.values = true := by
  decide +kernel
theorem c476trr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476trr.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c476trl c476trr (by decide +kernel) c476trl_closed c476trr_closed
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 4558955217
noncomputable def c477tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cd3f370cdc3040cd0f34ff0ffc0cf000c0c30f3c00c1
noncomputable def c477tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc8cf203cb0f2f3cb3323ccbc3200c8c320ccbf32
noncomputable def c477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c477tll c477tlr
noncomputable def c477trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30330ccffce0f38fce00cc0ce3338c0effc800ef03bcce
noncomputable def c477trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cffc3c0cfc33c30fcc3c00f3ccff33c03cf0f
noncomputable def c477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c477trl c477trr
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c477t⟩
theorem c477tll_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tll.values = true := by
  decide +kernel
theorem c477tlr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tlr.values = true := by
  decide +kernel
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c477tll c477tlr (by decide +kernel) c477tll_closed c477tlr_closed
theorem c477trl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477trl.values = true := by
  decide +kernel
theorem c477trr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477trr.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c477trl c477trr (by decide +kernel) c477trl_closed c477trr_closed
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 9678955217
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xed50003b250000f7bec94004da4f7d80000000c8040003ed281d3b6a000df60004bdef7d800000000601aa480001800012fb49f00004c9ef7d8
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x768076aab000e37da4dc0005a504830000f7d920c00049f648301da000143800380036920001693ec94076806fb5500000190e08ed50000483
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77527845) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1becfb4ad27c9ef7bde01bc0018000), (unpackWindows 4 3 5 0x1da76a80038000), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 2) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77527845) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 10958955217
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3400c1f033433f0000c33030fc3c03ff0
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cf33303ccc0c0e00cc830f23c03bc033
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0x3c3f00), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 2) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 12238955217
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5defa2500010bbe894ed50003a250013485df4000000032010000f7be894004bdef7d0001377bdf40004be90bc000000000601aa480001803b66000df40004c2ef7d0
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1da01d26ac0038df4837000177d120c00042f44830000fa4207ced500004830001484120c076800050e01da01be9340000064382000e000da480003df4483
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86080037) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x52171be8fa42177ddef7bde01bc0018000), (unpackWindows 4 3 5 0x1da76a80038000), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 2) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86080037) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 14798955217
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf34fff000307c0cd0cfc0f3f0000c33030fc3c03ff0
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f3cccc0f3303cfcf00e0ff3403320c3cbc033
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 2) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 17358955217
noncomputable def c482tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340c1c3040cdf3c0ff000c0c3033c3ff0
noncomputable def c482tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb3323ccbf3230cbc32cf34fcdff34332
noncomputable def c482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c482tll c482tlr
noncomputable def c482trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccfceff3b033f038cce3fcbff2303bcce
noncomputable def c482trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33f3ccff33c0ff33f
noncomputable def c482tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c482trl c482trr
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c482t⟩
theorem c482tll_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tll.values = true := by
  decide +kernel
theorem c482tlr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tlr.values = true := by
  decide +kernel
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c482tll c482tlr (by decide +kernel) c482tll_closed c482tlr_closed
theorem c482trl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482trl.values = true := by
  decide +kernel
theorem c482trr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482trr.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c482trl c482trr (by decide +kernel) c482trl_closed c482trr_closed
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 22478955217
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xed50003b250000f7bec94004da6f7d80000000c8040003ed381d3b6a000df60004bdef7d800000000601aa480001800012fb4df00004cdef7d8
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x768076aab000e37da6dc0005a704830000f7d920c0004df648301da00014380038003692000169bec94076806fb5500000190e08ed50000483
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81722149) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1becfb4ed37cdef7bde01bc0018000), (unpackWindows 4 3 5 0x1da76a80038000), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 2) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81722149) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 718971237
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f3040fdc3f40c1c304c3000c30303030cc1
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccf0efc3b033f03830efcc8cf2f3cb30e
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 718971257
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3040fdc3f700100c0c3030300c1
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcf2f03bf320ccb3323cc8cf2
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 718971277
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203f70fdc0c80c100c0c3030330c1
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcf2f03bf320ccb3323cc8cf2
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 718971297
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f3cbc0efccb3323cc8cf2c3f70c103f4c0c00c0c300304332
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 718971337
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03f70fd33040c1c307cc1303000cc030c3000c3030f0c3c0c
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3fc3b30e3c3b033f038cf2f3c8f320ccb332fcc830e
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 718971357
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403dc0f40c100c0c3030330c1
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcf2f03bf320ccb3323cc8cf2
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 718971377
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333203f70fd0cc80c100c0c3030330c1
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc0e00cc00efcc8cf2f3cb00e
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 718971437
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f4c3c00c0c30f0c3c3c
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333cbcf2f038f32f3f4332cccbf32
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 718971457
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f7c0100c0c3030f00c1
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0ef038cf2ccc8f32fccbcf2
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 718971477
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfcf2f03bf32ccc8f3233cbc3203f70fd030403030c0c3cc304332
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 718971497
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70c103f70fd30f3c3c00c0c30f0c00c1
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3cbc0ec0cff320ccb3323cc8cf2
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 718971557
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f3cbc0efccb3323cc8cf2c3f70c103f4c3c00c0c300304332
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 718979217
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f4c3d03f40c100c0c30f0070c1
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0ef038cf2ccc8f32fccbcf2
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 718987217
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033303bc0e33c8f32fccbcf20cc80fdc3f40c100c0c30c307332
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 3278995217
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203f70fd30c80c100c0c30c0070c1
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc0ec0cccf2ccc8f32fccbcf2
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 4558995217
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c3f703230cb0c100c0c3003040fd
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc0ec0cccf2ccc8f32fccbcf2
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 5838995217
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0ff03b03333c8f32fccbcf20cc80fdc3f40c100c0c30c307332
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 9678995217
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd30f7c3d03f70c100f7c3000c0c30030703d
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0fc0ccc33f0cccf2f3c8f320ccb332fccbc0e
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 10958995217
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32c3f4332cccb0c100c0c3003040fd
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c033c0cf00e33cbcf2003bc0e
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 12238995217
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3233f7cfd0ccb0c103f7c3000c0c3003070fd
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc33003f00f00cf03333cbcf2f038c33
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 14798995217
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f40c100c0c30f0c30c1
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff03b03330fccf2ccc8f32fccbcf2
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 16078995217
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80fdc3f40c100c0c30f0070c1
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffc0ec0cfcf23ccbf3233c8c0e
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 17358995217
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ffc0ec0cccf23ccbf32f3c8332c3f7c32c30403030c00c103f7332
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 18638995217
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0fd33f7cfd03070c100c0c30f0c00fd
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc0cfc3330ffcf23ccbf3233cbc0e
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 22478995217
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ff03b03333c8f32fccbcf20cc80fdc3f40c100c0c30c307332
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 23758995217
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c3040fd00c0c3003070fd
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff0cec0cc03f303bc0ec3c8cf2f3c80ce
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 719011237
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03bc03300ccbc0fd0fff430f203f3000cc00f30f3f0000c330300003000c1
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 2) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 719011337
noncomputable def c511tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc0f3f0cfcc330f0cf3c0fc30cccc0f030000c33030cf0c00f30
noncomputable def c511tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf33003ccf3c333f0ccc3333c0cf0c33300c3ffc3c00cf3033330c
noncomputable def c511tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c511tll c511tlr
noncomputable def c511trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc830f2f0ff7cffd0fff7c0fd0c3f400c103f333fcc03307ccfd
noncomputable def c511trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0fcfcff3f3ccfc0f3f33cfc033f30ccf30e3c038fc0e3fc3bc333
noncomputable def c511tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c511trl c511trr
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3f00), c511t⟩
theorem c511tll_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tll.values = true := by
  decide +kernel
theorem c511tlr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tlr.values = true := by
  decide +kernel
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c511tll c511tlr (by decide +kernel) c511tll_closed c511tlr_closed
theorem c511trl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511trl.values = true := by
  decide +kernel
theorem c511trr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511trr.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c511trl c511trr (by decide +kernel) c511trl_closed c511trr_closed
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 2) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 719011437
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc0fff0f3fcfc3f033fcfcff3f3f0fc0f3f030000c330303cfc0f0fc
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03bc033ffff403320c3cbf0fd0fff7c0fdffff000c13c3f4fffd
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 2) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 719011457
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03bc0330fff403320c3c800c1f03f4f3f0000c3303003ff033fd
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 2) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 719019237
noncomputable def c514tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf030400c1c0304c0c13003030cc000c30030cc0c330cc
noncomputable def c514tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccb033230ccbc332303f7c0fdccf04f3c1fcf040332
noncomputable def c514tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c514tll c514tlr
noncomputable def c514trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c38f00efc0380f0ecc3c8f0f23cccbf3320c3cbf0f2
noncomputable def c514trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fcc03f3c0fccc3f33fc3bff0ef3c383f0ecfc3bc033
noncomputable def c514tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c514trl c514trr
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c514t⟩
theorem c514tll_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tll.values = true := by
  decide +kernel
theorem c514tlr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tlr.values = true := by
  decide +kernel
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c514tll c514tlr (by decide +kernel) c514tll_closed c514tlr_closed
theorem c514trl_closed : every (GhostNGram.checkLocal c514M c514S 2) c514trl.values = true := by
  decide +kernel
theorem c514trr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514trr.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c514trl c514trr (by decide +kernel) c514trl_closed c514trr_closed
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 2) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 719019257
noncomputable def c515tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c10cf0400c1c030430c10c33330cc000c330300c030c001
noncomputable def c515tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x332c0ccb30323c0cbf032303f7c0fd3cf07f3c1300f43032
noncomputable def c515tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c515tll c515tlr
noncomputable def c515trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f0e33c38c30ef0c380f0e3c038030ef0cc830f2cc3cb030e
noncomputable def c515trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f3f0fcf00f300fcf03f3ffc3bc0330fc3b3f0e3fc3800f3
noncomputable def c515tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249614) c515trl c515trr
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c515t⟩
theorem c515tll_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tll.values = true := by
  decide +kernel
theorem c515tlr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tlr.values = true := by
  decide +kernel
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c515tll c515tlr (by decide +kernel) c515tll_closed c515tlr_closed
theorem c515trl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515trl.values = true := by
  decide +kernel
theorem c515trr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515trr.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249614) c515trl c515trr (by decide +kernel) c515trl_closed c515trr_closed
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 2) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
