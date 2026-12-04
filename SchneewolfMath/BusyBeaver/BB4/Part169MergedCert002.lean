import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1237M : Machine 4 := unpackMachine4 715893357
noncomputable def c1237tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x584a2a27910014c00389e1c0058402a27912145d00000a0c0000000000c00c1c9000003000000227960c00000089e59414
noncomputable def c1237tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x85174f88f2992145d88f28a6485174a88f2992145d28a28a640001623e27912145d00028a6485174028a2992145d3ca28a64
noncomputable def c1237tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1517141139012) c1237tlll c1237tllr
noncomputable def c1237tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x31b4ca28a6620c6d30002998831b4c028a6620545d3ca88f7800530f66279b0545d00a88f7815174a2a23de0545d88f88f78
noncomputable def c1237tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x14c1c0003889400007965050100000f89e585400000000c50131b4e23ca6620c6d32a23d98831b4cf88f662000007960c501
noncomputable def c1237tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 218610557688200) c1237tlrl c1237tlrr
noncomputable def c1237tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1426627010156) c1237tll c1237tlr
noncomputable def c1237trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x16144a28a89d458510002a27516144028a89d4531b3ca6624d00015989e84c4531b00a6624d14c6ca2998934531b88f6624d
noncomputable def c1237trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1627964548000500000c0e000162796303800052a2796851614623ca89d401512a23e27500544f88f89d4014c00000702
noncomputable def c1237trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 97105932886645) c1237trll c1237trlr
noncomputable def c1237trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1614623d9762c585128a65d8b16144f299762c58510000dd8b14c6cf2a24dec531b88f8937b161440299762c531b00a8937b00544a89e756c01513e279d5b00584f66245e8014c3e279b5a0058400e245e801612998917a14c1c0000240c531b28a8937b
noncomputable def c1237tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1426636381018) c1237trl c1237trr
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21712314673) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 23 3 6 0xf6622998a23e23ca88a2a200a8800e23e278a89e88f64f29928a64029989e58f88f2a23e23ca3ca28a28a00a28000a0000c0000), (unpackWindows 8 3 6 0x584531b161440151005305307000140000), c1237t⟩
theorem c1237tlll_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237tlll.values = true := by
  decide +kernel
theorem c1237tllr_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237tllr.values = true := by
  decide +kernel
theorem c1237tll_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1517141139012) c1237tlll c1237tllr (by decide +kernel) c1237tlll_closed c1237tllr_closed
theorem c1237tlrl_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237tlrl.values = true := by
  decide +kernel
theorem c1237tlrr_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237tlrr.values = true := by
  decide +kernel
theorem c1237tlr_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 218610557688200) c1237tlrl c1237tlrr (by decide +kernel) c1237tlrl_closed c1237tlrr_closed
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1426627010156) c1237tll c1237tlr (by decide +kernel) c1237tll_closed c1237tlr_closed
theorem c1237trll_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237trll.values = true := by
  decide +kernel
theorem c1237trlr_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237trlr.values = true := by
  decide +kernel
theorem c1237trl_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 97105932886645) c1237trll c1237trlr (by decide +kernel) c1237trll_closed c1237trlr_closed
theorem c1237trr_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237trr.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1426636381018) c1237trl c1237trr (by decide +kernel) c1237trl_closed c1237trr_closed
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21712314673) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 715893457
noncomputable def c1238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ccc0ef03bccdf3c4ccdc0cb0f1fcf00f1ccf0030f0c033c3cf0cf1
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1238t⟩
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  decide +kernel
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 715893497
noncomputable def c1239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3cfcf033c00c3c30f0f333c
noncomputable def c1239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccc0e3337ccdc0c8c33
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1239t⟩
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tl.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tr.values = true := by
  decide +kernel
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 715901237
noncomputable def c1240tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0f100c3400f13f0c7fc313c3c40c310f0c4f030000c3c030fc0333c31
noncomputable def c1240tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f3fc3cff00efccc8300ecc0cfc0320cccb30cdf0c3430cd300c8f332
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1240t⟩
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240tl.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240tr.values = true := by
  decide +kernel
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 715901257
noncomputable def c1241tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2d6e000e7c1f5b80039f02d6f09f2780b5bce7c9e02d6fc9f2780b5b807c9e02d6f8872781874800018000000000600a748000180dd6e0001430b5b8e7c9e0
noncomputable def c1241tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7d6f39ce7c0b5bf2739f02d6f09ce7c1f5bc2739f02d6f39ce7c1f5be2139f02d6e39ce7c1f5b80739f07d6fcc427c0b5b80739f02d6f884e7c1f5b8e739f0
noncomputable def c1241tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780596742640) c1241tlll c1241tllr
noncomputable def c1241tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1cc42056b750f988150000000ca0400062102810001cc40a04b5bcf939f07d6f3e4e7c0b5bc3939f02d6e3e4e7c1f5b8f939f07d6f0e4e7c2b750000281
noncomputable def c1241tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b778e7cc55000b09f315775bcf9883d017788731540028e7cc552b0e000f89775bf3107a9ba8a01f3074056007cc1d514e000f8940028f98db1
noncomputable def c1241tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83462165) c1241tlrl c1241tlrr
noncomputable def c1241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2154985634288) c1241tll c1241tlr
noncomputable def c1241trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16b09cf976efac273e5dbbeb884f97405a8e73e5dbbea39cf97405a8073e5dbbea01cf974002f27cc55000b39f3156b77ce7cc552eebcc4397405ae213e5d
noncomputable def c1241trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800060e000bcc42b08002c39886dba8a0000e080560000382016a3e4f97405ac393e5dbbeb39cf97405af273e5dbbebc9cf97405acf93e5d
noncomputable def c1241trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24375672413) c1241trll c1241trlr
noncomputable def c1241trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16b3e62f0c05a807cbe32b0e000120c05a8f98bc3016b0e62f0eb77cf98ac2017601f2b8ab77c398ac2adde3e62b08002c398ac2000b3e62b094538000483
noncomputable def c1241trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2efaf27cbe32eea000efcc05ace7cbe3bbeb39f2f8c05af27cbe3bbea39f2f8c05ac27cbe3016b8872f8eefae21cbe3016a39f2f8eefac27cbe3
noncomputable def c1241trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3228339522531) c1241trrl c1241trrr
noncomputable def c1241tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 687442626) c1241trl c1241trr
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987085253717) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 5 0x727c9cf909f073e621c00f93e621cc0f989f270e4c7c9f2739ce709cc739e21300e7cc400018000), (unpackWindows 13 3 5 0xbbdd6e5dd6efa80b5adde02b2b751587514f75140028000), c1241t⟩
theorem c1241tlll_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tlll.values = true := by
  decide +kernel
theorem c1241tllr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tllr.values = true := by
  decide +kernel
theorem c1241tll_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780596742640) c1241tlll c1241tllr (by decide +kernel) c1241tlll_closed c1241tllr_closed
theorem c1241tlrl_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tlrl.values = true := by
  decide +kernel
theorem c1241tlrr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tlrr.values = true := by
  decide +kernel
theorem c1241tlr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83462165) c1241tlrl c1241tlrr (by decide +kernel) c1241tlrl_closed c1241tlrr_closed
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2154985634288) c1241tll c1241tlr (by decide +kernel) c1241tll_closed c1241tlr_closed
theorem c1241trll_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241trll.values = true := by
  decide +kernel
theorem c1241trlr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241trlr.values = true := by
  decide +kernel
theorem c1241trl_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24375672413) c1241trll c1241trlr (by decide +kernel) c1241trll_closed c1241trlr_closed
theorem c1241trrl_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241trrl.values = true := by
  decide +kernel
theorem c1241trrr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241trrr.values = true := by
  decide +kernel
theorem c1241trr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3228339522531) c1241trrl c1241trrr (by decide +kernel) c1241trrl_closed c1241trrr_closed
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 687442626) c1241trl c1241trr (by decide +kernel) c1241trl_closed c1241trr_closed
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987085253717) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 715901277
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30d30c34fc31ff0c400f1030c43c31000c0f030fc0333c31
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3fc3cff3320c03b3033f00c833320c33730cd300c8f332
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 715901337
noncomputable def c1243tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x14503140400052a06947c0000000031404c45300a80f6815f5c000a819057d72a02a0643114e02a03da0015f00a81a5c7d76402a028f1f5d980a80a3c7d764000028300000000003003072400000c000000694503000000206945050015f80a81a5c
noncomputable def c1243tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x57d72a03d98b14c44a81a4d4c57d70000d98b0057e03e25dc8014c81a511520057c00e25dc8530700000903000140000303853112a03e24d0053000001c0800053e271f3114c1c0003889400050e271f310053203e27114000569450c0e
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1425932852253) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x80f8800e280a8002a02a06a069469450a80f2a028000a0000c0000), (unpackWindows 7 3 6 0x15f15f5c5311005305307000140000), c1243t⟩
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tl.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tr.values = true := by
  decide +kernel
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1425932852253) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 715901357
noncomputable def c1244tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3c0f3f0fc3c3ff303c3c0fcf0fccc3fc303ccc3f030000c0f0303f0c0ff30
noncomputable def c1244tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f333fccc3c330ff0cffc33f0cc3cc30fc0cff030f00c3ffc3fff0fc033f30c
noncomputable def c1244tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1244tlll c1244tllr
noncomputable def c1244tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc037300d000373c31003c4c00d030c43031cc0c7ffccfcf30ffcc000c43c31
noncomputable def c1244tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc340f0dccc34c30d0cc34f30dff0373c0d3f034cc0dfc0340c0d0f034030d
noncomputable def c1244tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1244tlrl c1244tlrr
noncomputable def c1244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c1244tll c1244tlr
noncomputable def c1244trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3733cd3f3343ccdcf337fccd3c33430cdcc334ff0d0fc373f0dffc37f0cd
noncomputable def c1244trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc8f3323f0c8cc320f0c8c3320c0cbffcd300cb3fcdfcf343fcd3ff34f032
noncomputable def c1244trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1244trll c1244trlr
noncomputable def c1244trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcccf3f33cccccfc33ff0ccf333fc0cf30333c0cc300e0fcc8ff320f03b3c33
noncomputable def c1244trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcff3f3ccfccf3f3cffcf3cf33f3ccf0f3ffccf30f3fc3cffcf3
noncomputable def c1244trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65331) c1244trrl c1244trrr
noncomputable def c1244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c1244trl c1244trr
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0xfcfcc3300), c1244t⟩
theorem c1244tlll_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tlll.values = true := by
  decide +kernel
theorem c1244tllr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tllr.values = true := by
  decide +kernel
theorem c1244tll_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1244tlll c1244tllr (by decide +kernel) c1244tlll_closed c1244tllr_closed
theorem c1244tlrl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tlrl.values = true := by
  decide +kernel
theorem c1244tlrr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tlrr.values = true := by
  decide +kernel
theorem c1244tlr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1244tlrl c1244tlrr (by decide +kernel) c1244tlrl_closed c1244tlrr_closed
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c1244tll c1244tlr (by decide +kernel) c1244tll_closed c1244tlr_closed
theorem c1244trll_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trll.values = true := by
  decide +kernel
theorem c1244trlr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trlr.values = true := by
  decide +kernel
theorem c1244trl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1244trll c1244trlr (by decide +kernel) c1244trll_closed c1244trlr_closed
theorem c1244trrl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trrl.values = true := by
  decide +kernel
theorem c1244trrr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trrr.values = true := by
  decide +kernel
theorem c1244trr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65331) c1244trrl c1244trrr (by decide +kernel) c1244trrl_closed c1244trrr_closed
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c1244trl c1244trr (by decide +kernel) c1244trl_closed c1244trr_closed
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 715901377
noncomputable def c1245tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c37c30dff0c400f100c343c31cf0c7f00c000c0f030030c4fc31
noncomputable def c1245tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cff0f33c03bf00ecc0ccf332fcccbc032cc334c0320ccc8300e
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1245t⟩
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tl.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tr.values = true := by
  decide +kernel
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 715901437
noncomputable def c1246tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3c0f3f0fc3c3ff303c3c0fcf0fccc3fc303ccc3f030000c0f0303f0c0ff30
noncomputable def c1246tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3f3fcfc3c3f0ff3cffcf3f0fc3ccf0fc3cff0f0f03c3ffc3fff0fc0f3f33c
noncomputable def c1246tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1246tlll c1246tllr
noncomputable def c1246tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc037300d000373c31003c4c00d030c43031cc0c7fffcfcff0fffc000c43c31
noncomputable def c1246tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc340f0dccc34c30d0cc34f30dff0373c0d3f034cc0dfc0340c0d0f034030d
noncomputable def c1246tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1246tlrl c1246tlrr
noncomputable def c1246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c1246tll c1246tlr
noncomputable def c1246trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3733cd3f3343ccdcf337fccd3c33430cdcc334ff0d0fc373f0dffc37f0cd
noncomputable def c1246trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc8f3323f0c8cc320f0c8c3320c0cbffcd300cb3fcdfcf343fcd3ff34f032
noncomputable def c1246trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1246trll c1246trlr
noncomputable def c1246trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcccf3f33cccccfc33ff0ccf333fc0cf30333c0cc300e0fcc8ff320f03b3c33
noncomputable def c1246trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcff3f3ccfccf3f3cffcf3cf33f3ccf0f3ffccf30f3fc3cffcf3
noncomputable def c1246trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65331) c1246trrl c1246trrr
noncomputable def c1246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c1246trl c1246trr
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0xfcfcc3300), c1246t⟩
theorem c1246tlll_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tlll.values = true := by
  decide +kernel
theorem c1246tllr_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tllr.values = true := by
  decide +kernel
theorem c1246tll_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1246tlll c1246tllr (by decide +kernel) c1246tlll_closed c1246tllr_closed
theorem c1246tlrl_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tlrl.values = true := by
  decide +kernel
theorem c1246tlrr_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tlrr.values = true := by
  decide +kernel
theorem c1246tlr_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1246tlrl c1246tlrr (by decide +kernel) c1246tlrl_closed c1246tlrr_closed
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c1246tll c1246tlr (by decide +kernel) c1246tll_closed c1246tlr_closed
theorem c1246trll_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246trll.values = true := by
  decide +kernel
theorem c1246trlr_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246trlr.values = true := by
  decide +kernel
theorem c1246trl_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1246trll c1246trlr (by decide +kernel) c1246trll_closed c1246trlr_closed
theorem c1246trrl_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246trrl.values = true := by
  decide +kernel
theorem c1246trrr_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246trrr.values = true := by
  decide +kernel
theorem c1246trr_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65331) c1246trrl c1246trrr (by decide +kernel) c1246trrl_closed c1246trrr_closed
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c1246trl c1246trr (by decide +kernel) c1246trl_closed c1246trr_closed
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 715901457
noncomputable def c1247tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d6ee9f2780b5bc1dc9e02d6e39f278375b800058c00000000600a74800018061d20000600b5b807c9e0
noncomputable def c1247tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d6f39ce7c0b5b8e739f02d6ee9ce7c0b5b80739f02d6fc9f2780b5b80039f02d6f883a7c0b5bc1d39f0
noncomputable def c1247tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780558387680) c1247tlll c1247tllr
noncomputable def c1247tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1cc4205400062102810001cc40a06b7580002812d6e3e4e7c0b5bbb939f02d6f3e4e7c00000003281
noncomputable def c1247tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x177077315775bf31072d000a3e636c56538003e2500013e62056eb2807cc1d015801f3074ac38003e25
noncomputable def c1247tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986495019029) c1247tlrl c1247tlrr
noncomputable def c1247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780596099568) c1247tll c1247tlr
noncomputable def c1247trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16ae9cf97405ac1d3e5d016a39cf974bbae20ee5d000ae9f3154002ce7cc55000bc9f315405a8073e5d
noncomputable def c1247trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000183aeb2800038201580000e0805acf93e5d016bc9cf97405a8f93e5d016aee4f974002bb9886d
noncomputable def c1247trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24375672413) c1247trll c1247trlr
noncomputable def c1247trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2eea000efcc05ace7cbe3016bc9f2f8c05a8e7cbe3016a01f2f8c05ac1dcbe3016ae9f2f8c05abb98bc32b0e000120c05a8f98bc3017601f2b880028f98ac2000aee62b08002cf98ac2594e000120c05acf98bc3
noncomputable def c1247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 791743170) c1247trl c1247trr
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 686279765) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 22 3 5 0x393e4e7c74f839f20ee007c9f30ee607cc4f9377263e4f939ce7374e639ce0e98073e62188380018000), (unpackWindows 11 3 5 0x2ef75b9775016a02b2b759587594f75940028000), c1247t⟩
theorem c1247tlll_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tlll.values = true := by
  decide +kernel
theorem c1247tllr_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tllr.values = true := by
  decide +kernel
theorem c1247tll_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780558387680) c1247tlll c1247tllr (by decide +kernel) c1247tlll_closed c1247tllr_closed
theorem c1247tlrl_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tlrl.values = true := by
  decide +kernel
theorem c1247tlrr_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tlrr.values = true := by
  decide +kernel
theorem c1247tlr_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986495019029) c1247tlrl c1247tlrr (by decide +kernel) c1247tlrl_closed c1247tlrr_closed
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780596099568) c1247tll c1247tlr (by decide +kernel) c1247tll_closed c1247tlr_closed
theorem c1247trll_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247trll.values = true := by
  decide +kernel
theorem c1247trlr_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247trlr.values = true := by
  decide +kernel
theorem c1247trl_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24375672413) c1247trll c1247trlr (by decide +kernel) c1247trll_closed c1247trlr_closed
theorem c1247trr_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247trr.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 791743170) c1247trl c1247trr (by decide +kernel) c1247trl_closed c1247trr_closed
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 686279765) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 715901477
noncomputable def c1248tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d6ee9f2780b5be1dc9e02d6e39f278375b800058c00000000601674800018061d20000600b5b807c9e0
noncomputable def c1248tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d6f39ce7c0b5b8e739f02d6ee9ce7c0b5b80739f02d6fc9f2780b5b80039f02d6fcc3a7c0b5be1d39f0
noncomputable def c1248tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780558387680) c1248tlll c1248tllr
noncomputable def c1248tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa39f31540028f98db101778773154ac38003e25015801f3076eb38003e25dd6e3e61cb40004f988150001cc40a0400073108150000000ca04b5b8f939f02d6eee4e7c0b5bcf939f000018840a06b75807cc1d
noncomputable def c1248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780596099568) c1248tll c1248tlr
noncomputable def c1248trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa000183ab75800038201580000e0805acf93e5d016a3e4f97405abb93e5d000aee621b405ace73e5d016a39cf97405aba73e5d016a01cf974002ce7cc55000bc9f3154bbaf30ee5d016b874f97405af273e5d
noncomputable def c1248trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2eea000efcc05ace7cbe3016bc9f2f8c05a8e7cbe3016a01f2f8c05ae1dcbe3016ae9f2f8c05abb98bc32b0e000120c05a8f98bc3017601f2b880028f98ac2000aee62b08002cf98ac2bace000120c05acf98bc3
noncomputable def c1248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 791743170) c1248trl c1248trr
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732417109) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 22 3 5 0x393e4e7c74f839f30ee007c9f30ee607cc4f9377263e4f939ce7374e639cf0e98073e621cc380018000), (unpackWindows 10 3 5 0x5deeb72eea02d405656eb2b0f759c0028000), c1248t⟩
theorem c1248tlll_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tlll.values = true := by
  decide +kernel
theorem c1248tllr_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tllr.values = true := by
  decide +kernel
theorem c1248tll_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780558387680) c1248tlll c1248tllr (by decide +kernel) c1248tlll_closed c1248tllr_closed
theorem c1248tlr_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tlr.values = true := by
  decide +kernel
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780596099568) c1248tll c1248tlr (by decide +kernel) c1248tll_closed c1248tlr_closed
theorem c1248trl_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248trl.values = true := by
  decide +kernel
theorem c1248trr_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248trr.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 791743170) c1248trl c1248trr (by decide +kernel) c1248trl_closed c1248trr_closed
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732417109) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 715901497
noncomputable def c1249tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb5bce739f02d6fc9ce7c0b5bf1d39f02d6fc9f2780b5b8f8e9f02d6ee9ce7c0b5bf1dc9e02d6ee9f2782eb48000180000000006018748000180dd6e0001630b5bce7c9e0
noncomputable def c1249tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa3e636c405df1dcc552b0e000f896b758003e25dd6e01f1cb4000731081500013e6205400062102812d6f3e4e7c000000032810001cc40a04056007cc1d
noncomputable def c1249tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780538558960) c1249tll c1249tlr
noncomputable def c1249trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1580000e08002800060e016aee4f97405acf93e5d000aee621b405aba73e5d016b39cf974bba8f8ee5d000b39f3154002f27cc55016bc74f97405af273e5d
noncomputable def c1249trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16bc9f2f8cbba8003bf3016bc772f8c05aba7cbe3016b39f2f8eb758000483016aee62f0c05d807cae2000aee62b08002cf98ac22b0e000120c05acf98bc3
noncomputable def c1249tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 791743170) c1249trl c1249trr
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732417109) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x727c9cf8e9f38ee007c9f30ee627c9bb93e4e739cdd39f1d3e6203e380018000), (unpackWindows 9 3 5 0xbbdd6e5dd405a80acadd6561c0028000), c1249t⟩
theorem c1249tll_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249tll.values = true := by
  decide +kernel
theorem c1249tlr_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249tlr.values = true := by
  decide +kernel
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780538558960) c1249tll c1249tlr (by decide +kernel) c1249tll_closed c1249tlr_closed
theorem c1249trl_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249trl.values = true := by
  decide +kernel
theorem c1249trr_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249trr.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 791743170) c1249trl c1249trr (by decide +kernel) c1249trl_closed c1249trr_closed
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732417109) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1250M : Machine 4 := unpackMachine4 715901537
noncomputable def c1250tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x39d31f5d16ce0014c7d745b3815d31f5d16ce0c74c7d745b380000174510c01d4d500000b0c0000000000c00c1c9000003003872400000c0000007d745114
noncomputable def c1250tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x14b7d745d0e39d00b7d74c15d4c000b7d50e7530002df5438e39f5d16ce0015d00b7d74c14c39f5d16ce1d30e7d745b3830e39f5d16ce0c39d00b7d74c
noncomputable def c1250tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 518198498974520) c1250tlll c1250tllr
noncomputable def c1250tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x38e1c00038094c38e0038181d38e3800e0607453070000e025000000003140400004510c50174c38b7d745d0c38e2df5d17438e38b7d745d0014c0038181d
noncomputable def c1250tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x75d75745b74c4575d5d16dd3131d75745b74c4e75d5d16dd3174c75745b74c4c39d5d16dd3100015745b74c4015d5d16dd3114c75745b74c4e39d5d16dd31
noncomputable def c1250tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21710118193) c1250tlrl c1250tlrr
noncomputable def c1250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91320365732212) c1250tll c1250tlr
noncomputable def c1250trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x74c39745b74e4e74c5d16dd3975d31745b74e4530e5d16dd3900531745b74e4574c5d16dd3974c38381874e4c38e0e061d3938e38381874e4c74c5d16dd39
noncomputable def c1250trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x39d30b7d73918014c7d744e4615d30b7d73918c74c2df5ce46000140000303800055d144c0e38e39745b74e4014c0000070238e3800001c08e38e00000e2e
noncomputable def c1250trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 215016214551865) c1250trll c1250trlr
noncomputable def c1250trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x30e75f5d131b8015d7d744c6e14c75f5d131b9d31d7d744c6e0057400e04d88c39d0038136214c38b7d73919d30e00b7ce5e30e3802df3978e39d00381362
noncomputable def c1250trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x39d4c0003560c53070000090338e1c0000240c57530000d58375d75f5d131b8c38e0002ce7e15d75f5d131b8c75d7d744c6e39d75f5d131b8e38e0002ce7e
noncomputable def c1250trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 250265554144366) c1250trrl c1250trrr
noncomputable def c1250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 518197165280838) c1250trl c1250trr
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91319829929273) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x38002df2df5df5d15d144000b0000c0000), (unpackWindows 24 3 6 0x75d74e75d31d74575d38e74c39d74c74531d00574e75315d4ce38e30e39d30e14c39d74c39d30c74c15d30014c38e1c5307000140000), c1250t⟩
theorem c1250tlll_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tlll.values = true := by
  decide +kernel
theorem c1250tllr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tllr.values = true := by
  decide +kernel
theorem c1250tll_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 518198498974520) c1250tlll c1250tllr (by decide +kernel) c1250tlll_closed c1250tllr_closed
theorem c1250tlrl_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tlrl.values = true := by
  decide +kernel
theorem c1250tlrr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tlrr.values = true := by
  decide +kernel
theorem c1250tlr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21710118193) c1250tlrl c1250tlrr (by decide +kernel) c1250tlrl_closed c1250tlrr_closed
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91320365732212) c1250tll c1250tlr (by decide +kernel) c1250tll_closed c1250tlr_closed
theorem c1250trll_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250trll.values = true := by
  decide +kernel
theorem c1250trlr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250trlr.values = true := by
  decide +kernel
theorem c1250trl_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 215016214551865) c1250trll c1250trlr (by decide +kernel) c1250trll_closed c1250trlr_closed
theorem c1250trrl_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250trrl.values = true := by
  decide +kernel
theorem c1250trrr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250trrr.values = true := by
  decide +kernel
theorem c1250trr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 250265554144366) c1250trrl c1250trrr (by decide +kernel) c1250trrl_closed c1250trrr_closed
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 518197165280838) c1250trl c1250trr (by decide +kernel) c1250trl_closed c1250trr_closed
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91319829929273) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 715901557
noncomputable def c1251tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3c0f3f0fc3c3ff303c3c0fcf0fccc3fc303ccc3f030000c0f0303f0c0ff30
noncomputable def c1251tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3f3fcfc3c3f0ff3cffcf3f0fc3ccf0fc3cff0f0f03c3ffc3fff0fc0f3f33c
noncomputable def c1251tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1251tlll c1251tllr
noncomputable def c1251tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc037300d000373c31003c4c00d030c43031cc0c7fffcfcff0fffc000c43c31
noncomputable def c1251tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc340f0dccc34c30d0cc34f30dff0373c0d3f034cc0dfc0340c0d0f034030d
noncomputable def c1251tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1251tlrl c1251tlrr
noncomputable def c1251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c1251tll c1251tlr
noncomputable def c1251trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3733cd3f3343ccdcf337fccd3c33430cdcc334ff0d0fc373f0dffc37f0cd
noncomputable def c1251trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc8f3323f0c8cc320f0c8c3320c0cbffcd300cb3fcdfcf343fcd3ff34f032
noncomputable def c1251trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1251trll c1251trlr
noncomputable def c1251trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcccf3f33cccccfc33ff0ccf333fc0cf30333c0cc300e0fcc8ff320f03b3c33
noncomputable def c1251trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcff3f3ccfccf3f3cffcf3cf33f3ccf0f3ffccf30f3fc3cffcf3
noncomputable def c1251trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65331) c1251trrl c1251trrr
noncomputable def c1251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c1251trl c1251trr
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0xfcfcc3300), c1251t⟩
theorem c1251tlll_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tlll.values = true := by
  decide +kernel
theorem c1251tllr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tllr.values = true := by
  decide +kernel
theorem c1251tll_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1251tlll c1251tllr (by decide +kernel) c1251tlll_closed c1251tllr_closed
theorem c1251tlrl_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tlrl.values = true := by
  decide +kernel
theorem c1251tlrr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tlrr.values = true := by
  decide +kernel
theorem c1251tlr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1251tlrl c1251tlrr (by decide +kernel) c1251tlrl_closed c1251tlrr_closed
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c1251tll c1251tlr (by decide +kernel) c1251tll_closed c1251tlr_closed
theorem c1251trll_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251trll.values = true := by
  decide +kernel
theorem c1251trlr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251trlr.values = true := by
  decide +kernel
theorem c1251trl_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1251trll c1251trlr (by decide +kernel) c1251trll_closed c1251trlr_closed
theorem c1251trrl_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251trrl.values = true := by
  decide +kernel
theorem c1251trrr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251trrr.values = true := by
  decide +kernel
theorem c1251trr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65331) c1251trrl c1251trrr (by decide +kernel) c1251trrl_closed c1251trrr_closed
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c1251trl c1251trr (by decide +kernel) c1251trl_closed c1251trr_closed
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 715901577
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c34030dc0c3400f13f0c7fc31c03c43c31330c7cc31030c400303c0c3f03cc30c73c31
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3cf30333c3cff0ce0c038f0ce0c0cff332cccc8f332300c830cdcc33700320cccbc00e
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 1995909217
noncomputable def c1253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbcf13337ccd03c70f100c3030f0c0cf1
noncomputable def c1253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3c3bf0e30cc30ec3c8c0ef03b30e
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1253t⟩
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  decide +kernel
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 3275909217
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323337ccdc0c80f100c3c30c0c70f1
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ffc38c33f0cf30ec3c8c0e0c38f0e
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 4555909217
noncomputable def c1255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0f303830ecc38ccdc0c80f100c3c30c3c40f2
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1255t⟩
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  decide +kernel
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 9675909217
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c8ccdf334032c3c400d00c3c3003c700d
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303ff0e30cfc330c3b30e03cb0f23038f0e
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 10955909217
noncomputable def c1257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fcc38c33303800ec03830ec0c8ccd00c80f100c3c30c3c40f2
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1257t⟩
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  decide +kernel
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 14795909217
noncomputable def c1258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f303830ecc38ccdc0c80f100c3c30c3c40f2
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1258t⟩
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  decide +kernel
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 16075909217
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccdc0c80f100c3c30f0c70f1
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ffc38c33f0cf30ec3c8c0e0c38f0e
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 17355909217
noncomputable def c1260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2f337032f0cb0f100c3c3003c4ccd
noncomputable def c1260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc33f0ccf0e303830ecc3bf0e
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1260t⟩
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  decide +kernel
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 18635909217
noncomputable def c1261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbccdc0cb0f100c3c3003c4ccd
noncomputable def c1261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc33f0ccf0e303830ecc3bf0e
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1261t⟩
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tl.values = true := by
  decide +kernel
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tr.values = true := by
  decide +kernel
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 23755909217
noncomputable def c1262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff0ce30cf30e303830e03380f200cb032c3c4030f0c00f1333400e
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1262t⟩
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  decide +kernel
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 1995917217
noncomputable def c1263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3cc330c3cc0ec0cb00e3338ccd0fc73f103c4030f0c00f0c3c4032
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1263t⟩
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  decide +kernel
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 3275917217
noncomputable def c1264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3cc0e30cc30fc3c4ccd00c3c3003c7032
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1264t⟩
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  decide +kernel
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 4555917217
noncomputable def c1265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30f3038c33303cccdc0c80f100c3c30c3c40f2
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1265t⟩
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  decide +kernel
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 8395917217
noncomputable def c1266tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a8e000e894004c26f7d00000000ca0400052136150013484dec0004bdef7d0000000006014748000180000a3a426a0004cdef7d0
noncomputable def c1266tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55007481f000109b120c0003df4483000137d120c002800050e000137be894000426fa2501540000e08aa38000483
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64944677) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xe9484c748426f9bdef7bc0018000), (unpackWindows 4 3 5 0x154551c0028000), c1266t⟩
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tl.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tr.values = true := by
  decide +kernel
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64944677) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 16075917217
noncomputable def c1267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cfcc33303bc0e0cffccdf3c4ccdc3c4030f0c00f133c7032
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1267t⟩
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  decide +kernel
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 17355917217
noncomputable def c1268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f337032f0cb0f100c3c3003c4ccd
noncomputable def c1268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3f3038c33f0cc33f
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1268t⟩
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tl.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tr.values = true := by
  decide +kernel
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 21195917217
noncomputable def c1269tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a8e000e894004c66f7d00000000ca040005233615001348cdec0004bdef7d0000000006014748000180000a3a466a0004cdef7d0
noncomputable def c1269tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55007489f000119b120c0003df4483000137d120c002800050e000137be894000466fa2501540000e08aa38000483
noncomputable def c1269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64944677) c1269tl c1269tr
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xe948cc748c66f9bdef7bc0018000), (unpackWindows 4 3 5 0x154551c0028000), c1269t⟩
theorem c1269tl_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269tl.values = true := by
  decide +kernel
theorem c1269tr_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269tr.values = true := by
  decide +kernel
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64944677) c1269tl c1269tr (by decide +kernel) c1269tl_closed c1269tr_closed
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 22475917217
noncomputable def c1270tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f0fcfc0fcf0ff3c033f03c3c3f0f0000c0f0300c3c03cf0
noncomputable def c1270tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0334fcf1ff3c4c0cd033c43cf13ffc3fff0003c73cf1
noncomputable def c1270tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1270tlll c1270tllr
noncomputable def c1270tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cdf0f34fccdff33403cdf33343ccdcc3340ccd333373ccd
noncomputable def c1270tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff343fcdcff34ffcd03f34cfcdccf34f3cdfcf37cfcd
noncomputable def c1270tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1270tlrl c1270tlrr
noncomputable def c1270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1270tll c1270tlr
noncomputable def c1270trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330e3cc38cff2f3fc8300ef33c8c3f2303cbc0f2333cbc3f2
noncomputable def c1270trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccf33333cccff333cc0cc03330fc38ff0effc383333
noncomputable def c1270trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c1270trll c1270trlr
noncomputable def c1270trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccffc33f0ccff333fcc0fc033fcfcccff33ffcccc33f
noncomputable def c1270trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffff30ffcf3ff33ffcfcfcff3f33cffcf3f0fcffff3f
noncomputable def c1270trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3903) c1270trrl c1270trrr
noncomputable def c1270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c1270trl c1270trr
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c1270t⟩
theorem c1270tlll_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tlll.values = true := by
  decide +kernel
theorem c1270tllr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tllr.values = true := by
  decide +kernel
theorem c1270tll_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1270tlll c1270tllr (by decide +kernel) c1270tlll_closed c1270tllr_closed
theorem c1270tlrl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tlrl.values = true := by
  decide +kernel
theorem c1270tlrr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tlrr.values = true := by
  decide +kernel
theorem c1270tlr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1270tlrl c1270tlrr (by decide +kernel) c1270tlrl_closed c1270tlrr_closed
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1270tll c1270tlr (by decide +kernel) c1270tll_closed c1270tlr_closed
theorem c1270trll_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270trll.values = true := by
  decide +kernel
theorem c1270trlr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270trlr.values = true := by
  decide +kernel
theorem c1270trl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c1270trll c1270trlr (by decide +kernel) c1270trll_closed c1270trlr_closed
theorem c1270trrl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270trrl.values = true := by
  decide +kernel
theorem c1270trrr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270trrr.values = true := by
  decide +kernel
theorem c1270trr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3903) c1270trrl c1270trrr (by decide +kernel) c1270trrl_closed c1270trrr_closed
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c1270trl c1270trr (by decide +kernel) c1270trl_closed c1270trr_closed
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 23755917217
noncomputable def c1271tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2cc3340032300cb00f1000c0f030003c430cd
noncomputable def c1271tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc38000e0c0383cf2033cb0cf2333cb3cf2
noncomputable def c1271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1271tll c1271tlr
noncomputable def c1271trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf338ccce0f3380cce30c3800cec033b0cce
noncomputable def c1271trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccfc333fcccff033fcc0cc303f00cfcc33f
noncomputable def c1271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c1271trl c1271trr
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197390) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c1271t⟩
theorem c1271tll_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tll.values = true := by
  decide +kernel
theorem c1271tlr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tlr.values = true := by
  decide +kernel
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1271tll c1271tlr (by decide +kernel) c1271tll_closed c1271tlr_closed
theorem c1271trl_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271trl.values = true := by
  decide +kernel
theorem c1271trr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271trr.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c1271trl c1271trr (by decide +kernel) c1271trl_closed c1271trr_closed
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197390) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 715933537
noncomputable def c1272tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcffc3c3c33f33f000c3c300fc0ff0
noncomputable def c1272tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1cff0ffcfff30f1
noncomputable def c1272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1272tll c1272tlr
noncomputable def c1272trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e00cb0320038ffdf3f43fdcff7ffd
noncomputable def c1272trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cf38fceff3bcce033b0ce33383ce
noncomputable def c1272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1272trl c1272trr
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1272t⟩
theorem c1272tll_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tll.values = true := by
  decide +kernel
theorem c1272tlr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tlr.values = true := by
  decide +kernel
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1272tll c1272tlr (by decide +kernel) c1272tll_closed c1272tlr_closed
theorem c1272trl_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272trl.values = true := by
  decide +kernel
theorem c1272trr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272trr.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1272trl c1272trr (by decide +kernel) c1272trl_closed c1272trr_closed
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 715973237
noncomputable def c1273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038c33c3c4cfdc0c83cccf3000c00c3c3003300f1
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1273t⟩
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  decide +kernel
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 715973257
noncomputable def c1274tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccffc03cccf333f000c3c300fc0ff0
noncomputable def c1274tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc40fdc3f73f103c70f10fc4ff1
noncomputable def c1274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1274tll c1274tlr
noncomputable def c1274trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ec0c800ec03bffd0ff73fd3ff4032
noncomputable def c1274trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccfceff383cec338ccef33b3ce
noncomputable def c1274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1274trl c1274trr
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1274t⟩
theorem c1274tll_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tll.values = true := by
  decide +kernel
theorem c1274tlr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tlr.values = true := by
  decide +kernel
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1274tll c1274tlr (by decide +kernel) c1274tll_closed c1274tlr_closed
theorem c1274trl_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274trl.values = true := by
  decide +kernel
theorem c1274trr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274trr.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1274trl c1274trr (by decide +kernel) c1274trl_closed c1274trr_closed
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 715973277
noncomputable def c1275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce30cc00e00cb03230380f1c3c43cc00c3c30cf30cfd
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1275t⟩
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  decide +kernel
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 715973397
noncomputable def c1276tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xdd8ca0550c807b6c80000000ca06f756dbbac02dd5b6eeb021756dbbac0017201edb200556dbbac0541401ee470004edbb6b80001b6edc50000000018051d200006000006dbb180015401ee4715056dbbac0
noncomputable def c1276tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1540000e0a0a80f6dde5baa03db77940028f6dde585eeddd6ea6f7bb775ba92aa03db779550bb775ba9baa0ddd6ea405bb775ba92aa0ddd6ea60a38003da50000ddb7694002b775ba982a0ddd6ea4b7bb775ba9
noncomputable def c1276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731083980197) c1276tll c1276tlr
noncomputable def c1276trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1543db61baf7bedbb5565414000e1b8b7bedbb556016fb6ed55950bedbb55685efb6ed55a0a86dbb536baa001ed4d8aa86dbb5362aa001ed4d8002800050e82a00001438002edbb50e82a001ed4daea86dbb536
noncomputable def c1276trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ea80f72cab2aa03dcb2ae0a80f72cab0000ddb920caa38000483828e000120c0028f72cab85d4ddb61b9505376d86e2dd4ddb61baf750f6d86e2dd43db61ba1750f6d86e0154ddb61baf75376d86e
noncomputable def c1276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444467365998) c1276trl c1276trr
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444451189634) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x36dd807b6eda3db40018000), (unpackWindows 17 3 5 0x5ef785ee5bdd50b80b7baa10540aa85eea85d45ba950500aa828e551c0028000), c1276t⟩
theorem c1276tll_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tll.values = true := by
  decide +kernel
theorem c1276tlr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tlr.values = true := by
  decide +kernel
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731083980197) c1276tll c1276tlr (by decide +kernel) c1276tll_closed c1276tlr_closed
theorem c1276trl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276trl.values = true := by
  decide +kernel
theorem c1276trr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276trr.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444467365998) c1276trl c1276trr (by decide +kernel) c1276trl_closed c1276trr_closed
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444451189634) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 715973437
noncomputable def c1277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf0323038cfd03c70f1f3f4ffc0ff33fc33f0030f0c3c3cf3f3ffc
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1277t⟩
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  decide +kernel
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 715973457
noncomputable def c1278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cccfdc0c8c0ecff00f100c3c300ff30f1
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1278t⟩
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  decide +kernel
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 715973477
noncomputable def c1279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce30cf00e00cb03230380f1c3c43fc00c3c30cff0cfd
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1279t⟩
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  decide +kernel
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 715973537
noncomputable def c1280tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcffc03fccff33f000c3c300fc0ff0
noncomputable def c1280tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7ff133f73f103c70f10fc4ff1
noncomputable def c1280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1280tll c1280tlr
noncomputable def c1280trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303800ec038032cff4ffdfff7032
noncomputable def c1280trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccfceff383cec338ccef33b3ce
noncomputable def c1280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1280trl c1280trr
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1280t⟩
theorem c1280tll_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tll.values = true := by
  decide +kernel
theorem c1280tlr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tlr.values = true := by
  decide +kernel
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1280tll c1280tlr (by decide +kernel) c1280tll_closed c1280tlr_closed
theorem c1280trl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280trl.values = true := by
  decide +kernel
theorem c1280trr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280trr.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1280trl c1280trr (by decide +kernel) c1280trl_closed c1280trr_closed
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 715973557
noncomputable def c1281tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcffc03fccff33f000c3c300fc0ff0
noncomputable def c1281tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7ff133f73f103c70f10fc4ff1
noncomputable def c1281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1281tll c1281tlr
noncomputable def c1281trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303800ec038032cff4ffdfff7032
noncomputable def c1281trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccfceff383cec338ccef33b3ce
noncomputable def c1281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1281trl c1281trr
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1281t⟩
theorem c1281tll_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tll.values = true := by
  decide +kernel
theorem c1281tlr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tlr.values = true := by
  decide +kernel
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1281tll c1281tlr (by decide +kernel) c1281tll_closed c1281tlr_closed
theorem c1281trl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281trl.values = true := by
  decide +kernel
theorem c1281trr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281trr.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1281trl c1281trr (by decide +kernel) c1281trl_closed c1281trr_closed
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 715981217
noncomputable def c1282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd0ff4cfdf3f73fd3fc43f1cfc40f100c3c30c3c7ff1
noncomputable def c1282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce30cf3cef3383ce3f380cec33b00ec0c800e3038cce
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1282t⟩
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tl.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tr.values = true := by
  decide +kernel
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 715989217
noncomputable def c1283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce30cc0ce0038c0e0f38cfd00c80f100c3c30c3c7032
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1283t⟩
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  decide +kernel
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 4555997217
noncomputable def c1284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0ce0038c0e30cccfd00c80f100c3c30c3c7032
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1284t⟩
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  decide +kernel
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 16075997217
noncomputable def c1285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcc0e30cc3ffc3c4cfd00c3c3003c7032
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1285t⟩
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  decide +kernel
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 17355997217
noncomputable def c1286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffcccec038c0e30cccfd00c80f100c3c30c3c7032
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1286t⟩
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  decide +kernel
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 18635997217
noncomputable def c1287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303bcfdc0cb0f100c3c3003c4cfd
noncomputable def c1287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff0cfc3f33fc3ff
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1287t⟩
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  decide +kernel
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 22475997217
noncomputable def c1288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x320c3f730fd3ffc43ff1cffc7fff133fc40ff1c3fc400f1000c0f030c03c7cff1
noncomputable def c1288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fffc3ff00ffc3033cc0cf03ff3cf3833ceccf38c0cec0038300ef033bf3ce
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1288t⟩
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tl.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tr.values = true := by
  decide +kernel
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 23755997217
noncomputable def c1289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38c0e0fcb3f23fc8cfd00c80f100c3c30c3c7032
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff3f38c33c3383cecf38cff
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1289t⟩
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tl.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 1035877257
noncomputable def c1290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f103330cc00c00f0c3c00f1
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33333bcce00cf00e0034032c0c8c0e
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1290t⟩
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 1035893257
noncomputable def c1291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e30cf032f3c400d30380f1c3c40cc00c3030c330cf1
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1291t⟩
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  decide +kernel
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 1035973257
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc40cc00c00f0c3c30cc
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333038ccef33b032ffc403d00cb00e
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 1035997257
noncomputable def c1293tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbab40cb6b00aad032dac082b40cb6b015a8000991c0000000060000055e918001540026470002832daa8
noncomputable def c1293tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1540000e0b50565b5be955d596d6fa75090000ca50000f48ca0400065b57952aa4000329405565b5be9
noncomputable def c1293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1293tll c1293tlr
noncomputable def c1293trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aae0cb5558aad65b583e56a00cb555b5050019d36000a0001438002d5e950e0154dabf4995750019d36
noncomputable def c1293trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56a00065b2c00036af48301540065b2caa38000483baae0cb555a0ad0000866bab4000219b5038000483
noncomputable def c1293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245063267670) c1293trl c1293trr
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1488206168962) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xce5b56d5e0cb6af48000), (unpackWindows 12 3 5 0xbab50568aad5d5782ae555d5a82aead41402a80028000), c1293t⟩
theorem c1293tll_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tll.values = true := by
  decide +kernel
theorem c1293tlr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tlr.values = true := by
  decide +kernel
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1293tll c1293tlr (by decide +kernel) c1293tll_closed c1293tlr_closed
theorem c1293trl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trl.values = true := by
  decide +kernel
theorem c1293trr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trr.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245063267670) c1293trl c1293trr (by decide +kernel) c1293trl_closed c1293trr_closed
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1488206168962) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 6155845297
noncomputable def c1294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f103330cc00c00f0c3c00f1
noncomputable def c1294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33803330ccc0e00cb032c038cce
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1294t⟩
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  decide +kernel
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 8715845297
noncomputable def c1295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33003cc0ef3c7032f0380f1c3c40cc00c3030c330cf1
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1295t⟩
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  decide +kernel
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 21515845297
noncomputable def c1296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc40cc00c00f0c3c30cc
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333bcce30cf00effc4032c0c8c0e
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1296t⟩
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 1035853337
noncomputable def c1297tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccd300c8cfcc33330c3cc003c4030c03c303330000c00c300fcc0c0cc
noncomputable def c1297tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfcf3ff3cfccf30f3cf3cf3033cf0cc300e30cc8cf320f03b3333
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1297t⟩
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tl.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tr.values = true := by
  decide +kernel
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 1035861337
noncomputable def c1298t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303303334c0320c03800f1000c0333030330030d
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1298t⟩
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298t.values = true := by
  decide +kernel
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 1035933337
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfd300c8cfcc33330c3cc003c4330c0fc303f30000c0333003030c0cc
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfcf3ff3cfccf30f3cf3cf3033cf0cc300e30cc8cf320f03b3333
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 1035941337
noncomputable def c1300tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf400f13c3c7f0f1fccc0c0cc000c033303ccc3c0cc
noncomputable def c1300tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cfc0320c03bf00e3f3f7fcfdfccf40cfd0f3f4c032
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c1300t⟩
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300tl.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300tr.values = true := by
  decide +kernel
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 2315845357
noncomputable def c1301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc70cc00c30300330331
noncomputable def c1301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f303bc0e30cccf233c7cf1c0cbcf2
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1301t⟩
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tl.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tr.values = true := by
  decide +kernel
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 4875845357
noncomputable def c1302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f3038c3333cb0f1c0cbcf2fcc73313cc70cc00c00cc0cc40f1
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1302t⟩
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  decide +kernel
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 11275845357
noncomputable def c1303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc0e30cfcf2c0c8cf230380f13cc7f310cc403003330ccccc70f1
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1303t⟩
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  decide +kernel
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 12555845357
noncomputable def c1304tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x529a51c8527c14a69c52149f0529a01c8527c14a69072149f0000051064e140000000000c000000410243000000144090c00014a0002521c
noncomputable def c1304tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1400002838014a721497690052800001c08000500949729000000003140400004090c50100001064e1404014a52149769
noncomputable def c1304tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90823287394940) c1304tlll c1304tllr
noncomputable def c1304tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x529a71c51f4214a6807147d08529a41c51f4214a6947147d08000551064d3a0001544092838014a51041a2600529c5106898529a71441f42
noncomputable def c1304tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1c510240c528700000903000014410240c529751c84d4a14a5dc5213528529701c84d4a14a5d07213528529771c84d4a
noncomputable def c1304tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1473173933386) c1304tlrl c1304tlrr
noncomputable def c1304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22565505550) c1304tll c1304tlr
noncomputable def c1304trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x529751c7143714a5dc51c50dc529701c7143714a5d071c50dc015700071437000010714405c55cd00001c2700015c51064ac000551071437
noncomputable def c1304trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x29a7c071c854ca69f5107215329a7dc51c854ca69f71c5214329a7c0714850ca69f41c5214329a7d4714850ca69f00072153
noncomputable def c1304trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90810402411575) c1304trll c1304trlr
noncomputable def c1304trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x297350714721c014d71441c67297340714721c014a51c5105f29a7d471c854ca69f71c72153000140714417c014a71c5105f
noncomputable def c1304trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x29735c71c721ca5cd41c71c8729735471c721ca5cd71471c8729735c714721ca5cd00071c8729735441c721ca5cd01c71c87
noncomputable def c1304trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 182301258751111) c1304trrl c1304trrr
noncomputable def c1304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183202933580115) c1304trl c1304trr
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1900285975) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 23 3 6 0x1c72151c85072101c85c52171c71471c41c70071c71471441c00071441971c51471441c500714714414410510250409000240000), (unpackWindows 6 3 6 0x14a6852970055c014a000140000), c1304t⟩
theorem c1304tlll_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tlll.values = true := by
  decide +kernel
theorem c1304tllr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tllr.values = true := by
  decide +kernel
theorem c1304tll_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90823287394940) c1304tlll c1304tllr (by decide +kernel) c1304tlll_closed c1304tllr_closed
theorem c1304tlrl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tlrl.values = true := by
  decide +kernel
theorem c1304tlrr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tlrr.values = true := by
  decide +kernel
theorem c1304tlr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1473173933386) c1304tlrl c1304tlrr (by decide +kernel) c1304tlrl_closed c1304tlrr_closed
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22565505550) c1304tll c1304tlr (by decide +kernel) c1304tll_closed c1304tlr_closed
theorem c1304trll_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trll.values = true := by
  decide +kernel
theorem c1304trlr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trlr.values = true := by
  decide +kernel
theorem c1304trl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90810402411575) c1304trll c1304trlr (by decide +kernel) c1304trll_closed c1304trlr_closed
theorem c1304trrl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trrl.values = true := by
  decide +kernel
theorem c1304trrr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trrr.values = true := by
  decide +kernel
theorem c1304trr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 182301258751111) c1304trrl c1304trrr (by decide +kernel) c1304trrl_closed c1304trrr_closed
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183202933580115) c1304trl c1304trr (by decide +kernel) c1304trl_closed c1304trr_closed
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1900285975) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 24075845357
noncomputable def c1305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c00ccc333331
noncomputable def c1305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f333bcce30cf00ec0c8cf2f3c8c0e
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1305t⟩
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tl.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tr.values = true := by
  decide +kernel
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1306M : Machine 4 := unpackMachine4 25355845357
noncomputable def c1306tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x35754df9ae8f5d537e6ba0b754df9ae855d537e6ba2f754df9ae8d7bc0026073def000981c000000006000003de9180015400260700554df9ae8
noncomputable def c1306tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaabbf35ba9baaefcd6ea40028130ba9000afcd6ea405bbf35ba9f7bd37e6be00000003281bab537e6be15af4df9af8d7bd37e6be00003d23281
noncomputable def c1306tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733715864312) c1306tlll c1306tllr
noncomputable def c1306tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15753f35be9bdd4fcd6fa7debbf35ba90154fcd6fa4b753f35be9f5eefcd6ea55abbf35ba955eefcd6ea6f7bbf35ba9d5eefcd6ea75ebbf35ba9
noncomputable def c1306tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x550000382f7bc0000e095af3f35bf9d7bcfcd6fe7def3f35bf9f7bc04c2fe4aad3f35bf9f5d4fcd6fa55af0130bf9d7bc04c2fe6ead3f35bf9
noncomputable def c1306tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3673605495785) c1306tlrl c1306tlrr
noncomputable def c1306tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789132303273) c1306tll c1306tlr
noncomputable def c1306trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x35ef001df4e016f37e555b5eb80096c2f7ae0025b095af001df4ebab40ecfcf95af03b3f3e000af7a54380554defd262ab5d9bfcf805b80096c2
noncomputable def c1306trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb75766fd6655d5d9bf5995abcdf9556d7af37e555bdebcdf9556bdef37e555b57bcdf9556baaf37e5558b7bcdf955655ef37e555bd7bcdf9556
noncomputable def c1306trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733313209686) c1306trll c1306trlr
noncomputable def c1306trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3d768000ea7016e00766dc0004def4830001d9bde5cb768000ea7f7bc0003dd8aa38000483d5d5d9bf59bd75766fd66d7bc0003ddbde38000483
noncomputable def c1306trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf7bdd9bf3eeead766fcfb56bdd9bf3ef5ef766fcfbd7bc0ecdf7fdef03b37dff7ae00766dc00283b37df56bc0ecdf7caad766fcfb
noncomputable def c1306trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3705348938167) c1306trrl c1306trrr
noncomputable def c1306tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3261346544998) c1306trl c1306trr
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x3b37e41d9f66f9bdef7a40048000), (unpackWindows 24 3 5 0xf7bdaf795af5d5a2ab5ef5f5ebab57f5efabdef7baaf72def755caab80b7f5d5abaaf752aea2dd402a80028000), c1306t⟩
theorem c1306tlll_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tlll.values = true := by
  decide +kernel
theorem c1306tllr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tllr.values = true := by
  decide +kernel
theorem c1306tll_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733715864312) c1306tlll c1306tllr (by decide +kernel) c1306tlll_closed c1306tllr_closed
theorem c1306tlrl_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tlrl.values = true := by
  decide +kernel
theorem c1306tlrr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tlrr.values = true := by
  decide +kernel
theorem c1306tlr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3673605495785) c1306tlrl c1306tlrr (by decide +kernel) c1306tlrl_closed c1306tlrr_closed
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789132303273) c1306tll c1306tlr (by decide +kernel) c1306tll_closed c1306tlr_closed
theorem c1306trll_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306trll.values = true := by
  decide +kernel
theorem c1306trlr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306trlr.values = true := by
  decide +kernel
theorem c1306trl_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733313209686) c1306trll c1306trlr (by decide +kernel) c1306trll_closed c1306trlr_closed
theorem c1306trrl_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306trrl.values = true := by
  decide +kernel
theorem c1306trrr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306trrr.values = true := by
  decide +kernel
theorem c1306trr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3705348938167) c1306trrl c1306trrr (by decide +kernel) c1306trrl_closed c1306trrr_closed
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3261346544998) c1306trl c1306trr (by decide +kernel) c1306trl_closed c1306trr_closed
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 6155845377
noncomputable def c1307tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ccf0f3003cc30333c0ccc0f33c0f00033300f0000c000f0303c300cc
noncomputable def c1307tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1c03c4ffcc0ff333fccfff330fcc33f33f3ccccf30f3cc03f33cfcc
noncomputable def c1307tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c1307tlll c1307tllr
noncomputable def c1307tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc332f0cc80332c00c8c032c0ccb33f13cfc7c3f1c0fc4c3f10cfc7f3f1
noncomputable def c1307tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f2c0fc8ff320fccb3f32ffccb0f3233ccbf332cccc8f33203ccbcf32
noncomputable def c1307tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1307tlrl c1307tlrr
noncomputable def c1307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1307tll c1307tlr
noncomputable def c1307trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf0e0fc3b0f0e0c0380f0e33c3bcff23003b0ff2f0fc80ff233fcbc00e
noncomputable def c1307trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f33c3cf3033c00cc30330c3ccf0cefc33830ce3fc3bff0ecc3380033
noncomputable def c1307trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c1307trll c1307trlr
noncomputable def c1307trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc033f000ffffcc000f3003c3ff3cffccf3f30cfcf33f3fcfccfff3
noncomputable def c1307trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3f3fcf03f3f0fcf33f3cc3cf0cf3c03cf0c33f30cfc0f3f33cf
noncomputable def c1307trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49359) c1307trrl c1307trrr
noncomputable def c1307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c1307trl c1307trr
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1307t⟩
theorem c1307tlll_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tlll.values = true := by
  decide +kernel
theorem c1307tllr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tllr.values = true := by
  decide +kernel
theorem c1307tll_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c1307tlll c1307tllr (by decide +kernel) c1307tlll_closed c1307tllr_closed
theorem c1307tlrl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tlrl.values = true := by
  decide +kernel
theorem c1307tlrr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tlrr.values = true := by
  decide +kernel
theorem c1307tlr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1307tlrl c1307tlrr (by decide +kernel) c1307tlrl_closed c1307tlrr_closed
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1307tll c1307tlr (by decide +kernel) c1307tll_closed c1307tlr_closed
theorem c1307trll_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trll.values = true := by
  decide +kernel
theorem c1307trlr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trlr.values = true := by
  decide +kernel
theorem c1307trl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c1307trll c1307trlr (by decide +kernel) c1307trll_closed c1307trlr_closed
theorem c1307trrl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trrl.values = true := by
  decide +kernel
theorem c1307trrr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trrr.values = true := by
  decide +kernel
theorem c1307trr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49359) c1307trrl c1307trrr (by decide +kernel) c1307trrl_closed c1307trrr_closed
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c1307trl c1307trr (by decide +kernel) c1307trl_closed c1307trr_closed
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 12555845377
noncomputable def c1308tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x31404014a3e13d25c14a68026149f0529a84f8527c00014024f4970000584f3d25c0000000000c000000714643000052800094870014a2613d25c
noncomputable def c1308tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x14a68025c7d48000584f4972a00040024f3528001084f3cd4a0000093d2405800003cf490160052800001c08000500000a0e00015c519283800050094972a
noncomputable def c1308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1368442113) c1308tll c1308tlr
noncomputable def c1308trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1034f84f70fc001084f7143701034000970fc040d2613dc3f00528f8525da85287000009030052897146998014a3dc51a660052898525da8001000971437
noncomputable def c1308trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xa69f3e13e17314a5e13e13d2ca69f0002617329a7c984f85cc01573e13cf4b00000f714650c015700024f4b0055c984f3d2c529700984f4b
noncomputable def c1308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 633674051) c1308trl c1308trr
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90823609229138) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x213e10098613dc00971c5193dc5097143e13c984f84f3c024f000240000), (unpackWindows 5 3 6 0x529a00040014a000140000), c1308t⟩
theorem c1308tll_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tll.values = true := by
  decide +kernel
theorem c1308tlr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tlr.values = true := by
  decide +kernel
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1368442113) c1308tll c1308tlr (by decide +kernel) c1308tll_closed c1308tlr_closed
theorem c1308trl_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308trl.values = true := by
  decide +kernel
theorem c1308trr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308trr.values = true := by
  decide +kernel
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 633674051) c1308trl c1308trr (by decide +kernel) c1308trl_closed c1308trr_closed
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90823609229138) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 15115845377
noncomputable def c1309t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f30c3fc0f0e00fc8300ecc0cc00f1300c8c0cc000c0f00c0cf303332
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1309t⟩
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309t.values = true := by
  decide +kernel
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 25355845377
noncomputable def c1310tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf6b497be573ded25ef95cd7bc04be573dad012f95cf7b404be5735ad25ef95c000a04be573dad000991cf7b40026470055000991c0000000060000076b9180d6b400264735ad012f95c
noncomputable def c1310tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd6b40000e0bdad000038200015c8ca075ef3def95c0000000ca040550000382f7b4f7be5735ad3def95cf6b4f7be5700553def95cd7bc97be570002bdef95c2ab4f7be5715af3def95c
noncomputable def c1310tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1490124994908) c1310tlll c1310tllr
noncomputable def c1310tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf7b400274fb5ef0009d3ed6b400274f80028132baa000af7caeabdad0009d3ef7b4000349b5ad0000d26f6b4000349800025f2816000a0001438002f6b950e0000f7ca05b5ef0000d26
noncomputable def c1310tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2097bdb280083def6cad7bcf7bf4fbdad3defd3ef7b4f7bf4f8008012f6cad7bc97bf4fbdad25efd3ef7b497bf4fb5ef012fd3ef6b404bf4fbded012fd3ed6b497bf4fb5ad3defd3e
noncomputable def c1310tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3688572845374) c1310tlrl c1310tlrr
noncomputable def c1310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4255507284866) c1310tll c1310tlr
noncomputable def c1310trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x154f7cafab5ad3df2beaf7b497cafab5ad25f2beaf6b497cafab5ef25f2beaf7b404cafab5ad0132beaf6b404cafa805527b5d662ab497f7d58aad3dfdf560154fed759b5ef0132bea
noncomputable def c1310trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2004f6adc00825fdab7d68e000120d5af3df2bfa2a8e000120fda3800048356bc97cafe95af25eff7656bcf7bfdd95af0009f76f7b4f7cafab5ef3df2bea56bc04bfdd8aad3df2bfa
noncomputable def c1310trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4238392372202) c1310trll c1310trlr
noncomputable def c1310trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd7ae04bdf2fdeb812f7cbd6ae04bdf2fdab80097cbf7ae0025f2fdab812f7cb016e0025f2c00027b5cc30000fed730c106a5efebf041a0027afc106812febf041af7bfaff5ab80097cb
noncomputable def c1310trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x35ebbdef7cbf7aef7bdf2f5abbdef7cb2aaef7bdf2d5abbdef7cbf6aef7bdf2f5eba5ef7cbf7ae97bdf2f5aba5ef7cb2aae97bdf2d5aba5ef7cbf6ae97bdf2c05bbdef7cb
noncomputable def c1310trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24601622475) c1310trrl c1310trrr
noncomputable def c1310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2212485815) c1310trl c1310trr
noncomputable def c1310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733635403606) c1310tl c1310tr
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf7f52fe813ded72fed53dabdef4bde04bc0048000), (unpackWindows 10 3 5 0x35ef2b5ef7b5ed6b5ad155a002002a80028000), c1310t⟩
theorem c1310tlll_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tlll.values = true := by
  decide +kernel
theorem c1310tllr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tllr.values = true := by
  decide +kernel
theorem c1310tll_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1490124994908) c1310tlll c1310tllr (by decide +kernel) c1310tlll_closed c1310tllr_closed
theorem c1310tlrl_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tlrl.values = true := by
  decide +kernel
theorem c1310tlrr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tlrr.values = true := by
  decide +kernel
theorem c1310tlr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3688572845374) c1310tlrl c1310tlrr (by decide +kernel) c1310tlrl_closed c1310tlrr_closed
theorem c1310tl_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4255507284866) c1310tll c1310tlr (by decide +kernel) c1310tll_closed c1310tlr_closed
theorem c1310trll_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310trll.values = true := by
  decide +kernel
theorem c1310trlr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310trlr.values = true := by
  decide +kernel
theorem c1310trl_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4238392372202) c1310trll c1310trlr (by decide +kernel) c1310trll_closed c1310trlr_closed
theorem c1310trrl_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310trrl.values = true := by
  decide +kernel
theorem c1310trrr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310trrr.values = true := by
  decide +kernel
theorem c1310trr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24601622475) c1310trrl c1310trrr (by decide +kernel) c1310trrl_closed c1310trrr_closed
theorem c1310tr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2212485815) c1310trl c1310trr (by decide +kernel) c1310trl_closed c1310trr_closed
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733635403606) c1310tl c1310tr (by decide +kernel) c1310tl_closed c1310tr_closed
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 11275845397
noncomputable def c1311tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x14a2526d77015928949b5dc0a7142526d75014a70949b5d41929c2526d750005280009487145142526d7500000000000c0000006d02430000000949b4051c5142526d750
noncomputable def c1311tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x5145000094a11464a3d26d77065928f49b5dc1c64a3d26d77000528f49b5dc0564a3d26d77051928949b5dc1964a2526d77071928949b5dc0a64a3d26d770
noncomputable def c1311tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 182837381093232) c1311tllll c1311tlllr
noncomputable def c1311tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x64a6526d764a4000549b5d9290056526d764a4529949b5d92929c50f3cf4a1000000000c50129c5000094a10a7140093d28429c5093cf4a1000004090c501
noncomputable def c1311tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x29c5126d76544a71949b5d9295145126d76545c51449b5d9515196526d764a5965949b5d9297146526d764a4565949b5d9292996526d764a5c65949b5d929
noncomputable def c1311tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 357449889863977) c1311tllrl c1311tllrr
noncomputable def c1311tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 498164666880644) c1311tlll c1311tllr
noncomputable def c1311tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x15b4092839c64a49b5d9710052800001c08000500000a0e2992926d765c5464a49b5d97164a7126d76544014a49b5d9711592926d765c5964a49b5d971
noncomputable def c1311tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x64a70949e50d8529c3cf7943664a70f3de50d8529c2527943664a70025e50d8529c24f7943614a70001e50d9929c0007943614a70025e50d9929c24f79436
noncomputable def c1311tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1418575748134) c1311tlrll c1311tlrlr
noncomputable def c1311tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x64a64949b2979929c3cf3cd4a00564949b297852992526ca5e64a7000093529929c0093cd4a64a70f49e50d8529c2526cd4214a70f49b3509929c24f3cd4a
noncomputable def c1311tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x64a64f49b2978a7192526ca5e00564f49b297852993d26ca5e51964949b297996592526ca5e71464949b297856592526ca5e29964949b2979c6592526ca5e
noncomputable def c1311tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 357449276508766) c1311tlrrl c1311tlrrr
noncomputable def c1311tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90830994379830) c1311tlrl c1311tlrr
noncomputable def c1311tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90831205030225) c1311tll c1311tlr
noncomputable def c1311trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1464a00949c6e65928025271b8a7193d26ca5e15928025271b8a64a00949c6e51964f49b297996593d26ca5e71464f49b297856593d26ca5e29964f49b2979c6593d26ca5e
noncomputable def c1311trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x71928f3d271b8a64a3cf49c6e51928f3d271b9964a3cf49c6e6592893d271b9c64a24f49c6e1592893d271b8a64a24f49c6e5192893d271b8564a3cf49c6e
noncomputable def c1311trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 499496116329582) c1311trlll c1311trllr
noncomputable def c1311trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x7145093cf85e9c5140093e17a29c50024f85e9451424f3e17a71450000985e8a7140002617a71450000085e8a7140000217a51450000985e945140093e17a
noncomputable def c1311trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x51450025e521945140007948671450001e5218a7140007948629c50025285e8a71424f4a17a51450f3cf85e9c5143cf3e17a29c50f3cf85e8a7143cf4a17a
noncomputable def c1311trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183704961147258) c1311trlrl c1311trlrr
noncomputable def c1311trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 357427178381690) c1311trll c1311trlr
noncomputable def c1311trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x714840000240ca7143cf7948614a1c0000240d45210000090329c5093de521945143cf7948629c50025e5219451424f794867145093de5219c5143cf79486
noncomputable def c1311trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x71484024f78fdc52100025e3f29c34024f78fd45210093de3f0001402526caca70d00025e3f29c340000789d452100001e27714840000789d452100025e3f
noncomputable def c1311trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1236535555) c1311trrll c1311trrlr
noncomputable def c1311trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x5145002526d4dc5210093cf4b7148493cf3d2dc5213cf3cf4b51484f3cf78fdc5213cf3de3f5148493cf78fdc52124f3de3f29c34f3cf78fdc52100024f4b
noncomputable def c1311trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x29c34f3d279bd929c3cf49b5329c34025279bca70d24f49e6f14a7093d26d4d929c24f49b5329c5002526d4c529c00949b5364a7002526d4c529c3cf49b53
noncomputable def c1311trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 498164676467539) c1311trrrl c1311trrrr
noncomputable def c1311trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183674896375359) c1311trrl c1311trrr
noncomputable def c1311tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 498164676662406) c1311trl c1311trr
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 357449679161950) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x3d26c949b3cf4893d20094926d03cf3c93cf0093db409000240000), (unpackWindows 24 3 6 0x64a70529c29c65c65965965465929964565971465451964a64529900564a71471451451471929964a51928a64a15928014a000140000), c1311t⟩
theorem c1311tllll_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tllll.values = true := by
  decide +kernel
theorem c1311tlllr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tlllr.values = true := by
  decide +kernel
theorem c1311tlll_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 182837381093232) c1311tllll c1311tlllr (by decide +kernel) c1311tllll_closed c1311tlllr_closed
theorem c1311tllrl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tllrl.values = true := by
  decide +kernel
theorem c1311tllrr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tllrr.values = true := by
  decide +kernel
theorem c1311tllr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 357449889863977) c1311tllrl c1311tllrr (by decide +kernel) c1311tllrl_closed c1311tllrr_closed
theorem c1311tll_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 498164666880644) c1311tlll c1311tllr (by decide +kernel) c1311tlll_closed c1311tllr_closed
theorem c1311tlrll_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tlrll.values = true := by
  decide +kernel
theorem c1311tlrlr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tlrlr.values = true := by
  decide +kernel
theorem c1311tlrl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1418575748134) c1311tlrll c1311tlrlr (by decide +kernel) c1311tlrll_closed c1311tlrlr_closed
theorem c1311tlrrl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tlrrl.values = true := by
  decide +kernel
theorem c1311tlrrr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tlrrr.values = true := by
  decide +kernel
theorem c1311tlrr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 357449276508766) c1311tlrrl c1311tlrrr (by decide +kernel) c1311tlrrl_closed c1311tlrrr_closed
theorem c1311tlr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90830994379830) c1311tlrl c1311tlrr (by decide +kernel) c1311tlrl_closed c1311tlrr_closed
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90831205030225) c1311tll c1311tlr (by decide +kernel) c1311tll_closed c1311tlr_closed
theorem c1311trlll_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trlll.values = true := by
  decide +kernel
theorem c1311trllr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trllr.values = true := by
  decide +kernel
theorem c1311trll_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 499496116329582) c1311trlll c1311trllr (by decide +kernel) c1311trlll_closed c1311trllr_closed
theorem c1311trlrl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trlrl.values = true := by
  decide +kernel
theorem c1311trlrr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trlrr.values = true := by
  decide +kernel
theorem c1311trlr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183704961147258) c1311trlrl c1311trlrr (by decide +kernel) c1311trlrl_closed c1311trlrr_closed
theorem c1311trl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 357427178381690) c1311trll c1311trlr (by decide +kernel) c1311trll_closed c1311trlr_closed
theorem c1311trrll_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trrll.values = true := by
  decide +kernel
theorem c1311trrlr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trrlr.values = true := by
  decide +kernel
theorem c1311trrl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1236535555) c1311trrll c1311trrlr (by decide +kernel) c1311trrll_closed c1311trrlr_closed
theorem c1311trrrl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trrrl.values = true := by
  decide +kernel
theorem c1311trrrr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trrrr.values = true := by
  decide +kernel
theorem c1311trrr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 498164676467539) c1311trrrl c1311trrrr (by decide +kernel) c1311trrrl_closed c1311trrrr_closed
theorem c1311trr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183674896375359) c1311trrl c1311trrr (by decide +kernel) c1311trrl_closed c1311trrr_closed
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 498164676662406) c1311trl c1311trr (by decide +kernel) c1311trl_closed c1311trr_closed
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 357449679161950) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 16395845397
noncomputable def c1312tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc3fa9a5e0d1fbea697834eb700026871fb9a697834c3f69a5e0d00550009a1c9b7000268700002697814000000006000005e091807eca00268736dc0009a1c
noncomputable def c1312tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa0001438002de0950e01540000e0a6dc0000382db700000e09fb980096d1c3f60025b470fea6976c10000000ca0400041232817efa9a5db05fb28000382
noncomputable def c1312tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3366583272065) c1312tll c1312tlr
noncomputable def c1312trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc3f604d265db878000da72a8e000120db83800048300014bc120dfd68134c5edf5a04d3178aac26977c27eda000309805552f0c26eb700025f4b6538000483
noncomputable def c1312trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b87d2f0ef7c3f74bc3bdd587d2f0eef6e1f4bc3bbd587d2f0ef77eda04d2f8dfd68134be3c3f74bc3b3d5878134ddfdcda04d2f8f7d68134be3
noncomputable def c1312tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672353195) c1312trl c1312trr
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3794200955942) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x134b8134a5e178240048000), (unpackWindows 18 3 5 0x1fbee1fdc3f7d6e36dc4db82ab0fdcdb87ab0fdf5afeb5fb6ee6d0154fd940028000), c1312t⟩
theorem c1312tll_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312tll.values = true := by
  decide +kernel
theorem c1312tlr_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312tlr.values = true := by
  decide +kernel
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3366583272065) c1312tll c1312tlr (by decide +kernel) c1312tll_closed c1312tlr_closed
theorem c1312trl_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312trl.values = true := by
  decide +kernel
theorem c1312trr_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312trr.values = true := by
  decide +kernel
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672353195) c1312trl c1312trr (by decide +kernel) c1312trl_closed c1312trr_closed
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3794200955942) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 17675845397
noncomputable def c1313tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55426ea26000a0001438002cdc950ebb6e0000e08000392328101540000e0b2db8000382cb6e00260728db800981cbb6e00260700002613714000000006000004dc9180015400260700000003281
noncomputable def c1313tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6dda04c337db968130cdf551a04c2f3db968000ba7000a04c26ad5468130cdf000109b920caa380004836dce000120eedc80096c2a36e0025b0a8dc80096c2cb720025b09b768000ba7
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732868720314) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1309813084dd37240048000), (unpackWindows 13 3 5 0x65b9bb7346e72dbddb7a36e5551b96b6ed551a02a80028000), c1313t⟩
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tl.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tr.values = true := by
  decide +kernel
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732868720314) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 24075845397
noncomputable def c1314tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca040003923281bab49866b2352f2619ac8f4bc9866b2352f000981cf4bc002607000026197140000000060000065c918001540026070aad2619ac8
noncomputable def c1314tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ab400764daead001d936000a0001438002e5c950e01550cbb4980550000382d4bc0000e095a94335bf955d50cd6fa65754335be997a50cd6fe7d2f0000382
noncomputable def c1314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22887488489) c1314tll c1314tlr
noncomputable def c1314trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x55d404c359a5750130d66baae986555b52ba619556f4ae986555aead00096c2d4bc0025b0aead261d936f4bc00764d8aad261d9362ab49865ae8aaba619556
noncomputable def c1314trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15a90130cfb97a404c33ee5e68000ea7000a04c32ad5a68130ee7978e000120c000432e48397a40003dd95a90130f762a8e000120d5a68000ea7
noncomputable def c1314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1488474607478) c1314trl c1314trr
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3654748854582) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x130c8130865d97240048000), (unpackWindows 15 3 5 0x1e97b52f5d5a2ab5e95f52bdd572aaf2f495a94aea55d402a80028000), c1314t⟩
theorem c1314tll_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tll.values = true := by
  decide +kernel
theorem c1314tlr_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tlr.values = true := by
  decide +kernel
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22887488489) c1314tll c1314tlr (by decide +kernel) c1314tll_closed c1314tlr_closed
theorem c1314trl_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314trl.values = true := by
  decide +kernel
theorem c1314trr_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314trr.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1488474607478) c1314trl c1314trr (by decide +kernel) c1314trl_closed c1314trr_closed
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3654748854582) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1315M : Machine 4 := unpackMachine4 1035901437
noncomputable def c1315tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffc0f3f0fcfc0fcf03c3c3f0f0ff3c0ff303ccc3f3303f0c000303c0c3f030ff0c3ff30
noncomputable def c1315tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3f030fccc3f3ff3ccfcf0ff3c303f0f33cff0f3333ccf0f3303c3c0f3f03c3f0f3f33c
noncomputable def c1315tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1315tlll c1315tllr
noncomputable def c1315tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc4fffcffff03ffcfcff0cffccfff333fc30ff033fc3f3f0ccfc0f3f33cfcff3f0f3fc
noncomputable def c1315tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0343c0dcf0340c0d3c037f00d33034300d00034c00dcf0c73031030c43c31003c7300d
noncomputable def c1315tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c1315tlrl c1315tlrr
noncomputable def c1315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c1315tll c1315tlr
noncomputable def c1315trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc33730cd3c337ff0dcfc34ff0d0c334cf0dfcc340f0dccc34030d30c34330d3cc343f0d
noncomputable def c1315trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c8f032330c8c0323ff37ffcd0c0c83fcd3cf37f3cd0cf373ccd3f337fccdccf373fcd
noncomputable def c1315trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1315trll c1315trlr
noncomputable def c1315trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cccffc33ccccf3c333c0cff0333f0cc3c0e3fcc8300e33cc8c3320ccc8f3320fccb3033
noncomputable def c1315trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff33cfcffcf3ccfcff3f3cf3ccf0f3fc3cfff33cfcccff33cc3ccfcf3
noncomputable def c1315trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258867) c1315trrl c1315trrr
noncomputable def c1315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c1315trl c1315trr
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261133) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0xfcfcc3300), c1315t⟩
theorem c1315tlll_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tlll.values = true := by
  decide +kernel
theorem c1315tllr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tllr.values = true := by
  decide +kernel
theorem c1315tll_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1315tlll c1315tllr (by decide +kernel) c1315tlll_closed c1315tllr_closed
theorem c1315tlrl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tlrl.values = true := by
  decide +kernel
theorem c1315tlrr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tlrr.values = true := by
  decide +kernel
theorem c1315tlr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c1315tlrl c1315tlrr (by decide +kernel) c1315tlrl_closed c1315tlrr_closed
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c1315tll c1315tlr (by decide +kernel) c1315tll_closed c1315tlr_closed
theorem c1315trll_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315trll.values = true := by
  decide +kernel
theorem c1315trlr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315trlr.values = true := by
  decide +kernel
theorem c1315trl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1315trll c1315trlr (by decide +kernel) c1315trll_closed c1315trlr_closed
theorem c1315trrl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315trrl.values = true := by
  decide +kernel
theorem c1315trrr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315trrr.values = true := by
  decide +kernel
theorem c1315trr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258867) c1315trrl c1315trrr (by decide +kernel) c1315trrl_closed c1315trrr_closed
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c1315trl c1315trr (by decide +kernel) c1315trl_closed c1315trr_closed
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261133) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 1035973437
noncomputable def c1316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3f0cfcf3f3c3c00c3c3030f00fc
noncomputable def c1316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33f3f7032303b0f13ff3ffc03c4cfd
noncomputable def c1316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1316tl c1316tr
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1316t⟩
theorem c1316tl_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tl.values = true := by
  decide +kernel
theorem c1316tr_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tr.values = true := by
  decide +kernel
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1316tl c1316tr (by decide +kernel) c1316tl_closed c1316tr_closed
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 1035981437
noncomputable def c1317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdf3f43fdffc73f13fc4cfdc3c70fc03c4c3c00c3c3003f03f1
noncomputable def c1317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc333f3bfce0f38ccef33b3ce033b00e303b032fff4032003b0ce
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1317t⟩
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tl.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tr.values = true := by
  decide +kernel
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 1035989437
noncomputable def c1318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc3cecf38c0ec0c800e0338cfd03c70f103f0030f0c0c3cc3f0032
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1318t⟩
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  decide +kernel
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 1035981457
noncomputable def c1319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c00fcc3f30f1
noncomputable def c1319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333038ccef33b03203f70fd00cb00e
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1319t⟩
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tl.values = true := by
  decide +kernel
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tr.values = true := by
  decide +kernel
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 25355845497
noncomputable def c1320tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaab1b6de7c39ce000989c2ab1b6de7c0055000989c000000006000006da91800001b6dde531ce000989c
noncomputable def c1320tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe554dbceb8555536f3ae1c554dbceb840003523281c739b6de7c39ce6db79f00000000ca0405536f3ae1
noncomputable def c1320tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1481341893104) c1320tlll c1320tllr
noncomputable def c1320tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2ab1b6ef8db1ce001be36e738006f8d8aac001be3601540db7098055376dc26aab0006f8d8002800050ec7380000e0b9ce0000382e738dbcebc6aac36f3af15638dbcebc71ce36f3af101540000e08002eda950e
noncomputable def c1320tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733423287025) c1320tll c1320tlr
noncomputable def c1320trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x55540db717b1caedb754ee72bb6dd53aaaaedb754ec739b6ef8db9ce6dbbe362aabb6dd53958aedb754e
noncomputable def c1320trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe7380db79bb9ce0000e6e56380db79bb955376dc5ee5540db7179555376dc5ec554ddb717958e0000e6e
noncomputable def c1320trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3390074969182) c1320trll c1320trlr
noncomputable def c1320trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe7380db6fcd58e036dbf3c7380db6fcc007836dddfc738006db1f9ce001b6c7001eddb777c0006dbb6bfe722000369c002836dbab0000ddb520f9ce376de6e2a8e000120f9c380004832aa2000369c055001b6c7
noncomputable def c1320tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1481284968046) c1320trl c1320trr
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932503985718) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1b6ec00dedb76eda0db76d48000), (unpackWindows 16 3 5 0xe7398e7158e55582ab1ce571caab15aaaa555795562aa555402a80028000), c1320t⟩
theorem c1320tlll_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tlll.values = true := by
  decide +kernel
theorem c1320tllr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tllr.values = true := by
  decide +kernel
theorem c1320tll_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1481341893104) c1320tlll c1320tllr (by decide +kernel) c1320tlll_closed c1320tllr_closed
theorem c1320tlr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tlr.values = true := by
  decide +kernel
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733423287025) c1320tll c1320tlr (by decide +kernel) c1320tll_closed c1320tlr_closed
theorem c1320trll_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320trll.values = true := by
  decide +kernel
theorem c1320trlr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320trlr.values = true := by
  decide +kernel
theorem c1320trl_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3390074969182) c1320trll c1320trlr (by decide +kernel) c1320trll_closed c1320trlr_closed
theorem c1320trr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320trr.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1481284968046) c1320trl c1320trr (by decide +kernel) c1320trl_closed c1320trr_closed
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932503985718) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 1035853537
noncomputable def c1321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf34ff1ffc43f103c70f1cfc43fc03f30fc3fc00300fc33f0ffc33fc
noncomputable def c1321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ccfceff383ce333bccecf380cec038c0ec0c8fcdff34032003b0ce
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1321t⟩
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tl.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tr.values = true := by
  decide +kernel
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 1035861537
noncomputable def c1322tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30fc33f3cfc3fc3ff000c03f0cfc00fc
noncomputable def c1322tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x373f13fc7ff103c70f13ff3ffc00c43f1
noncomputable def c1322tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1322tll c1322tlr
noncomputable def c1322trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03b03230c800e3f37fcdc3343cdcf34032
noncomputable def c1322trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccfceff38c33f3383ce033b0ce333b3ce
noncomputable def c1322tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1322trl c1322trr
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1322t⟩
theorem c1322tll_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tll.values = true := by
  decide +kernel
theorem c1322tlr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tlr.values = true := by
  decide +kernel
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1322tll c1322tlr (by decide +kernel) c1322tll_closed c1322tlr_closed
theorem c1322trl_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322trl.values = true := by
  decide +kernel
theorem c1322trr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322trr.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1322trl c1322trr (by decide +kernel) c1322trl_closed c1322trr_closed
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 1035869537
noncomputable def c1323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cdffc43cdcfc70f10fc4ff1c3f3ff003f33f000c03f03fc00f1
noncomputable def c1323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc333f3bfce0f38ccef33b3ce033b00e303b032ff34032003b0ce
noncomputable def c1323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1323tl c1323tr
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1323t⟩
theorem c1323tl_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tl.values = true := by
  decide +kernel
theorem c1323tr_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tr.values = true := by
  decide +kernel
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1323tl c1323tr (by decide +kernel) c1323tl_closed c1323tr_closed
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 1035909537
noncomputable def c1324tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1540000e095752675bb1661499d6ec400026757150000000ca040004663281015499d6ec6ea60133ae0000a04ceaa0aa60133ae0533000266700000000180000158cc600055000999c00013ac66730a60133ae0
noncomputable def c1324tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe99d62ecaa38000483660e000120f0ab81335562aae04cd55aeab8133556533004cd559985000964e2a9899d7119575000964eba9800030980004eae382000a0001438002d63350ec29800030980554eb164e
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1429150368642) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x133ad63302673ac40048000), (unpackWindows 12 3 5 0x5331855eeab9557c2997530aa6330a55d402a80028000), c1324t⟩
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tl.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tr.values = true := by
  decide +kernel
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1429150368642) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 1035933537
noncomputable def c1325tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc03f30fc33f0ff000c03f0cfc3ff0
noncomputable def c1325tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f1cff0ffcfff30f1
noncomputable def c1325tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1325tll c1325tlr
noncomputable def c1325trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ec0c800ec03bffd0ff73fd3ff4032
noncomputable def c1325trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccfceff383cec338ccef33b3ce
noncomputable def c1325tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1325trl c1325trr
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1325t⟩
theorem c1325tll_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tll.values = true := by
  decide +kernel
theorem c1325tlr_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tlr.values = true := by
  decide +kernel
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1325tll c1325tlr (by decide +kernel) c1325tll_closed c1325tlr_closed
theorem c1325trl_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325trl.values = true := by
  decide +kernel
theorem c1325trr_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325trr.values = true := by
  decide +kernel
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1325trl c1325trr (by decide +kernel) c1325trl_closed c1325trr_closed
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 1035941537
noncomputable def c1326tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30fc33f3cfc3fc3ff000c03f0cfc00fc
noncomputable def c1326tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f73f13fc7ff103c70f13ff3ffcf0c43f1
noncomputable def c1326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1326tll c1326tlr
noncomputable def c1326trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03b032f0c800e3ff7ffdf3f43fdcff4032
noncomputable def c1326trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccfceff38c33f3383ce033b0ce333b3ce
noncomputable def c1326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1326trl c1326trr
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1326t⟩
theorem c1326tll_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tll.values = true := by
  decide +kernel
theorem c1326tlr_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tlr.values = true := by
  decide +kernel
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1326tll c1326tlr (by decide +kernel) c1326tll_closed c1326tlr_closed
theorem c1326trl_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326trl.values = true := by
  decide +kernel
theorem c1326trr_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326trr.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1326trl c1326trr (by decide +kernel) c1326trl_closed c1326trr_closed
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 1035949537
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdffc43fdcfc70f10fc4ff1c3f3ff003f33f000c03f03fc00f1
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc333f3bfce0f38ccef33b3ce033b00e303b032fff4032003b0ce
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 1035973537
noncomputable def c1328tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff00fcc3f0ff000c03f0cfc3ff0
noncomputable def c1328tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70f13ff3ffc03c43f1
noncomputable def c1328tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1328tll c1328tlr
noncomputable def c1328trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303800ec038032cff4ffdfff7032
noncomputable def c1328trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccfceff383cec338ccef33b3ce
noncomputable def c1328tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1328trl c1328trr
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1328t⟩
theorem c1328tll_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tll.values = true := by
  decide +kernel
theorem c1328tlr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tlr.values = true := by
  decide +kernel
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1328tll c1328tlr (by decide +kernel) c1328tll_closed c1328tlr_closed
theorem c1328trl_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328trl.values = true := by
  decide +kernel
theorem c1328trr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328trr.values = true := by
  decide +kernel
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1328trl c1328trr (by decide +kernel) c1328trl_closed c1328trr_closed
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 1035981537
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdffc43fdcfc70f10fc4ff1c3f3ff003f33f000c03f03fc00f1
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc333f3bfce0f38ccef33b3ce033b00e303b032fff4032003b0ce
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 1035997537
noncomputable def c1330tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1540000e094cc0000382c41499d6ec40003d23281000099d5e555752675bb1ba9804ceb800028133aa8829804ceb80055000999c0000000060000055e9180533000266700000003281
noncomputable def c1330tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1983800048300013abd20eeab8133556562004cd55a0ab81335562a8e000120caac267583ec414002593aea60000c26000b57a543a0a60000c2601553abf099575000964e
noncomputable def c1330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1330tl c1330tr
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x133a81339d5f57a40048000), (unpackWindows 12 3 5 0x53305562eabc157562175320a62aeac41402a80028000), c1330t⟩
theorem c1330tl_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tl.values = true := by
  decide +kernel
theorem c1330tr_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tr.values = true := by
  decide +kernel
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1330tl c1330tr (by decide +kernel) c1330tl_closed c1330tr_closed
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 1035845557
noncomputable def c1331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ccccef33b00e00cb0323038ff10fc73f103c403003f30fcc3c7ff1
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1331t⟩
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  decide +kernel
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 6155845577
noncomputable def c1332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8ff10fc73f1ffc70fc03c70f000c00f003f30f1
noncomputable def c1332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00ccc33c03cc0e333bff2cfc8ff2c03bcce
noncomputable def c1332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1332tl c1332tr
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1332t⟩
theorem c1332tl_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tl.values = true := by
  decide +kernel
theorem c1332tr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tr.values = true := by
  decide +kernel
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1332tl c1332tr (by decide +kernel) c1332tl_closed c1332tr_closed
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 12555845577
noncomputable def c1333tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaad7d9f9f42ab404fe7d0aad259f9f42ab5967e7d000032997940000000060000052091800000ca24600055000999c
noncomputable def c1333tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x532f3820001048ca04000512328101540000e08aad7fff9f42ab49ffe7d0aad33ff9f42ab59ffe7d00000003281
noncomputable def c1333tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733721393652) c1333tlll c1333tllr
noncomputable def c1333tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaad6594ec20155f6534980028133baa2ab49653b080552594d26000b4825438002b28950e0154ca434980556594d26
noncomputable def c1333tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5567f3bea2ab5ffb3b4805527f3bea0154cfcefa8aad33eced22ab404b3b48aad532ced22ab49fb3b48aad67eced2
noncomputable def c1333tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733765783234) c1333tlrl c1333tlrr
noncomputable def c1333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1333tll c1333tlr
noncomputable def c1333trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15ae813ffb3000bf6532ad5ae8009fb356baca67ecc00025948172a8e000120c00032904830001965120c000532ca1f
noncomputable def c1333trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b800964f56bb9fffecd5aefffffb3000eca658fd5aea7fffb356bb967fecd5aefd9ffb356bb4cffecd5aeb3fffb3
noncomputable def c1333trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1489990451123) c1333trll c1333trlr
noncomputable def c1333trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15ae812cfd32aaecffd93caabe7ff64f2aaffffd93caabd33f64f2aae967d93caabe59f64f2aaff67d93caaba7ff64f
noncomputable def c1333trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x557feca5f01549fb297c05533eca5f01559fb297d5aeffecfd356ba9fb3f4d5aeb3ecfd356bb9fb3f4c002812ca5f
noncomputable def c1333trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1490038214611) c1333trrl c1333trrr
noncomputable def c1333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733232756303) c1333trl c1333trr
noncomputable def c1333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951181290) c1333tl c1333tr
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 5 0xffff9ffd9ffa7ffa67ff67f2cfa59f027eca67eca65944b28ca43ff667ec67d89fb2996012c651348240048000), (unpackWindows 4 3 5 0x2ab402a80028000), c1333t⟩
theorem c1333tlll_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tlll.values = true := by
  decide +kernel
theorem c1333tllr_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tllr.values = true := by
  decide +kernel
theorem c1333tll_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733721393652) c1333tlll c1333tllr (by decide +kernel) c1333tlll_closed c1333tllr_closed
theorem c1333tlrl_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tlrl.values = true := by
  decide +kernel
theorem c1333tlrr_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tlrr.values = true := by
  decide +kernel
theorem c1333tlr_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733765783234) c1333tlrl c1333tlrr (by decide +kernel) c1333tlrl_closed c1333tlrr_closed
theorem c1333tl_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1333tll c1333tlr (by decide +kernel) c1333tll_closed c1333tlr_closed
theorem c1333trll_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333trll.values = true := by
  decide +kernel
theorem c1333trlr_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333trlr.values = true := by
  decide +kernel
theorem c1333trl_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1489990451123) c1333trll c1333trlr (by decide +kernel) c1333trll_closed c1333trlr_closed
theorem c1333trrl_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333trrl.values = true := by
  decide +kernel
theorem c1333trrr_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333trrr.values = true := by
  decide +kernel
theorem c1333trr_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1490038214611) c1333trrl c1333trrr (by decide +kernel) c1333trrl_closed c1333trrr_closed
theorem c1333tr_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733232756303) c1333trl c1333trr (by decide +kernel) c1333trl_closed c1333trr_closed
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951181290) c1333tl c1333tr (by decide +kernel) c1333tl_closed c1333tr_closed
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 15115845577
noncomputable def c1334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c4032c0cb0fc00c3c3c03f00f1
noncomputable def c1334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff338c3333fcc0e3fcbff2c038cce
noncomputable def c1334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1334tl c1334tr
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1334t⟩
theorem c1334tl_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tl.values = true := by
  decide +kernel
theorem c1334tr_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tr.values = true := by
  decide +kernel
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1334tl c1334tr (by decide +kernel) c1334tl_closed c1334tr_closed
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 25355845577
noncomputable def c1335tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x554f75bf155d53dd6fc40000003281e7bcd9eebe3def367baf80000f48ca04aae367baf8bab8d9eebe0055000989c000000006000004de9180f7b800262715cf367baf8
noncomputable def c1335tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3def0000e260154d9bf898002cde950ef7b80000e08002800050ee7bc000389b9ef4f75bf9f7bd3dd6fe6eae4f75bf9f5d53dd6fc4aae4f75bf9573d3dd6fe40550000382
noncomputable def c1335tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3948500442097) c1335tll c1335tlr
noncomputable def c1335trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x397525b3e6ef5d496cf9bbdebb67b556572ed9ed55b9ebb67b55655d496cf9b95cf012df4e2aaed9ed558aae25b3f3e573c0027cdb9ef0009f36bab804b7d3aeabb67b556
noncomputable def c1335trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x39ef25b3dfbf7bc96cf7efdef012d9e7000a04b679f9ef012d9e7573c96cf7ec00025b379701720025b1fdc38000483f7bc04c73c8aa380004830000d9bd20fdec80096c7
noncomputable def c1335tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3981167500530) c1335trl c1335trr
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672341162) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd9ed2d9b66f025b37a40048000), (unpackWindows 17 3 5 0x7bdee7bcae7bdee5d5c2ab9ef5f9ebab97baae555fd7572ea55d402a80028000), c1335t⟩
theorem c1335tll_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tll.values = true := by
  decide +kernel
theorem c1335tlr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tlr.values = true := by
  decide +kernel
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3948500442097) c1335tll c1335tlr (by decide +kernel) c1335tll_closed c1335tlr_closed
theorem c1335trl_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335trl.values = true := by
  decide +kernel
theorem c1335trr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335trr.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3981167500530) c1335trl c1335trr (by decide +kernel) c1335trl_closed c1335trr_closed
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672341162) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 1035845597
noncomputable def c1336tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32812ab098de6c2aac26379b0c33098de6c0055000989c000000006000005de9180000098dde530cc000989c
noncomputable def c1336tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa00014380550000382c3300000e0958646f3ae101551bceb8555546f3ae165551bceb8598646f3ae1
noncomputable def c1336tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64107137) c1336tll c1336tlr
noncomputable def c1336trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30caa63754ec3300025918aaaa63754eaaaa98dd538aac263763e561800030999860000c2601551bbf09aaac0009646
noncomputable def c1336trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x661804c6f8c0028131bab561804c6f8d9838000483655404c71795860131c5e2a8e000120c00046ef483
noncomputable def c1336tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465927277662) c1336trl c1336trr
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769561870) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x131b81318ddf77a40048000), (unpackWindows 13 3 5 0x6198aab055630cad5552aaacc3158632aa555402a80028000), c1336t⟩
theorem c1336tll_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336tll.values = true := by
  decide +kernel
theorem c1336tlr_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336tlr.values = true := by
  decide +kernel
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64107137) c1336tll c1336tlr (by decide +kernel) c1336tll_closed c1336tlr_closed
theorem c1336trl_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336trl.values = true := by
  decide +kernel
theorem c1336trr_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336trr.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465927277662) c1336trl c1336trr (by decide +kernel) c1336trl_closed c1336trr_closed
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769561870) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 1099853537
noncomputable def c1337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc403c00c00f0c3c00f1
noncomputable def c1337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333038ccef33b03203370cd00cb00e
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1337t⟩
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tl.values = true := by
  decide +kernel
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tr.values = true := by
  decide +kernel
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 1099853597
noncomputable def c1338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdcfc4ff1ffc70f100c003c03c43f1
noncomputable def c1338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f338c3303ccc0e00cb032c038cce
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1338t⟩
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tl.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tr.values = true := by
  decide +kernel
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 21579877217
noncomputable def c1339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c00f0c3c30f1
noncomputable def c1339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333bcce30cf00ec334032c0c8c0e
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1339t⟩
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tl.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tr.values = true := by
  decide +kernel
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 3659893217
noncomputable def c1340tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32812aa74bbb6c22a9d2eedb09b2204d2f80002bb74ba80000000060000052ee180000a04d2ea26c8bb74ba8
noncomputable def c1340tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6455776e9355366e977450155776e93591c0009a1d00009a5dc540006e97715015400268755362697745
noncomputable def c1340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98316929) c1340tll c1340tlr
noncomputable def c1340trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x64549a5e6ea6c88000c2601549a5e6e8002800050e54d9776e344055000038264700000e08002d2ee50e
noncomputable def c1340trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8aa6edd197e2a9813465f2aa6edd197e38380004836455ba5e6ea6c8d2ee56e2a8e000120caa9813465f
noncomputable def c1340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22932978106) c1340trl c1340trr
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457604565201) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbbb7ba5d34bbb7402694bb80048000), (unpackWindows 9 3 5 0x32388aa6554e6c8aa6c645402a80028000), c1340t⟩
theorem c1340tll_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tll.values = true := by
  decide +kernel
theorem c1340tlr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tlr.values = true := by
  decide +kernel
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98316929) c1340tll c1340tlr (by decide +kernel) c1340tll_closed c1340tlr_closed
theorem c1340trl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trl.values = true := by
  decide +kernel
theorem c1340trr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trr.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22932978106) c1340trl c1340trr (by decide +kernel) c1340trl_closed c1340trr_closed
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457604565201) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 4939893217
noncomputable def c1341tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33340cf1303373330000c003300ccc000f1
noncomputable def c1341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3f3033cc03c300e300c8c0f2333c8330e
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1341t⟩
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tl.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tr.values = true := by
  decide +kernel
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 10059893217
noncomputable def c1342tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0d30c3400f1033c4c00d00cc03330000c030300f0c03f30
noncomputable def c1342tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf32303c8c032330c8c33233334c3cd00334c0cd03334cfcd
noncomputable def c1342tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c1342tll c1342tlr
noncomputable def c1342trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f33cc3cf3033cf0cf33330f038330e30fc8cff20c0383f0e
noncomputable def c1342trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3f30cfcf33f33cfcf03f330fccfcf3ff3cc03f3f0f
noncomputable def c1342tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c1342trl c1342trr
noncomputable def c1342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c1342tl c1342tr
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1342t⟩
theorem c1342tll_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tll.values = true := by
  decide +kernel
theorem c1342tlr_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tlr.values = true := by
  decide +kernel
theorem c1342tl_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c1342tll c1342tlr (by decide +kernel) c1342tll_closed c1342tlr_closed
theorem c1342trl_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342trl.values = true := by
  decide +kernel
theorem c1342trr_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342trr.values = true := by
  decide +kernel
theorem c1342tr_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c1342trl c1342trr (by decide +kernel) c1342trl_closed c1342trr_closed
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c1342tl c1342tr (by decide +kernel) c1342tl_closed c1342tr_closed
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 11339893217
noncomputable def c1343tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15499d33637b50134cd82aac04d33636ab0134cd8015404d3360bb50134cd800000000600000532e180000a04d32a15b50134cd8
noncomputable def c1343tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaada699da901540026874002a699da901769a676a400065c328156d499d33637b52674cd80000000ca040002699715
noncomputable def c1343tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 804541385944) c1343tlll c1343tllr
noncomputable def c1343tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15bdce99da92ab73a676a76adce99da92ef73a676a4002ce99da92ef69a676a55bda699da9def69a676a405dce99da9
noncomputable def c1343tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36ab0133a7ddaac00269f556b0009a7d2aac04ce9f77b52699dd901549a67764bb52699dd956d49a67764aab0009a7d
noncomputable def c1343tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3830522158505) c1343tlrl c1343tlrr
noncomputable def c1343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3757465771433) c1343tll c1343tlr
noncomputable def c1343trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xbb5013cb462ed40072d195b5001cb46ded40072d1805526998ba000a0001438002d32e50e2aac04d3ec8055268cb46
noncomputable def c1343trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36ad8134566ded404ce34805d81345662ab604d159b7b500098d2ded404f2d18bb500098d256d40026348bb501338d2
noncomputable def c1343trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1491697126214) c1343trll c1343trlr
noncomputable def c1343trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36ab0009ff2def699d159b6ab0000ff255ac0003fc8bbda67456656f604d159b7bd8134566017699d15995bda674566
noncomputable def c1343trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa8813466755be000389f6a88009e4f55be002674ed6f8000483daac0072df8aa3800048355be000120f6a88000e27
noncomputable def c1343trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733097347966) c1343trrl c1343trrr
noncomputable def c1343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 806784025958) c1343trl c1343trr
noncomputable def c1343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1343tl c1343tr
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x9a6533a013402674cb80048000), (unpackWindows 15 3 5 0x1bded5bd977bdab6556c05daad6daac555b7b52b6a2ed402a80028000), c1343t⟩
theorem c1343tlll_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tlll.values = true := by
  decide +kernel
theorem c1343tllr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tllr.values = true := by
  decide +kernel
theorem c1343tll_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 804541385944) c1343tlll c1343tllr (by decide +kernel) c1343tlll_closed c1343tllr_closed
theorem c1343tlrl_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tlrl.values = true := by
  decide +kernel
theorem c1343tlrr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tlrr.values = true := by
  decide +kernel
theorem c1343tlr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3830522158505) c1343tlrl c1343tlrr (by decide +kernel) c1343tlrl_closed c1343tlrr_closed
theorem c1343tl_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3757465771433) c1343tll c1343tlr (by decide +kernel) c1343tll_closed c1343tlr_closed
theorem c1343trll_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343trll.values = true := by
  decide +kernel
theorem c1343trlr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343trlr.values = true := by
  decide +kernel
theorem c1343trl_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1491697126214) c1343trll c1343trlr (by decide +kernel) c1343trll_closed c1343trlr_closed
theorem c1343trrl_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343trrl.values = true := by
  decide +kernel
theorem c1343trrr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343trrr.values = true := by
  decide +kernel
theorem c1343trr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733097347966) c1343trrl c1343trrr (by decide +kernel) c1343trrl_closed c1343trrr_closed
theorem c1343tr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 806784025958) c1343trl c1343trr (by decide +kernel) c1343trl_closed c1343trr_closed
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1343tl c1343tr (by decide +kernel) c1343tl_closed c1343tr_closed
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 12619893217
noncomputable def c1344tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcccd30f3400cd303340ccd0fcc000f1000c003300ccc00cf1
noncomputable def c1344tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0e0cc38c3f233fc8300e33cc8c0f2300c8cc3230cc8ccf2
noncomputable def c1344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1344tll c1344tlr
noncomputable def c1344trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff33003f30f3cf3cf33f3cf0cf33330c0cf30330f0cf3f33
noncomputable def c1344trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3f30cfcf33f33cfccc3ccf0f3303f3c0f30c3f3f0f
noncomputable def c1344tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c1344trl c1344trr
noncomputable def c1344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c1344tl c1344tr
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1344t⟩
theorem c1344tll_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tll.values = true := by
  decide +kernel
theorem c1344tlr_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tlr.values = true := by
  decide +kernel
theorem c1344tl_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1344tll c1344tlr (by decide +kernel) c1344tll_closed c1344tlr_closed
theorem c1344trl_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344trl.values = true := by
  decide +kernel
theorem c1344trr_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344trr.values = true := by
  decide +kernel
theorem c1344tr_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c1344trl c1344trr (by decide +kernel) c1344trl_closed c1344trr_closed
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c1344tl c1344tr (by decide +kernel) c1344tl_closed c1344tr_closed
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 22859893217
noncomputable def c1345t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccff3033cc0fc300e303c8ccf20cc38cccd303340ccd003c4003000cc03330033c4c032
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1345t⟩
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345t.values = true := by
  decide +kernel
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 24139893217
noncomputable def c1346tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x154002647400000032810001770ca0400026577152aa804cafc32aa0132bf0000000006000004aee180000a04caea29ca0132bf0
noncomputable def c1346tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001438055000038255380000e0b94e0000382e654995f34554e2657cd1e53800264740552657cd15654995f34794e2657cd1
noncomputable def c1346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1464047016221) c1346tll c1346tlr
noncomputable def c1346trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5538002632b94e001ba465654002632b99500098ca5654006e91b995001ba462aa804cb8d805526578ba0154993691954e001ba46
noncomputable def c1346trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa881326dfa70e000120f2a88000da7a722000369e9ca0000e6ecab204c957a9cc813255ecaa800039b8aa38000483
noncomputable def c1346tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733501138270) c1346trl c1346trr
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749659406) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x265702652bb80048000), (unpackWindows 13 3 5 0x729c55394e672ac9559a7299550aaa732a565402a80028000), c1346t⟩
theorem c1346tll_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tll.values = true := by
  decide +kernel
theorem c1346tlr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tlr.values = true := by
  decide +kernel
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1464047016221) c1346tll c1346tlr (by decide +kernel) c1346tll_closed c1346tlr_closed
theorem c1346trl_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346trl.values = true := by
  decide +kernel
theorem c1346trr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346trr.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733501138270) c1346trl c1346trr (by decide +kernel) c1346trl_closed c1346trr_closed
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749659406) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 25419893217
noncomputable def c1347tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300e30fc8cff2303c80fcd300c8ccf23033400f1033c43330000c0033003cc00ccd
noncomputable def c1347tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fffccffccfffcf3ff30ff333fcc3ffcfcff303fcccfc33f30fc3b30330ffccc0ff
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1347t⟩
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tl.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tr.values = true := by
  decide +kernel
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 2379901217
noncomputable def c1348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1fcc40f1c3c733100c30300cc4f31
noncomputable def c1348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f303bc0e30cccf203370cdc0cbcf2
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1348t⟩
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tl.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tr.values = true := by
  decide +kernel
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 15179901217
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb89464f405a807893d000b18c64f4055000991d000a04caaa4002ca3193d000118c9854000464c28100018931854000000328100000000602afb800018000012630a040004a32615
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x57ca318cb015f894632c0578f128b32a8e000120cb578000ba7015f18c632c002c6327b2000b28c9ec8002800050e2d5e000f1740550000382000b8931ec805a80097ca
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 686892629) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1e07894a328c658946518c631c49800240018000), (unpackWindows 5 3 5 0xb52d5e02a80028000), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 686892629) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 2379917217
noncomputable def c1350tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccf0003c40cf0c33c0ccf0c03c0c0f0000c0c030003c3c0f0
noncomputable def c1350tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c43cf1cf3c4fcf1c33c4ccf10c3c730f1033c7ccf1
noncomputable def c1350tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1350tlll c1350tllr
noncomputable def c1350tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30337f3f10033700cd0cfc733f1c0fc4c3f1f0fc4f3f1
noncomputable def c1350tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8fccdff3370032f33343ccd033370ccd333373ccd
noncomputable def c1350tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c1350tlrl c1350tlrr
noncomputable def c1350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1350tll c1350tlr
noncomputable def c1350trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00e30c38c00ef0038300ec33c8ccf2c03c8c0f2f03cbccf2
noncomputable def c1350trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf338f0cefc3383ccefcc3830ce0cc3b330e3cc3b30ce
noncomputable def c1350trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246542) c1350trll c1350trlr
noncomputable def c1350trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cccfc3330cccf333300ccf0333ff3383033cc0ccc333
noncomputable def c1350trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc3c330fccc3cf30fc0c3cc30f0c03f300f00c3fc30f
noncomputable def c1350trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258867) c1350trrl c1350trrr
noncomputable def c1350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c1350trl c1350trr
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1350t⟩
theorem c1350tlll_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tlll.values = true := by
  decide +kernel
theorem c1350tllr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tllr.values = true := by
  decide +kernel
theorem c1350tll_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1350tlll c1350tllr (by decide +kernel) c1350tlll_closed c1350tllr_closed
theorem c1350tlrl_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tlrl.values = true := by
  decide +kernel
theorem c1350tlrr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tlrr.values = true := by
  decide +kernel
theorem c1350tlr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c1350tlrl c1350tlrr (by decide +kernel) c1350tlrl_closed c1350tlrr_closed
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1350tll c1350tlr (by decide +kernel) c1350tll_closed c1350tlr_closed
theorem c1350trll_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350trll.values = true := by
  decide +kernel
theorem c1350trlr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350trlr.values = true := by
  decide +kernel
theorem c1350trl_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246542) c1350trll c1350trlr (by decide +kernel) c1350trll_closed c1350trlr_closed
theorem c1350trrl_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350trrl.values = true := by
  decide +kernel
theorem c1350trrr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350trrr.values = true := by
  decide +kernel
theorem c1350trr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258867) c1350trrl c1350trrr (by decide +kernel) c1350trrl_closed c1350trrr_closed
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c1350trl c1350trr (by decide +kernel) c1350trl_closed c1350trr_closed
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1351M : Machine 4 := unpackMachine4 15179917217
noncomputable def c1351tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb88812fe6d017097bf95405c3defe550000fe5d8540005d892810000995d854055000991dc476f7bdfc311da5ef7f02e2af7bdfc0b8a812f7f00000000060311d80097c82e2a97bdfc00000003281
noncomputable def c1351tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2bdfcbe32e2204cb77cb88bdfcddf017097f2b1c00072ec483000a04caeac05c3dfcac72a8e000120c05c26578b20170fe5e2c8002caecc2601540000e08002800050e000bcbb30980004aec483
noncomputable def c1351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 792620629613) c1351tl c1351tr
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf7f1fcba6570264f7bd2f7812fe5d92bb00048000), (unpackWindows 5 3 5 0xb82e2202a80028000), c1351t⟩
theorem c1351tl_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351tl.values = true := by
  decide +kernel
theorem c1351tr_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351tr.values = true := by
  decide +kernel
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 792620629613) c1351tl c1351tr (by decide +kernel) c1351tl_closed c1351tr_closed
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 1099933537
noncomputable def c1352tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f00fcc3f0cfc3fc3ff000c03f0cfc0c3c
noncomputable def c1352tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1cff0ffcfff30f1
noncomputable def c1352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1352tll c1352tlr
noncomputable def c1352trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e00cb0320038ffdc3f43fdcff7ffd
noncomputable def c1352trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cf38fceff3bcce033b0ce33383ce
noncomputable def c1352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1352trl c1352trr
noncomputable def c1352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1352tl c1352tr
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1352t⟩
theorem c1352tll_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tll.values = true := by
  decide +kernel
theorem c1352tlr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tlr.values = true := by
  decide +kernel
theorem c1352tl_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1352tll c1352tlr (by decide +kernel) c1352tll_closed c1352tlr_closed
theorem c1352trl_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352trl.values = true := by
  decide +kernel
theorem c1352trr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352trr.values = true := by
  decide +kernel
theorem c1352tr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1352trl c1352trr (by decide +kernel) c1352trl_closed c1352trr_closed
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1352tl c1352tr (by decide +kernel) c1352tl_closed c1352tr_closed
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 1099973217
noncomputable def c1353tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x539498ceae55552633ab953ac00262740002633695015400262740552633ab90000000ca05ca701319d8aa9c04c676000281319a800000000600000466d1802a9c04c67600004da3281
noncomputable def c1353tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a8e000120dd63800048372aa04c5538aa7013154e2aaa04c553aaaa813154e53940025d1aaa70000b26015498cdcd8002c66d50e53ac0000e08002800050e729c0002c995550009746
noncomputable def c1353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1353tl c1353tr
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2633026319b40048000), (unpackWindows 12 3 5 0x53ad5555caa9555aa9ce538aa72aaa539402a80028000), c1353t⟩
theorem c1353tl_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353tl.values = true := by
  decide +kernel
theorem c1353tr_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353tr.values = true := by
  decide +kernel
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1353tl c1353tr (by decide +kernel) c1353tl_closed c1353tr_closed
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 1099981217
noncomputable def c1354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ccccef33b00e00cb03230380fd3fc7ff10fc403003c70f1cfc70fd
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1354t⟩
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  decide +kernel
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 1099997217
noncomputable def c1355tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x759c0002c9a7670000b26b3ac0000e0ad3b26359b901540000e08002800050e016c98d66e4055000989db3ac002627400055a9281000000006000000003281000098d5a56ceb26359b9
noncomputable def c1355tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x759c04c6b6e7670131adb000a04c6aadd63800048300011ab520cb670131adb9da604c6d58b698131b5675a604c6d5ad3b0009746016c98d5cdaceb00097462d9c04c6d58aa38000483
noncomputable def c1355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745200422) c1355tl c1355tr
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x263502631ab40048000), (unpackWindows 12 3 5 0xb4ed675805b4ed375a65b4e7673ace2d9c02a80028000), c1355t⟩
theorem c1355tl_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355tl.values = true := by
  decide +kernel
theorem c1355tr_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355tr.values = true := by
  decide +kernel
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745200422) c1355tl c1355tr (by decide +kernel) c1355tl_closed c1355tr_closed
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 2507845337
noncomputable def c1356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33fc0ec0c8c0e30cf0f133c400c00c303003c7cf1
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1356t⟩
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  decide +kernel
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 2507845537
noncomputable def c1357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc403c00c00f0c3c00f1
noncomputable def c1357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cff338c33033cc0e00cb032c038cce
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1357t⟩
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tl.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tr.values = true := by
  decide +kernel
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 3787893217
noncomputable def c1358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33fc0ec0c8c0e30cccf1f3c40f100c3030c3c400d
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1358t⟩
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  decide +kernel
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 3787973217
noncomputable def c1359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c00f0c3c30f1
noncomputable def c1359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cff338c33033cc0e00cb032c038cce
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1359t⟩
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tl.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tr.values = true := by
  decide +kernel
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 8907861217
noncomputable def c1360t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf300c8300ecc0cc030d000c03330003c40ccd
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1360t⟩
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360t.values = true := by
  decide +kernel
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 8907877217
noncomputable def c1361tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0ecc0cccf32330c8c3320c03800f1033343330000c00c300fcc0c032
noncomputable def c1361tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf03c3cc0cf3333f33f3cffcf30f3ccccf3f33cf3cc030f
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212019) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1361t⟩
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tl.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tr.values = true := by
  decide +kernel
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212019) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 8907917217
noncomputable def c1362t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccc0cf00ccc0cf300fccc0320c03800f1000c03330033373033
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1362t⟩
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362t.values = true := by
  decide +kernel
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 8907941217
noncomputable def c1363tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccf7f0f10ccf4f33dfccc000f1000c033303ccc0f0f1
noncomputable def c1363tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033ff00ecc0ccc0cf300cbc0320f3f4fcfdff3f4300e
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c1363t⟩
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 2) c1363tl.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 2) c1363tr.values = true := by
  decide +kernel
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 2) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 8907997217
noncomputable def c1364t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033f303300fcc0ff3033f4c032000c03330003c4300e
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1364t⟩
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364t.values = true := by
  decide +kernel
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 21707869217
noncomputable def c1365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcdcf34fcdffc73f13fc43cdc3c7ff003c73f000c03f03fc03f1
noncomputable def c1365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30cc0ff3f383cecf3bfce33380cec33b00ec0c800e303bcce
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1365t⟩
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tl.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tr.values = true := by
  decide +kernel
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 21707877217
noncomputable def c1366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc8fcdff343cd3fc7ff1cf343f103c70f13fc00300fc33f0ffc33f1
noncomputable def c1366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffcc333f3bfce03fc3ce333bcce033800ec038c0ec33b3ce
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1366t⟩
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tl.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tr.values = true := by
  decide +kernel
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 21707909217
noncomputable def c1367tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa000143958b0000382000119b0e0b1652633ae1015498ceb855552633ae101540000e080003e23281b2b004c676000000032812ab004c67600000000180000137c460000281319a8aab004c67600002633615
noncomputable def c1367tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe98cdecd58b000989f000119be27f1638000483562c04c5538aa380004830154002627eaaa813154e015519bf118aaa813154e5554002711aaac0000b26b2b00002c98aac2633b3ec594002711acaa813154e
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 752817422) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1319cdf1026319bc0048000), (unpackWindows 12 3 5 0xb2b15560aac2b16b2ab5554aaae2ca555402a80028000), c1367t⟩
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367tl.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367tr.values = true := by
  decide +kernel
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 752817422) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 21707917217
noncomputable def c1368t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccc0ff03ccc0cf300fccc0320c03800f1000c033f003f373033
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1368t⟩
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368t.values = true := by
  decide +kernel
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 21707949217
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffdcff4ffdffc73f13fc43fdc3c7ff003c73f000c03f03fc03f1
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30cc0ff3f383cecf3bfce33380cec33b00ec0c800e303bcce
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 21707973217
noncomputable def c1370tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x158b0000382000a00014395552633ae1000098cda554e52633ae101540000e0aaac01319d80000000ca0400281319a800000000600000466d18072b004c67600004da3281
noncomputable def c1370tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x154002627d58b000989faaaa04c5538aa38000483c58e000120d5550009c462a9c04c5538055263373672b00002c9aaac0000b2653940027119caa813154e
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744936718) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2633026319b40048000), (unpackWindows 11 3 5 0x15561cac2b16aaaae554aa72aaa539402a80028000), c1370t⟩
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370tl.values = true := by
  decide +kernel
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370tr.values = true := by
  decide +kernel
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744936718) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 21707981217
noncomputable def c1371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffdcff4ffdffc73f13fc43fdc3c7ff003c73f000c03f03fc03f1
noncomputable def c1371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30cc0ff3f383cecf3bfce33380cec33b00ec0c800e303bcce
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1371t⟩
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tl.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tr.values = true := by
  decide +kernel
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 21707997217
noncomputable def c1372t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff0c03b303303fcc0ffd000c033f0003c4c032
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1372t⟩
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 2) c1372t.values = true := by
  decide +kernel
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 22987845217
noncomputable def c1373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3303fcccec038c0ef3380323fc7ff10fc403003c70f1cfc7032
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1373t⟩
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  decide +kernel
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 1292173297
noncomputable def c1374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f03230380f100c0cf003303cd
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1374t⟩
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  decide +kernel
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 2572173297
noncomputable def c1375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f03230c8c0e00c40f100c0cf003303cd
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1375t⟩
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  decide +kernel
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 3852173297
noncomputable def c1376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc7cf003330f000c00f033c30cc
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce003f00e3038cceff340320f373cd3f37032
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1376t⟩
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tl.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 7692173297
noncomputable def c1377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f03230380f100c0cf003303cd
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1377t⟩
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  decide +kernel
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 8972173297
noncomputable def c1378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f03230c8c0e00c40f100c0cf003303cd
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1378t⟩
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  decide +kernel
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 10252173297
noncomputable def c1379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc7cf003330f000c00f033c30cc
noncomputable def c1379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce003f00e3038cceff340320f373cd3f37032
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1379t⟩
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  decide +kernel
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 15372173297
noncomputable def c1380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03ff0cb3cdc0c8c0ec3c4c3103c40cc00c0cf033303cd
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1380t⟩
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  decide +kernel
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 16652173297
noncomputable def c1381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc0c8c3230380f100c0cf003303cd
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1381t⟩
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  decide +kernel
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 20492173297
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc7cf003330f000c00f033c30cc
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce00ff00e3038cceff340320f373cd3f37032
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 21772173297
noncomputable def c1383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff03230380f100c0cf003303cd
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1383t⟩
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  decide +kernel
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 23052173297
noncomputable def c1384tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1384tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf34ff1ffc43cdc3c43f10f333cc03c73f1
noncomputable def c1384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1384tll c1384tlr
noncomputable def c1384trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303b3f2003b00e03cb0f2ff34032c0c83f2
noncomputable def c1384trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffce00fc0ff0f3b3cec338ccef338fce
noncomputable def c1384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1384trl c1384trr
noncomputable def c1384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1384tl c1384tr
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1384t⟩
theorem c1384tll_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tll.values = true := by
  decide +kernel
theorem c1384tlr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tlr.values = true := by
  decide +kernel
theorem c1384tl_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1384tll c1384tlr (by decide +kernel) c1384tll_closed c1384tlr_closed
theorem c1384trl_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384trl.values = true := by
  decide +kernel
theorem c1384trr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384trr.values = true := by
  decide +kernel
theorem c1384tr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1384trl c1384trr (by decide +kernel) c1384trl_closed c1384trr_closed
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1384tl c1384tr (by decide +kernel) c1384tl_closed c1384tr_closed
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 140173397
noncomputable def c1385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f03230380f100c0cf003303cd
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1385t⟩
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  decide +kernel
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 396173397
noncomputable def c1386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c38303cfcb332c3c8c0e0f343cc03c4ff000c0cf00333032
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1386t⟩
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  decide +kernel
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 460173397
noncomputable def c1387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3403103c40cc00c0cf03fc03cc
noncomputable def c1387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0e3c3b0f230cb3323ccb3f2
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1387t⟩
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tl.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tr.values = true := by
  decide +kernel
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 524173397
noncomputable def c1388tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x700074540000000ca06f7500edac82dd403b6b2157500edac801547466b215750007ac8bdd4001eb200028007aa80000000060000022071802dd4001eb22ea90007ac8
noncomputable def c1388tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbdee76d6ea4002a335ba9baae76d6ea4b7b9db5ba955ee76d6ea557b80f5ba9bdee03d6ea6eab80f5ba9000003d5c5405b80f5ba92dee03d6ea405b9db5ba9
noncomputable def c1388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68039297) c1388tll c1388tlr
noncomputable def c1388trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbaa400024780551d1091e000a881d439575000091ebdd40002479529000038200007440e08055000038255d403d6f26f7500f5bc9baa40000e08002800050e
noncomputable def c1388trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2dd403a259800000e883b55ee03b555af7b80ed556016e746555957b8007556bdee001d55aeab8007556bdd4001e4d8aa900e8cc22dee001d558b7b80ed556
noncomputable def c1388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206461552290) c1388trl c1388trr
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787322198985) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x7464e8800ed01d0881c0038000), (unpackWindows 12 3 5 0xbdeeabdcb7bdd57016f754af752aea2dd402a80028000), c1388t⟩
theorem c1388tll_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tll.values = true := by
  decide +kernel
theorem c1388tlr_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tlr.values = true := by
  decide +kernel
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68039297) c1388tll c1388tlr (by decide +kernel) c1388tll_closed c1388tlr_closed
theorem c1388trl_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388trl.values = true := by
  decide +kernel
theorem c1388trr_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388trr.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206461552290) c1388trl c1388trr (by decide +kernel) c1388trl_closed c1388trr_closed
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 2) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787322198985) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 588173397
noncomputable def c1389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033c38003cfcb332c3c8c0e0f343cc03c4ff000c0cf00333032
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1389t⟩
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  decide +kernel
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 780173397
noncomputable def c1390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c40cc00c0cf0f3c30cc
noncomputable def c1390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3333cccc0e3f37fcdc0cbc0e
noncomputable def c1390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1390tl c1390tr
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1390t⟩
theorem c1390tl_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tl.values = true := by
  decide +kernel
theorem c1390tr_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tr.values = true := by
  decide +kernel
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1390tl c1390tr (by decide +kernel) c1390tl_closed c1390tr_closed
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 844173397
noncomputable def c1391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0ccf03233c8ff20f300f100c0cf003303cd
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1391t⟩
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  decide +kernel
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 1036173397
noncomputable def c1392tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5500edae0bdd4001eb22ea90007ac8001c001d150b750007ac8000000006000001d11180000a001eaa15750007ac8
noncomputable def c1392tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb7500f5bc955ee03d6ea6f7b80f5ba9000a76d6ea6eab80f5ba90000888ca0400000f5715016e03d6ea4b7b80f5ba9
noncomputable def c1392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1392tll c1392tlr
noncomputable def c1392trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ea9000091e000a7445439575000091ebdd400024795290000382bdd403d6f240550000382baa40000e08002800050e
noncomputable def c1392trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3a22eef7b8007556016e03b5558b7b80075562dd4001e4d805500e8c46baae001d55957b8007556
noncomputable def c1392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733365696162) c1392trl c1392trr
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474516966345) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1d1101da03a00038000), (unpackWindows 12 3 5 0xbdeeabdcb7bdd57016f754af752aea2dd402a80028000), c1392t⟩
theorem c1392tll_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tll.values = true := by
  decide +kernel
theorem c1392tlr_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tlr.values = true := by
  decide +kernel
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1392tll c1392tlr (by decide +kernel) c1392tll_closed c1392tlr_closed
theorem c1392trl_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392trl.values = true := by
  decide +kernel
theorem c1392trr_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392trr.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733365696162) c1392trl c1392trr (by decide +kernel) c1392trl_closed c1392trr_closed
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474516966345) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 1164173397
noncomputable def c1393tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaa403b6b82ea90007ac8001c001d150aa900edae055d4001eb22f750007ac8000000006000002227180000a001eaa0aa90007ac8
noncomputable def c1393tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15476d6f2405500f5bc955d403d6f26f7500f5bc9baae03d6ea557b80f5ba90001138ca0400000f57152aae03d6ea6f7b80f5ba9
noncomputable def c1393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1393tll c1393tlr
noncomputable def c1393trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaa40002478002a22750e55d4000247af75000091e54a40000e080001d11382bdd476d6f240550000382baa40000e08002800050e
noncomputable def c1393trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3a22eef7b80075562aae03b555aeab80ed5562aae001d55aeab800755654b0001da8957500079362aa403a311957b8007556
noncomputable def c1393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22847494430) c1393trl c1393trr
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474547112905) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xe8880ed01d0889c0038000), (unpackWindows 11 3 5 0x17bdd57bdd572aaf7548aa95eea55d402a80028000), c1393t⟩
theorem c1393tll_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393tll.values = true := by
  decide +kernel
theorem c1393tlr_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393tlr.values = true := by
  decide +kernel
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1393tll c1393tlr (by decide +kernel) c1393tll_closed c1393tlr_closed
theorem c1393trl_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393trl.values = true := by
  decide +kernel
theorem c1393trr_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393trr.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22847494430) c1393trl c1393trr (by decide +kernel) c1393trl_closed c1393trr_closed
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 2) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474547112905) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 1228173397
noncomputable def c1394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc33303ccc0ec3cb3f23c3b03203c43cd033003033c0ff00f33332
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1394t⟩
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  decide +kernel
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 1292173497
noncomputable def c1395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c3f00f1c3c7cf000c303033c00fc
noncomputable def c1395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc0ef03bfcd0f373cd3f37032
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1395t⟩
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tl.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tr.values = true := by
  decide +kernel
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 2572173497
noncomputable def c1396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e303f0320f373cd30cb03103c40fc00c0cf0c3f30f1
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1396t⟩
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  decide +kernel
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 3852173497
noncomputable def c1397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f03230380f100c0cf003f03cd
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1397t⟩
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  decide +kernel
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 8972173497
noncomputable def c1398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f3703230380f100c0cf003f000d
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1398t⟩
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  decide +kernel
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 10252173497
noncomputable def c1399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc7cf003f30f000c00f033c30fc
noncomputable def c1399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf338c0fc038c0e3338032c0c8fcd0f373cdff3400e
noncomputable def c1399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1399tl c1399tr
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1399t⟩
theorem c1399tl_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tl.values = true := by
  decide +kernel
theorem c1399tr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tr.values = true := by
  decide +kernel
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1399tl c1399tr (by decide +kernel) c1399tl_closed c1399tr_closed
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 15372173497
noncomputable def c1400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c40fc00c0cf0f3c30fc
noncomputable def c1400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0c8c0e30fffcd0f373cd3f37032
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1400t⟩
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tl.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tr.values = true := by
  decide +kernel
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 16652173497
noncomputable def c1401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f133f3cfc03c40fc00c0cf0f3c30fc
noncomputable def c1401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc0e30ff032cf34fcdff37c32
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1401t⟩
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tl.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tr.values = true := by
  decide +kernel
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 20492173497
noncomputable def c1402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff03230380f100c0cf003f03cd
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1402t⟩
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  decide +kernel
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 23052173497
noncomputable def c1403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f103c70f1cfc7cf003f30f000c00f033c30fc
noncomputable def c1403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cce30ff0ce30380ce333b032003bfcdcf34fcd00cb00e
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1403t⟩
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tl.values = true := by
  decide +kernel
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tr.values = true := by
  decide +kernel
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 396173597
noncomputable def c1404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33038f0ec3cb032cccb3f203c40fc0ff0cf000c03303fc03cd
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1404t⟩
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  decide +kernel
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 460173597
noncomputable def c1405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383c3c0c8cf23fc833103c40fc00c0cf00ff03cd
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1405t⟩
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  decide +kernel
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 524173597
noncomputable def c1406tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x700074d4bdd4001eb215260007ac8015474e6b20b750007ac8000000006000002607180000a001eaa25750007ac8
noncomputable def c1406tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ea900f5bb195ee03d6ea6f7b80f5ba9000a9cd6ea552b80f5ba90001038ca0400000f5715016e03d6ea4b7b80f5ba9
noncomputable def c1406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1406tll c1406tlr
noncomputable def c1406trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x551d3091e95d4000247af75000091e54980002478002800050ebaa40000e0a4c90000382000074c0e08002a60750e
noncomputable def c1406trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3a60ec05b9d395562dd403a659a57b80075562aa403a730952b80075562dee001d55af7b8007556
noncomputable def c1406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206461552166) c1406trl c1406trr
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xe9c9d3001d2981c0038000), (unpackWindows 13 3 5 0x5ef795ee5bdd52b80b7baa4a932f754aea2dd402a80028000), c1406t⟩
theorem c1406tll_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tll.values = true := by
  decide +kernel
theorem c1406tlr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tlr.values = true := by
  decide +kernel
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1406tll c1406tlr (by decide +kernel) c1406tll_closed c1406tlr_closed
theorem c1406trl_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406trl.values = true := by
  decide +kernel
theorem c1406trr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406trr.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206461552166) c1406trl c1406trr (by decide +kernel) c1406trl_closed c1406trr_closed
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 588173597
noncomputable def c1407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0030c0cc0ec3cb3f23c3b03203c43cd03f003033c0ff00ff3332
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1407t⟩
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  decide +kernel
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 1036173597
noncomputable def c1408tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x562e03d6ea4aac00f5bb1bdee03d6ea40002623281000003d5c5717b80f5ba9001c001d3531750007ac85618001eb200028007aa8000000006000001d31180bdd4001eb200000003281
noncomputable def c1408tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x158b8007556000003a62eef7b80075562ab0001d89805500e9c46c5ee001d55af75000091ec5d40002478002800050ebaa40000e0b0c90000382000a74c5439586000091e
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3a6203a40038000), (unpackWindows 10 3 5 0xaac2b17c5ef7bdd58662eabdd402a80028000), c1408t⟩
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408tl.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408tr.values = true := by
  decide +kernel
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 1164173597
noncomputable def c1409tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550000382962e03d6ea552c00f5bb1bdee03d6ea400044e3281000003d5c5717b80f5ba9001c001d3531750007ac89618001eb200028007aa8000000006000002627180bdd4001eb200000003281
noncomputable def c1409tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x962e001d55800000e98bbbdee001d55952c00076262aa403a711b17b80075569618000247af75000091ec5d40002478002800050ec3240000e080001d31382000a989d4380551d3191e
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206461522818) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1d3101d2989c0038000), (unpackWindows 11 3 5 0xa96258be2f7bdee554a58662eabdd402a80028000), c1409t⟩
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409tl.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409tr.values = true := by
  decide +kernel
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206461522818) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 1228173597
noncomputable def c1410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f3703230383fc00c0cf003f00f1
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1410t⟩
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  decide +kernel
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 1292181297
noncomputable def c1411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303800f0f3703230c80f100340cc00c0cf000c40cd
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1411t⟩
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  decide +kernel
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 14092181297
noncomputable def c1412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e00ff03203343cd30c803103c4cf000c0c30033000d
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1412t⟩
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  decide +kernel
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 76181397
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x337ff100373f1c3c43f13fc403103330cc33c003003c30f0f3c00f1
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03cc0cf03f338c0e333830330c8032c0c8fcd0f373cdff3700e
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 140181397
noncomputable def c1414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383030f3703230c80f100340cc00c0cf000c40cd
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1414t⟩
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  decide +kernel
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 204181397
noncomputable def c1415tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3333f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1415tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf3400d03370cdcfc4ff103c70f10fc7ff1
noncomputable def c1415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1415tll c1415tlr
noncomputable def c1415trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e30383f2cfc800e30c80f2ff34032c0cb0f2
noncomputable def c1415trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0ffce0c0f3030f3b3cec338ccef338fce
noncomputable def c1415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1415trl c1415trr
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1415t⟩
theorem c1415tll_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tll.values = true := by
  decide +kernel
theorem c1415tlr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tlr.values = true := by
  decide +kernel
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1415tll c1415tlr (by decide +kernel) c1415tll_closed c1415tlr_closed
theorem c1415trl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415trl.values = true := by
  decide +kernel
theorem c1415trr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415trr.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1415trl c1415trr (by decide +kernel) c1415trl_closed c1415trr_closed
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 396181397
noncomputable def c1416tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f0f03c000f03f0c3fc30c03c3cc300f0c30c30000c00c30330c33c30
noncomputable def c1416tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0c0fc0fcf00f3c33cf0ff3c30cf0333c3f0f0cc3c0f0f0033c3ccf0
noncomputable def c1416tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12528) c1416tllll c1416tlllr
noncomputable def c1416tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcccc333000cc0ffc33ff0c03330ff033fc333f0f0fc033f003fc3cff0
noncomputable def c1416tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc400f100cc7033103cc70031030c70fccc0f300fcc000c70c31
noncomputable def c1416tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c1416tllrl c1416tllrr
noncomputable def c1416tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c1416tlll c1416tllr
noncomputable def c1416tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f1ccfc4c3f100fc703f1f0fc4f0f1fc3c430f1303c7c0f1cc3c40cf1
noncomputable def c1416tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0034c00d3ffc7fff100037cff10ffc70ff1fcfc40ff133fc73ff1
noncomputable def c1416tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c1416tlrll c1416tlrlr
noncomputable def c1416tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0cd0c33700cdc3c3400cd30334030dc0c34cc0d030370c0df30340f0d
noncomputable def c1416tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3733cdc0f34c3cdf0f34cccdf33340ccd3c337f0cdc333403cd
noncomputable def c1416tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1416tlrrl c1416tlrrr
noncomputable def c1416tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c1416tlrl c1416tlrr
noncomputable def c1416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1416tll c1416tlr
noncomputable def c1416trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c32330c83032300cbc032030cbcfcd000cb0fcdfcf340fcd33f370032
noncomputable def c1416trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc800f2c3cc8cf32f3ccbc3320cccb03320f0c8033230cc80f32
noncomputable def c1416trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248882) c1416trlll c1416trllr
noncomputable def c1416trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff233fc833f2c0fc8c3f203fc8ccf20f3c80cf2303c830f2c33c803f2
noncomputable def c1416trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3303bcc0efc0380c0ec3038300ecc038c00e0003b000ef0038f00e
noncomputable def c1416trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1416trlrl c1416trlrr
noncomputable def c1416trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1416trll c1416trlr
noncomputable def c1416trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf0e0fc3b0f0e0cc380f0e33c3b030e30c3bfc0ecf038fc0e00c3bc30e
noncomputable def c1416trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33383cce0333b0cce3333b30ce3c33bc0cec0338c0ce0c33bf0ce
noncomputable def c1416trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1416trrll c1416trrlr
noncomputable def c1416trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fce33f3bf3ceccf38f3ce03f38c3cef0f3803ce3f33bfccec0f3833ce
noncomputable def c1416trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0fcf03f0c0c0f03c3c0c0303c0c0cffce0ff3b3fcefff38c303
noncomputable def c1416trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249806) c1416trrrl c1416trrrr
noncomputable def c1416trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c1416trrl c1416trrr
noncomputable def c1416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c1416trl c1416trr
noncomputable def c1416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1416tl c1416tr
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1416t⟩
theorem c1416tllll_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tllll.values = true := by
  decide +kernel
theorem c1416tlllr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlllr.values = true := by
  decide +kernel
theorem c1416tlll_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12528) c1416tllll c1416tlllr (by decide +kernel) c1416tllll_closed c1416tlllr_closed
theorem c1416tllrl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tllrl.values = true := by
  decide +kernel
theorem c1416tllrr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tllrr.values = true := by
  decide +kernel
theorem c1416tllr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c1416tllrl c1416tllrr (by decide +kernel) c1416tllrl_closed c1416tllrr_closed
theorem c1416tll_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c1416tlll c1416tllr (by decide +kernel) c1416tlll_closed c1416tllr_closed
theorem c1416tlrll_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlrll.values = true := by
  decide +kernel
theorem c1416tlrlr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlrlr.values = true := by
  decide +kernel
theorem c1416tlrl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c1416tlrll c1416tlrlr (by decide +kernel) c1416tlrll_closed c1416tlrlr_closed
theorem c1416tlrrl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlrrl.values = true := by
  decide +kernel
theorem c1416tlrrr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlrrr.values = true := by
  decide +kernel
theorem c1416tlrr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1416tlrrl c1416tlrrr (by decide +kernel) c1416tlrrl_closed c1416tlrrr_closed
theorem c1416tlr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c1416tlrl c1416tlrr (by decide +kernel) c1416tlrl_closed c1416tlrr_closed
theorem c1416tl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1416tll c1416tlr (by decide +kernel) c1416tll_closed c1416tlr_closed
theorem c1416trlll_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trlll.values = true := by
  decide +kernel
theorem c1416trllr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trllr.values = true := by
  decide +kernel
theorem c1416trll_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248882) c1416trlll c1416trllr (by decide +kernel) c1416trlll_closed c1416trllr_closed
theorem c1416trlrl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trlrl.values = true := by
  decide +kernel
theorem c1416trlrr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trlrr.values = true := by
  decide +kernel
theorem c1416trlr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1416trlrl c1416trlrr (by decide +kernel) c1416trlrl_closed c1416trlrr_closed
theorem c1416trl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1416trll c1416trlr (by decide +kernel) c1416trll_closed c1416trlr_closed
theorem c1416trrll_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trrll.values = true := by
  decide +kernel
theorem c1416trrlr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trrlr.values = true := by
  decide +kernel
theorem c1416trrl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1416trrll c1416trrlr (by decide +kernel) c1416trrll_closed c1416trrlr_closed
theorem c1416trrrl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trrrl.values = true := by
  decide +kernel
theorem c1416trrrr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trrrr.values = true := by
  decide +kernel
theorem c1416trrr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249806) c1416trrrl c1416trrrr (by decide +kernel) c1416trrrl_closed c1416trrrr_closed
theorem c1416trr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c1416trrl c1416trrr (by decide +kernel) c1416trrl_closed c1416trrr_closed
theorem c1416tr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c1416trl c1416trr (by decide +kernel) c1416trl_closed c1416trr_closed
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1416tl c1416tr (by decide +kernel) c1416tl_closed c1416tr_closed
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 460181397
noncomputable def c1417tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xd00c340c31003c40cf1003300ccc000c030f00cfc00031
noncomputable def c1417tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330e00c0cc0f2333c8300e300c830320333403cd03f343332
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 2 3 2 0xc0), c1417t⟩
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tl.values = true := by
  decide +kernel
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tr.values = true := by
  decide +kernel
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 524181397
noncomputable def c1418tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x408600000140400000000c5017df2801cd75a057ca00735d6829f2801cd75a0014a1ce85d687df28000775a057ca0001dd6829f28000775a000050001dd280000000000c0102180001ce1400000e5954d01f29a0001dd68
noncomputable def c1418tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1f7df1cd75f2900014e85d7ca457df1cd75f290057c735d7ca5f29f1cd75f2929f7c735d7ca457df00775f2929f7c01dd7ca4015f00775f290000001dd405404080000181d7ca7c01dd7ca5f7df00775f29
noncomputable def c1418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1498727681) c1418tll c1418tlr
noncomputable def c1418trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x101ce595227df28000768d9f7ca00001a1e0001400002838a7ca00001a1e7ca6800006878014a000007027ca6800001c0800100001c87529f2801dd7da5f7ca00775f692181400001c08a69a00000702
noncomputable def c1418trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x57ca00739a860102001ce598df7df00734a7615f7c01cd29d8a7df00734a760057c73a129d857df0001ca7629f7c000729d8529a0073a15a00014e5952938014a1ce59a567ca7c000729d9f7df0001ca76
noncomputable def c1418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 548218215714106) c1418trl c1418trr
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 96525102833513) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x73a11ce58e5950073801cd0001c0000), (unpackWindows 15 3 6 0x1f7df29f7c57df7ca7c015f7ca69021800041f7ca29f2857ca005280408000140000), c1418t⟩
theorem c1418tll_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tll.values = true := by
  decide +kernel
theorem c1418tlr_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tlr.values = true := by
  decide +kernel
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1498727681) c1418tll c1418tlr (by decide +kernel) c1418tll_closed c1418tlr_closed
theorem c1418trl_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418trl.values = true := by
  decide +kernel
theorem c1418trr_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418trr.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 548218215714106) c1418trl c1418trr (by decide +kernel) c1418trl_closed c1418trr_closed
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 96525102833513) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 588181397
noncomputable def c1419tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15428000382000003de0541050000a1d0020001d5760aa0000281000000006020aa0007714000a001eec00000003281
noncomputable def c1419tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x41403ba54c0081dd292b0000e94a50c0004a48403000a000183800021084030001242100c0004a52403
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085450114) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4a5274a477480774a48921084200038000), (unpackWindows 5 3 5 0x4154002008280028000), c1419t⟩
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tl.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tr.values = true := by
  decide +kernel
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085450114) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 716181397
noncomputable def c1420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383330f3703230c80f100340cc00c0cf000c40cd
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1420t⟩
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  decide +kernel
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 780181397
noncomputable def c1421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x340cdc3c4cf1f3c70cc00c7cf000c0cf003300f1
noncomputable def c1421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccff33f038333cccf03230c8fcd0f373cdff34c0e
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1421t⟩
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tl.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tr.values = true := by
  decide +kernel
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 844181397
noncomputable def c1422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333fc8c0e30c83cdc0c8cf2003403103c40cc00c0cf00f300cd
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1422t⟩
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  decide +kernel
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1423M : Machine 4 := unpackMachine4 1036181397
noncomputable def c1423tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf0cf3c0ccf0033c30cf0f33c3c0f00c3c300f0000c000f0303c330f0
noncomputable def c1423tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c700f10033300cc000c7c3f00cfc303f0ff3c003f030fc333f0
noncomputable def c1423tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c1423tlll c1423tllr
noncomputable def c1423tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fc7cff1fcfc40ff1c3fc433f1ccfc4c3f100fc703f1f0fc4f3f1
noncomputable def c1423tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03340ccd0033700cd30337000d00c37fff1cffc4fff100037030d
noncomputable def c1423tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1423tlrl c1423tlrr
noncomputable def c1423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1423tll c1423tlr
noncomputable def c1423trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fcd33f37f3cdccf34f3cd03f34c3cdf0f3403cd33337cccdc0f3433cd
noncomputable def c1423trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0038c00e033cb0cf2333c800f2c03c8c032000cb00320c0c8c0f2
noncomputable def c1423trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249805) c1423trll c1423trlr
noncomputable def c1423trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc338ccce0c33b30ce3c338330e30338c30e0c03b030ef0c3bc0ce
noncomputable def c1423trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccfc333fcf380333c0ccc33ceccf38fcce0f33b3cceff338f3ce
noncomputable def c1423trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249038) c1423trrl c1423trrr
noncomputable def c1423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c1423trl c1423trr
noncomputable def c1423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199885) c1423tl c1423tr
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1423t⟩
theorem c1423tlll_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tlll.values = true := by
  decide +kernel
theorem c1423tllr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tllr.values = true := by
  decide +kernel
theorem c1423tll_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c1423tlll c1423tllr (by decide +kernel) c1423tlll_closed c1423tllr_closed
theorem c1423tlrl_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tlrl.values = true := by
  decide +kernel
theorem c1423tlrr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tlrr.values = true := by
  decide +kernel
theorem c1423tlr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1423tlrl c1423tlrr (by decide +kernel) c1423tlrl_closed c1423tlrr_closed
theorem c1423tl_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1423tll c1423tlr (by decide +kernel) c1423tll_closed c1423tlr_closed
theorem c1423trll_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423trll.values = true := by
  decide +kernel
theorem c1423trlr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423trlr.values = true := by
  decide +kernel
theorem c1423trl_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249805) c1423trll c1423trlr (by decide +kernel) c1423trll_closed c1423trlr_closed
theorem c1423trrl_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423trrl.values = true := by
  decide +kernel
theorem c1423trrr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423trrr.values = true := by
  decide +kernel
theorem c1423trr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249038) c1423trrl c1423trrr (by decide +kernel) c1423trrl_closed c1423trrr_closed
theorem c1423tr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c1423trl c1423trr (by decide +kernel) c1423trl_closed c1423trr_closed
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199885) c1423tl c1423tr (by decide +kernel) c1423tl_closed c1423tr_closed
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 1100181397
noncomputable def c1424tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c40310cc43cc03330cccf30ff00fc33f033c003003c30f0f3c3ff0
noncomputable def c1424tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf37ccd0f370cdcc340cd333700dffc400dcfc4cf1f3c43f13fc430d
noncomputable def c1424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1424tll c1424tlr
noncomputable def c1424trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303800ec03b3f233c83f23fc80f2ccc8f3230cbfcd00cb0320ccb0f2
noncomputable def c1424trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccffcecf38fce0ccfccec338ccefc3830ecc38f0e03383ce
noncomputable def c1424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1424trl c1424trr
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1424t⟩
theorem c1424tll_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tll.values = true := by
  decide +kernel
theorem c1424tlr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tlr.values = true := by
  decide +kernel
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1424tll c1424tlr (by decide +kernel) c1424tll_closed c1424tlr_closed
theorem c1424trl_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424trl.values = true := by
  decide +kernel
theorem c1424trr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424trr.values = true := by
  decide +kernel
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1424trl c1424trr (by decide +kernel) c1424trl_closed c1424trr_closed
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 1164181397
noncomputable def c1425tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1f29a00735d804086000001404529a0001dd687ca68000775a0529a00735d8000000e5d54d00a7ca0001dd680000000000c0102180001ce1400014000774a1f7ca0001dd68
noncomputable def c1425tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1f7ca00775f6900528735d7da5f7df00775f290052801dd7da4a7ca00775f6914a7c01dd7ca5f29f00775f2900001755314040000007750150102000006074a7df00775f29
noncomputable def c1425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c1425tll c1425tlr
noncomputable def c1425trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1f29a00001a1e0004073975488000500000a0e29f2800006879f7ca00001a1e0052800001c09f29a000007027df28735d7da400100001c8752181400001c08a69a00000702
noncomputable def c1425trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1f29f00734a760102001ce5d8ca7df0001ca767df7c000729d8529f00734a7614a6801ce8178529f0001ca7629a80000734e8000539754a4e0052873976959f29f0001ca76
noncomputable def c1425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 184486025353782) c1425trl c1425trr
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 184486509109097) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x1ce5ce5d50073801cd0001c0000), (unpackWindows 14 3 6 0x7df7ca7df7ca7c529f7ca68529a4086000107df28a7ca005280408000140000), c1425t⟩
theorem c1425tll_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tll.values = true := by
  decide +kernel
theorem c1425tlr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tlr.values = true := by
  decide +kernel
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c1425tll c1425tlr (by decide +kernel) c1425tll_closed c1425tlr_closed
theorem c1425trl_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425trl.values = true := by
  decide +kernel
theorem c1425trr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425trr.values = true := by
  decide +kernel
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 184486025353782) c1425trl c1425trr (by decide +kernel) c1425trl_closed c1425trr_closed
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 184486509109097) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 1228181397
noncomputable def c1426tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcd033340cf100034030d003300031000c030f00cfc000f1
noncomputable def c1426tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcc330e00ccc0cf3303c8ccf203f34c0320c0c8300e
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c1426t⟩
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tl.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tr.values = true := by
  decide +kernel
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 1292181497
noncomputable def c1427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c403103c70f1f3c00fc00c303033c30fc
noncomputable def c1427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e303f03230c8c0ecf34fcd03370cd0f37fcd
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1427t⟩
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tl.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tr.values = true := by
  decide +kernel
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 14092181497
noncomputable def c1428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd00c40f1c3c40fc00c3c3033c30fc
noncomputable def c1428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc32303b3cd0334ccd0f37032
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1428t⟩
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tl.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tr.values = true := by
  decide +kernel
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 76181597
noncomputable def c1429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383c30f3703230c80f100340fc00c0cf000c40cd
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1429t⟩
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  decide +kernel
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 140181597
noncomputable def c1430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383c30f3703230c80f100340fc00c0cf000c40cd
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1430t⟩
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  decide +kernel
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 204181597
noncomputable def c1431tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc40fcc3f0cf000c00f0c3c3cf0
noncomputable def c1431tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33400d0334ff1c3c43f1cfc7ff1
noncomputable def c1431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1431tll c1431tlr
noncomputable def c1431trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc038c320038032cf34fcdff37032
noncomputable def c1431trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fcce033b0ce33383c3
noncomputable def c1431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1431trl c1431trr
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1431t⟩
theorem c1431tll_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tll.values = true := by
  decide +kernel
theorem c1431tlr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tlr.values = true := by
  decide +kernel
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1431tll c1431tlr (by decide +kernel) c1431tll_closed c1431tlr_closed
theorem c1431trl_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431trl.values = true := by
  decide +kernel
theorem c1431trr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431trr.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1431trl c1431trr (by decide +kernel) c1431trl_closed c1431trr_closed
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 396181597
noncomputable def c1432tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xd000c400f1033c43ff0000c00f300c3c000fc
noncomputable def c1432tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c333fc8300e0fc38303200f340fcd300c8c3f2
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c1432t⟩
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tl.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tr.values = true := by
  decide +kernel
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 460181597
noncomputable def c1433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cff23038c320f3703233c800d0cc40f10ff003033c00fc00c40cd
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1433t⟩
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  decide +kernel
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 524181597
noncomputable def c1434tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x4086000001405f7ca0001dd6829a30000775a0014a1cf85d6800000f5954d0057ca0001dd680000000000c0102180001cf1400014000774a1a7ca0001dd68
noncomputable def c1434tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x7ca6801dd7cc5a7df00775f297df7c01dd7ca400053e175f290057c01dd7ca4a69f00775f290000165531404000000775015010200000607457df00775f29
noncomputable def c1434tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c1434tll c1434tlr
noncomputable def c1434trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x7ca68000730f9f7ca00001a1e29a300000687800101cf5952268c6800001c08000500000a0e2181400001c08014a000007027ca6800001c09a7ca00001a1e
noncomputable def c1434trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x4080073d6637df7c000729d8015f1cf84a7615f2801cf6a1857df0001ca760052873d66958529a0073e15a29a7c000729d9a7df0001ca76
noncomputable def c1434tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22504884814) c1434trl c1434trr
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 68719593589) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x1cf8473d63d65401cf0001c0000), (unpackWindows 16 3 6 0x7df7da7df15f7ca69f0057df29a40860001029a31f7ca69f2857ca005280408000140000), c1434t⟩
theorem c1434tll_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tll.values = true := by
  decide +kernel
theorem c1434tlr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tlr.values = true := by
  decide +kernel
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c1434tll c1434tlr (by decide +kernel) c1434tll_closed c1434tlr_closed
theorem c1434trl_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434trl.values = true := by
  decide +kernel
theorem c1434trr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434trr.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22504884814) c1434trl c1434trr (by decide +kernel) c1434trl_closed c1434trr_closed
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 68719593589) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 588181597
noncomputable def c1435tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15428000382000003de0541050000a1d0020001d5760aa0000281000000006020aa0007794000a001eec00000003281
noncomputable def c1435tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x41403be54c0081df292b0000f94a50c0004a48403000a000183800021084030001242100c0004a52403
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085450114) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4a527ca477c8077ca48921084200038000), (unpackWindows 5 3 5 0x4154002008280028000), c1435t⟩
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435tl.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435tr.values = true := by
  decide +kernel
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085450114) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 780181597
noncomputable def c1436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc3c400dc0370fc00c7cf000c0cf003f00f1
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff330383f3cfcffcdc0cb3cdf3343cd3f34c32
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1436t⟩
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tl.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 844181597
noncomputable def c1437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x337ff100373f1c3c43f13fc403103f30fc33c003003c30f0f3c00f1
noncomputable def c1437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f338c0e33383f330c8032c0c8fcd0f373cdff3700e
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1437t⟩
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tl.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tr.values = true := by
  decide +kernel
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 1036181597
noncomputable def c1438tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff0f3fc330f003fc30ff0303c3c0f0000c000f0c03c030f0
noncomputable def c1438tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc400f1c03c403f1003f300fccffc0fff0fffc00031
noncomputable def c1438tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1438tlll c1438tllr
noncomputable def c1438tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc70ff133fc7cff13cfc7f3f1f0fc433f1ccfc40ff1
noncomputable def c1438tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3703cd30f37c3cd0033700cd3ffc7fff10003403cd
noncomputable def c1438tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c1438tlrl c1438tlrr
noncomputable def c1438tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1438tll c1438tlr
noncomputable def c1438trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c80032c00c8c032cff34ffcd33f37cfcd0ff37ffcd
noncomputable def c1438trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc338c0cef033830ce0c03800cec0038c00ef003b00ce
noncomputable def c1438trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1438trll c1438trlr
noncomputable def c1438trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3b33ce3cf3bf3ce30f3bc3cefc33803cec0f3833ce
noncomputable def c1438trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fcc03f3c0fccc3f3cff38ffce33f3bcfce0ff3bffce
noncomputable def c1438trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200654) c1438trrl c1438trrr
noncomputable def c1438tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c1438trl c1438trr
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1438t⟩
theorem c1438tlll_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tlll.values = true := by
  decide +kernel
theorem c1438tllr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tllr.values = true := by
  decide +kernel
theorem c1438tll_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1438tlll c1438tllr (by decide +kernel) c1438tlll_closed c1438tllr_closed
theorem c1438tlrl_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tlrl.values = true := by
  decide +kernel
theorem c1438tlrr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tlrr.values = true := by
  decide +kernel
theorem c1438tlr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c1438tlrl c1438tlrr (by decide +kernel) c1438tlrl_closed c1438tlrr_closed
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1438tll c1438tlr (by decide +kernel) c1438tll_closed c1438tlr_closed
theorem c1438trll_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438trll.values = true := by
  decide +kernel
theorem c1438trlr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438trlr.values = true := by
  decide +kernel
theorem c1438trl_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1438trll c1438trlr (by decide +kernel) c1438trll_closed c1438trlr_closed
theorem c1438trrl_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438trrl.values = true := by
  decide +kernel
theorem c1438trrr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438trrr.values = true := by
  decide +kernel
theorem c1438trr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200654) c1438trrl c1438trrr (by decide +kernel) c1438trrl_closed c1438trrr_closed
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c1438trl c1438trr (by decide +kernel) c1438trl_closed c1438trr_closed
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 1100181597
noncomputable def c1439tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf103f30fc00c4cf000c00f0c3c3cf0
noncomputable def c1439tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03370cd0f37ff10fc73f13fc400d
noncomputable def c1439tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1439tll c1439tlr
noncomputable def c1439trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cec038c0e0338c32ff34032c0c800e
noncomputable def c1439trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fccfcef3383cecf3bfce
noncomputable def c1439tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1439trl c1439trr
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1439t⟩
theorem c1439tll_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tll.values = true := by
  decide +kernel
theorem c1439tlr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tlr.values = true := by
  decide +kernel
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1439tll c1439tlr (by decide +kernel) c1439tll_closed c1439tlr_closed
theorem c1439trl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439trl.values = true := by
  decide +kernel
theorem c1439trr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439trr.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1439trl c1439trr (by decide +kernel) c1439trl_closed c1439trr_closed
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 1164181597
noncomputable def c1440tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x408600000140607ca0001dd686a030000775a000003d7553400000000000c0102180001cf1400014000774a1f7ca0001dd68
noncomputable def c1440tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x40000721d5a81f00775f2929a8001dd7cc5f7df00775f290000175531404000000775015010200000607607df00775f29
noncomputable def c1440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c1440tll c1440tlr
noncomputable def c1440tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x102001cf5d8e07df0001ca766a07c000729d8529a0073e05e00014f5d52938014a1cf5da567df7c000729d800101cf5d52281f2800006879a80c00001a1e0001400002838014a000007027ca6800001c0a031a000007027df2800006878a6a00001cc3e
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 147356032960258) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x73d73d75401cf0001c0000), (unpackWindows 14 3 6 0x29a81a81f81f7df7df14a69021800041a80c81f29f7ca005280408000140000), c1440t⟩
theorem c1440tll_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tll.values = true := by
  decide +kernel
theorem c1440tlr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tlr.values = true := by
  decide +kernel
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c1440tll c1440tlr (by decide +kernel) c1440tll_closed c1440tlr_closed
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tr.values = true := by
  decide +kernel
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 147356032960258) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 1228181597
noncomputable def c1441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383f30f3703230c80f100340fc00c0cf000c40cd
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1441t⟩
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  decide +kernel
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 1292197357
noncomputable def c1442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc0e033ccf2c0c8c323fc80f100c4331033003033c000c0f303cd
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1442t⟩
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  decide +kernel
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 2636197217
noncomputable def c1443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0c8c0e000c00d00c0cf003c43cd
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1443t⟩
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  decide +kernel
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 2764197217
noncomputable def c1444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc400d0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c1444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf333bcce000f032c03bfcdcf34fcd00c8c0e
noncomputable def c1444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1444tl c1444tr
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1444t⟩
theorem c1444tl_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tl.values = true := by
  decide +kernel
theorem c1444tr_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tr.values = true := by
  decide +kernel
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1444tl c1444tr (by decide +kernel) c1444tl_closed c1444tr_closed
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 2828197217
noncomputable def c1445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0c8c0e000c00d00c0cf003c43cd
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1445t⟩
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  decide +kernel
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 2956197217
noncomputable def c1446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0c8c0e000c00d00c0cf003c43cd
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1446t⟩
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  decide +kernel
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 3084197217
noncomputable def c1447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc400d0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c1447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf333bcce000f032c03bfcdcf34fcd00c8c0e
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1447t⟩
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tl.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tr.values = true := by
  decide +kernel
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 3148197217
noncomputable def c1448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0c8c0e000c00d00c0cf003c43cd
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1448t⟩
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  decide +kernel
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 3468197217
noncomputable def c1449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3400d0f340f100c0cf0f3c30f1
noncomputable def c1449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33fc33033c033ff370323038c33
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1449t⟩
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tl.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tr.values = true := by
  decide +kernel
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 3596197217
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc400d0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf333bcce00cf032c03bfcdcf34fcd00c8c0e
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 3660197217
noncomputable def c1451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0c8c0e00cc00d00c0cf003c43cd
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1451t⟩
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  decide +kernel
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 3724197217
noncomputable def c1452tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c403f1f0fc303f030fc000f1cc3c3c0f00c3c300f0000c000f0303c003f0
noncomputable def c1452tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff13ffc7cff1c3fc4cff10ffc4f3f1fcfc433f130fc7c3f1ccfc40ff1
noncomputable def c1452tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c1452tll c1452tlr
noncomputable def c1452trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00ef003b00f2300c800f2c003bc3cd000cb03cd0003403cd30f370032
noncomputable def c1452trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc033ff3ceccf38f3ce000ccf0cefc33830ce3033bc0cecc33833ce
noncomputable def c1452tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1452trl c1452trr
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1452t⟩
theorem c1452tll_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tll.values = true := by
  decide +kernel
theorem c1452tlr_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tlr.values = true := by
  decide +kernel
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c1452tll c1452tlr (by decide +kernel) c1452tll_closed c1452tlr_closed
theorem c1452trl_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452trl.values = true := by
  decide +kernel
theorem c1452trr_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452trr.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1452trl c1452trr (by decide +kernel) c1452trl_closed c1452trr_closed
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 3788197217
noncomputable def c1453t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc00cf000cc00f300fcc03cd300c800f1000c030f000034300e
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1453t⟩
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453t.values = true := by
  decide +kernel
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 5196197217
noncomputable def c1454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3038003003c3cd00c0cf003c7032
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1454t⟩
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  decide +kernel
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 5644197217
noncomputable def c1455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc43cd0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c1455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cff338003003f00e30380323f37fcdc0c8cce
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1455t⟩
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tl.values = true := by
  decide +kernel
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tr.values = true := by
  decide +kernel
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 5836197217
noncomputable def c1456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033f032303803303c40cd00c0c3033c03cd
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1456t⟩
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  decide +kernel
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 6284197217
noncomputable def c1457tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1457tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32cf34fcdff37ff10fc73f13fc43cd
noncomputable def c1457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1457tll c1457tlr
noncomputable def c1457trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce033b0ce333b00e03cb0f20038c0e
noncomputable def c1457trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c033cf38fceff3800f
noncomputable def c1457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1457trl c1457trr
noncomputable def c1457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1457tl c1457tr
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1457t⟩
theorem c1457tll_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tll.values = true := by
  decide +kernel
theorem c1457tlr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tlr.values = true := by
  decide +kernel
theorem c1457tl_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1457tll c1457tlr (by decide +kernel) c1457tll_closed c1457tlr_closed
theorem c1457trl_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457trl.values = true := by
  decide +kernel
theorem c1457trr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457trr.values = true := by
  decide +kernel
theorem c1457tr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1457trl c1457trr (by decide +kernel) c1457trl_closed c1457trr_closed
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1457tl c1457tr (by decide +kernel) c1457tl_closed c1457tr_closed
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 8972197357
noncomputable def c1458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf33c8ff230380f10f343cc00c0cf00cc7032
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1458t⟩
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  decide +kernel
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 10252197217
noncomputable def c1459tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281ad50001e702a8800079c0015003de700b5400079c0000000006000001d4f180000a001e68115400079c0
noncomputable def c1459tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x115400f3ac1ad6a03cea840029ef3aa12d5003ceb04b5a80f3aa1000003cd85405a80f3aa1aa2a03cea8515a80f3aa1
noncomputable def c1459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 43922049) c1459tll c1459tlr
noncomputable def c1459trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa880007baa4550000207ab54000081eaa200002078002800040e01500000e0aa88000038244200000e080029d4f40e
noncomputable def c1459trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x18001d53c05a80f744e2d50001e17915a800744e015003aa0faa8a800744e2d6a001d13ab5a800744e
noncomputable def c1459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 960434) c1459trl c1459trr
noncomputable def c1459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2977487076033) c1459tl c1459tr
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf73a9e03a80038000), (unpackWindows 12 3 5 0xad6a8ad4b5ad515016b5442b5422a82d5002a00028000), c1459t⟩
theorem c1459tll_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tll.values = true := by
  decide +kernel
theorem c1459tlr_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tlr.values = true := by
  decide +kernel
theorem c1459tl_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 43922049) c1459tll c1459tlr (by decide +kernel) c1459tll_closed c1459tlr_closed
theorem c1459trl_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459trl.values = true := by
  decide +kernel
theorem c1459trr_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459trr.values = true := by
  decide +kernel
theorem c1459tr_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 960434) c1459trl c1459trr (by decide +kernel) c1459trl_closed c1459trr_closed
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2977487076033) c1459tl c1459tr (by decide +kernel) c1459tl_closed c1459tr_closed
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 11660197217
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0e0c0c3cd00c0cf003c7032
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 11916197217
noncomputable def c1461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3c3b3f23038303ccc83cdc0c8ff000c0cf003c70f2
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1461t⟩
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  decide +kernel
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 12044197217
noncomputable def c1462tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810000e38ca0515400f99c00150755e700b5400f99c0ad5003e670115400079c0ad50001e70000280079a00000000060000029c71802d50001e702a8800079c0
noncomputable def c1462tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xad6a7ccea84b5400f3ac1aa2a7ccea84b5a9f33aa1456a7ccea86b5a80f3aa1000aabcea84b5a80f3aa1016a03cea86a8a80f3aa1456a03cea8405a9f33aa1
noncomputable def c1462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996885) c1462tll c1462tlr
noncomputable def c1462trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x150753a07aa880007caa4550000207ab54000081eaa2000020780001d4e382000a000103aa880000382ad5003ceb04054000038244200000e08002a9c740e
noncomputable def c1462trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3a9ccc006000754fad6a03e5138b5400ea85ead50001e19805a9d5744e2d6a03e513915a800744eaa2a001d138b5a800744ead6a001d13915a80f944e
noncomputable def c1462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723702950842) c1462trl c1462trr
noncomputable def c1462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1190780680897) c1462tl c1462tr
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3e4eab9d4e01d4a71c0038000), (unpackWindows 12 3 5 0xad6a8ad4b5ad515016b5442b5422a82d5002a00028000), c1462t⟩
theorem c1462tll_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462tll.values = true := by
  decide +kernel
theorem c1462tlr_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462tlr.values = true := by
  decide +kernel
theorem c1462tl_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996885) c1462tll c1462tlr (by decide +kernel) c1462tll_closed c1462tlr_closed
theorem c1462trl_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462trl.values = true := by
  decide +kernel
theorem c1462trr_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462trr.values = true := by
  decide +kernel
theorem c1462tr_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723702950842) c1462trl c1462trr (by decide +kernel) c1462trl_closed c1462trr_closed
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1190780680897) c1462tl c1462tr (by decide +kernel) c1462tl_closed c1462tr_closed
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 12300197217
noncomputable def c1463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f37cf10f340f100c0cf0f3c0cf1
noncomputable def c1463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ff33033c333c0c8c0ef038f33
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1463t⟩
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tl.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tr.values = true := by
  decide +kernel
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 12556197217
noncomputable def c1464tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281ad50001e702a8800079c0015003e6760b5400079c0000000006000001d4f180000a001e68115400079c0
noncomputable def c1464tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x115400f3ac1ad6a03cea840029f33aa12d5003ceb04b5a80f3aa1000003cd85405a80f3aa1aa2a03cea8515a80f3aa1
noncomputable def c1464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 43922049) c1464tll c1464tlr
noncomputable def c1464trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8b0007caa4550000207ab54000081eaa200002078002800040e01500000e0aa88000038244200000e080029d4f40e
noncomputable def c1464trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x18001d53cb540007866000003a9eceb5a800744eaa2a001d138b5a800744e456a001d13805a80f944e
noncomputable def c1464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22549539646) c1464trl c1464trr
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2977487076033) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf93a9e03a80038000), (unpackWindows 12 3 5 0xad6a8ad4b5ad515016b5442b5422a82d5002a00028000), c1464t⟩
theorem c1464tll_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tll.values = true := by
  decide +kernel
theorem c1464tlr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tlr.values = true := by
  decide +kernel
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 43922049) c1464tll c1464tlr (by decide +kernel) c1464tll_closed c1464tlr_closed
theorem c1464trl_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464trl.values = true := by
  decide +kernel
theorem c1464trr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464trr.values = true := by
  decide +kernel
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22549539646) c1464trl c1464trr (by decide +kernel) c1464trl_closed c1464trr_closed
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2977487076033) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 12684197217
noncomputable def c1465tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca06a8800079c02a2003e6762a8800f99d84550001e702b5400079c00000000060000029e7180000a001e680a8800079c0
noncomputable def c1465tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x45507cceb0515400f3ac1ad5003ceb040541f33ac1456a03cea86b5a80f3aa1000003cd854a8a80f3aa1aa2a03cea8405400f3ac1
noncomputable def c1465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63844993) c1465tll c1465tlr
noncomputable def c1465trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150753e079154000081ead50000207aa88000081e0000753ce08002800040e01500000e0aa88000038244200000e08002a9e740e
noncomputable def c1465trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x18001d53ea8a80f944e4550001e19800000ea7b3456a001d13ab5a800744e2a2003aacf8a8a800744eaa2a001d138a8a80f944e
noncomputable def c1465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1171183926442) c1465trl c1465trr
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2977518795457) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7c9d4f01d4a79c0038000), (unpackWindows 11 3 5 0x15ad515ad5152a2b5440a8856a8455002a00028000), c1465t⟩
theorem c1465tll_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465tll.values = true := by
  decide +kernel
theorem c1465tlr_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465tlr.values = true := by
  decide +kernel
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63844993) c1465tll c1465tlr (by decide +kernel) c1465tll_closed c1465tlr_closed
theorem c1465trl_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465trl.values = true := by
  decide +kernel
theorem c1465trr_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465trr.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1171183926442) c1465trl c1465trr (by decide +kernel) c1465trl_closed c1465trr_closed
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2977518795457) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 15436197217
noncomputable def c1466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300303ff3cdc0c8c0ec3c4c0d00c0cf003c43cd
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1466t⟩
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  decide +kernel
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 15564197217
noncomputable def c1467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c0d0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c1467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff333bccec00f032c03bfcdcf34fcd00c8c0e
noncomputable def c1467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1467tl c1467tr
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1467t⟩
theorem c1467tl_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tl.values = true := by
  decide +kernel
theorem c1467tr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tr.values = true := by
  decide +kernel
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1467tl c1467tr (by decide +kernel) c1467tl_closed c1467tr_closed
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 15628197217
noncomputable def c1468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c0ffc0c8c0e000cc0d0f340f100c0cf0c3c73cd
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1468t⟩
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  decide +kernel
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 16268197217
noncomputable def c1469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf34c0d0f340f100c0cf0f3c30f1
noncomputable def c1469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3303ff033ff370323038c33
noncomputable def c1469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1469tl c1469tr
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1469t⟩
theorem c1469tl_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tl.values = true := by
  decide +kernel
theorem c1469tr_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tr.values = true := by
  decide +kernel
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1469tl c1469tr (by decide +kernel) c1469tl_closed c1469tr_closed
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 16396197217
noncomputable def c1470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc0c8c0ec0ccc0d00c0cf003c43cd
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1470t⟩
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  decide +kernel
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 16460197217
noncomputable def c1471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd33c7cf130340f100c0cf0f3c30f1
noncomputable def c1471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fcc0e3f37fcdc0cbc0e
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1471t⟩
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tl.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tr.values = true := by
  decide +kernel
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 16652197217
noncomputable def c1472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xffc0c8c0e03c403033c03cd
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1472t⟩
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  decide +kernel
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 17996197217
noncomputable def c1473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc3c4cf1f3c7cf000c303033c00f1
noncomputable def c1473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00cc3f03fcc0e3f37fcdc0cbc0e
noncomputable def c1473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1473tl c1473tr
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1473t⟩
theorem c1473tl_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tl.values = true := by
  decide +kernel
theorem c1473tr_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tr.values = true := by
  decide +kernel
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1473tl c1473tr (by decide +kernel) c1473tl_closed c1473tr_closed
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 18636197217
noncomputable def c1474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf34ccdf3343cdf3c00f100c3c3033c30f1
noncomputable def c1474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0fcc3f03fcc33ff37032303bc33
noncomputable def c1474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1474tl c1474tr
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1474t⟩
theorem c1474tl_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tl.values = true := by
  decide +kernel
theorem c1474tr_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tr.values = true := by
  decide +kernel
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1474tl c1474tr (by decide +kernel) c1474tl_closed c1474tr_closed
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 23052197217
noncomputable def c1475tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a2003ceb640540000382856a03cea8400000f3615442a03cea86b5a80f3aa10000000ca06b5400079c0442c001e70000280079a0000000006000001d6f1808550001e7000002de3281
noncomputable def c1475tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b5a800744e0018001d73d10a800744e000003adec805400eb83e856a001d13ab54000081e442c00020780029d6f40e85a00000e08002800040e85500002078a880007b2e
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2922725245826) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ade03ac0038000), (unpackWindows 10 3 5 0x110b56b5856a8854a8856a8855002a00028000), c1475t⟩
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tl.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tr.values = true := by
  decide +kernel
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2922725245826) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 24716197217
noncomputable def c1476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff303b0f2cfc8f0ec0c80f10f34cf000c03303fc3332
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1476t⟩
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  decide +kernel
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 24844197217
noncomputable def c1477tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281ad50001e70110c00079c0015075de700b5400079c0000000006000002dc7180000a001e68215400079c0
noncomputable def c1477tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x540000382ad6a03cea84002aef3aa1aa2003ceb84b5a80f3aa1000003cd85405a80f3aa1442a03cea8615a80f3aa1
noncomputable def c1477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59650689) c1477tll c1477tlr
noncomputable def c1477trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2a880007c2ead50000207910c000081e015075ba078002adc740e86200000e080001d6e382000a000103a154000081e
noncomputable def c1477trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x18001d73cb5400eb85e000003adcceb5a800744e442a001d138b5a800744e856a001d13805a9d7744e
noncomputable def c1477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723702954938) c1477trl c1477trr
noncomputable def c1477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2922725245826) c1477tl c1477tr
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xebb9d6e01d6b71c0038000), (unpackWindows 13 3 5 0x2218ad6b0ad4b5aa215016b5442b5442a82d5002a00028000), c1477t⟩
theorem c1477tll_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tll.values = true := by
  decide +kernel
theorem c1477tlr_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tlr.values = true := by
  decide +kernel
theorem c1477tl_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59650689) c1477tll c1477tlr (by decide +kernel) c1477tll_closed c1477tlr_closed
theorem c1477trl_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477trl.values = true := by
  decide +kernel
theorem c1477trr_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477trr.values = true := by
  decide +kernel
theorem c1477tr_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723702954938) c1477trl c1477trr (by decide +kernel) c1477trl_closed c1477trr_closed
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2922725245826) c1477tl c1477tr (by decide +kernel) c1477tl_closed c1477tr_closed
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 25356197217
noncomputable def c1478tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a2c03ceb840540000382b56a03cea8400000f3615ad6a03cea8516a80f3aa10000000ca06d5400079c045b0001e70000280079a0000000006000001d6f180ad50001e7000002de3281
noncomputable def c1478tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xeb7b30018001d73ed5a800744e015003aecfab5a800744e45aa001d13ad54000081e45b000020780029d6f40eb6200000e08002800040ead500002078a8b0007c2e
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2922725245826) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ade03ac0038000), (unpackWindows 10 3 5 0x116c151645ab6ad6b5adaa8ad5002a00028000), c1478t⟩
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478tl.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478tr.values = true := by
  decide +kernel
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2922725245826) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 25484197217
noncomputable def c1479tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2a880000382442c03ceb840540000382b56a03cea8400000f3615ad6a03cea8616a80f3aa10000000ca06d5400079c085b0001e70000280079a0000000006000002de7180ad50001e7000003ce3281
noncomputable def c1479tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3adecc00600075cfb56a001d138a8800ebb3ead6a001d13a16a800744e015075be07ad54000081e85b00002078002ade740e000075bce08002800040ead50000207910b0007c2e
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3128883676034) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1d6f01d6b79c0038000), (unpackWindows 11 3 5 0x10b6110b42d5b56b5ad4a885aa8ad5002a00028000), c1479t⟩
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tl.values = true := by
  decide +kernel
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tr.values = true := by
  decide +kernel
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3128883676034) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 12213217
noncomputable def c1480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0ecccb0f2cfc80f10f34cf000c03303fc3032
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1480t⟩
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  decide +kernel
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 1292221297
noncomputable def c1481t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03cf300c833f20c0380f31003c400cc000c030f003f3003cd
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1481t⟩
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481t.values = true := by
  decide +kernel
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 76221397
noncomputable def c1482tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x339c80f7ca9553203df2a699c80f7ca9000179b76840001ef0281000003de0576aa00f7ca9ce54001ef415450007bd0a654001ef400028007ba8000000006000001ef371400107bcdae00000003281
noncomputable def c1482tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xce72001d5780005e6e4035532001d5781b500f7a4edaa8001d57a99c800755e00367bcd4da9950000a1ece540002878002800050ea2a80000e0b2aa00003825514000287800280f79c2
noncomputable def c1482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1482tl c1482tr
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ee7bcc0038000), (unpackWindows 11 3 5 0x6f39cd3395533b5501b5672aa654aa280028000), c1482t⟩
theorem c1482tl_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tl.values = true := by
  decide +kernel
theorem c1482tr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tr.values = true := by
  decide +kernel
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1482tl c1482tr (by decide +kernel) c1482tl_closed c1482tr_closed
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 140221397
noncomputable def c1483tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xce7203df2a40041ef36b96d3203df2a400000f7815436803df2a699c80f7ca90000000ca069950007bd0ce54001ef400028007ba8000000006000001ef37146d14001ef400001ef0281
noncomputable def c1483tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x339c800755e000179b900db4c800755e021a03de9390da000755ea672001d57a9950000a1ece540002878002800050ea2a80000e0b2aa00003826d14000287800280f79c2
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ee7bcc0038000), (unpackWindows 11 3 5 0x19ce699cb69943680437395532a6d1400200028000), c1483t⟩
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tl.values = true := by
  decide +kernel
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tr.values = true := by
  decide +kernel
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 204221397
noncomputable def c1484tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1540000e0a99c80f7ca9ce7203df2a554a00f7ca9000136eca0400000f7815a53203df2a40000003281a654001ef433950007bd0000a001eea0000000018000007bcdc500005e6dda0a514001ef400001ef0281
noncomputable def c1484tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5e6e403ce72001d578002de6d56ea532001d578aaa00f7a4e5528001d57a99c800755e00107bcdaeb3950000a1e01547bce8da9450000a1ecaa80000e08002800050ea654000287800280f79c2
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2794413097858) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf73de779b40038000), (unpackWindows 11 3 5 0x19ce699cd29955285553395532aa51402a80028000), c1484t⟩
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tl.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tr.values = true := by
  decide +kernel
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2794413097858) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 396221397
noncomputable def c1485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0e3c3b3f2c3c8cf23fcb03203c43cd0f3003033c0ff00cc7332
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1485t⟩
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  decide +kernel
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 460221397
noncomputable def c1486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c833103c43cd03303cc00c0cf03fc0031
noncomputable def c1486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033fc8c0e3c38cf2ccc8f32c3cb3f2
noncomputable def c1486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1486tl c1486tr
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1486t⟩
theorem c1486tl_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tl.values = true := by
  decide +kernel
theorem c1486tr_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tr.values = true := by
  decide +kernel
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1486tl c1486tr (by decide +kernel) c1486tl_closed c1486tr_closed
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 524221397
noncomputable def c1487tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x554ddbbd00000000ca069955e6dbd0ce54001ef40b955e6dbd0ce5579b6f429450007bd02e54001ef400001ef3714000000006000003907180000a001eea29950007bd0
noncomputable def c1487tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x299ccdb7ca9ce7336df2a694ccdb7ca9ce7203df2a405ccdb7ca92e7336df2a694c80f7ca92e7203df2a554a00f7ca900007bc0a0400000f7815017203df2a699c80f7ca9
noncomputable def c1487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34484865) c1487tll c1487tlr
noncomputable def c1487trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x33951ef3a36caa87bcdae80554dc8a1ea654000287b3950000a1e2aa979bb688002800050e000ae41d43b2aa000038201540000e0a8aa000038200013720e0a9450000a1e
noncomputable def c1487trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2e5579ba9b80005e6e403a67379b557b39cde6d55e0173376d57a99c800755ece72001d57a94c800755ecaa803de93954a000755e2e72001d578b9cde6d55e
noncomputable def c1487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672102850) c1487trl c1487trr
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733445289) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4ddb01ee7bcef375e6d9b90e41c0038000), (unpackWindows 14 3 5 0x339cd3392e734a6405caa94caa99caa995172aa51402a80028000), c1487t⟩
theorem c1487tll_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tll.values = true := by
  decide +kernel
theorem c1487tlr_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tlr.values = true := by
  decide +kernel
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34484865) c1487tll c1487tlr (by decide +kernel) c1487tll_closed c1487tlr_closed
theorem c1487trl_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487trl.values = true := by
  decide +kernel
theorem c1487trr_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487trr.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672102850) c1487trl c1487trr (by decide +kernel) c1487trl_closed c1487trr_closed
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733445289) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 588221397
noncomputable def c1488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80f10f343cc00c0cf03fc0331
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf0e000cff2c3c8cf2cfc8c0e
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1488t⟩
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tl.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 716221397
noncomputable def c1489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038333c0c8cf23fc833103c4ff000c0cf00f303cd
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1489t⟩
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  decide +kernel
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1490M : Machine 4 := unpackMachine4 780221397
noncomputable def c1490tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xce7203df2a40049ef36b96d3203df2a400000f78154b6803df2a699c80f7ca90000000ca069950007bd0ce54001ef400028007ba8000000006000001ef37146d14001ef400001ef0281
noncomputable def c1490tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x339c800755e000179b920db4c800755e025a03de9392da000755ea672001d57a9950000a1ece540002878002800050ea2a80000e0b2aa00003826d14000287800280f79c2
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ee7bcc0038000), (unpackWindows 11 3 5 0x19ce699cb6994b6804b7395532a6d1400240028000), c1490t⟩
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tl.values = true := by
  decide +kernel
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tr.values = true := by
  decide +kernel
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 844221397
noncomputable def c1491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0ccf03233c8ff20cc40f100c0cf00f303cd
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1491t⟩
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  decide +kernel
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 1036221397
noncomputable def c1492tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca069950007bd0ce54001ef400555e6dbe8000a001eea29450007bd0000000006000004dc918000007bcdc50b950007bd0
noncomputable def c1492tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2cdb7ca92e7203df2a699c80f7ca9ce7203df2a405c80f7ca900007bc0a0400000f7815552803df2a694c80f7ca9
noncomputable def c1492tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59912833) c1492tll c1492tlr
noncomputable def c1492trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb951ef3a36a654000287b3950000a1e015579bb498002cdc950ea2a80000e0b2aa0000382000a000143a9450000a1e
noncomputable def c1492trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5e6e483a672001d57b39c800755e017379b557a94c800755e000a03de70b2aa00f7a4e5528001d578b9c800755e
noncomputable def c1492tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733666555578) c1492trl c1492trr
noncomputable def c1492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1492tl c1492tr
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3dcf79de6ebcdb37240038000), (unpackWindows 14 3 5 0x339cd3392e734a6405caa94caa99caa995172aa51402a80028000), c1492t⟩
theorem c1492tll_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tll.values = true := by
  decide +kernel
theorem c1492tlr_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tlr.values = true := by
  decide +kernel
theorem c1492tl_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59912833) c1492tll c1492tlr (by decide +kernel) c1492tll_closed c1492tlr_closed
theorem c1492trl_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492trl.values = true := by
  decide +kernel
theorem c1492trr_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492trr.values = true := by
  decide +kernel
theorem c1492tr_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733666555578) c1492trl c1492trr (by decide +kernel) c1492trl_closed c1492trr_closed
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1492tl c1492tr (by decide +kernel) c1492tl_closed c1492tr_closed
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 1100221397
noncomputable def c1493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccc0e3c3b3f2c3c8cf23fcb03203c43cd0f3003033c0ff00cc7332
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1493t⟩
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  decide +kernel
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 1164221397
noncomputable def c1494tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca0400024e3281ce54001ef40aaa5e6dbe8caa979b6fa29450007bd05654001ef400001ef3714000000006000003927180000a001eea29950007bd0
noncomputable def c1494tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15954db7cd1a65536df34699c80f7ca9ce7203df2a40554db7cd1cab203df2a694c80f7ca9000003de05554a00f7ca92ab203df2a559c80f7ca9
noncomputable def c1494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32440961) c1494tll c1494tlr
noncomputable def c1494trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x554dc9a1e2aa979bb49a9450000a1ea654000287b3950000a1e00013724e08002800050e01540000e0a8aa0000382caa80000e08002b92750e
noncomputable def c1494trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32acde6d55e000179b920e99c800755ece72001d578aacde6d55e5528001d57a94c800755e55347bcdae800280f79c2caa803de93959c800755e
noncomputable def c1494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483138349622) c1494trl c1494trr
noncomputable def c1494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3544771689681) c1494tl c1494tr
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1ee7bcef375e6d9b92e49c0038000), (unpackWindows 16 3 5 0xce734ce559cd299cab2556554a65542aa99caa9952b2aa51402a80028000), c1494t⟩
theorem c1494tll_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494tll.values = true := by
  decide +kernel
theorem c1494tlr_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494tlr.values = true := by
  decide +kernel
theorem c1494tl_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32440961) c1494tll c1494tlr (by decide +kernel) c1494tll_closed c1494tlr_closed
theorem c1494trl_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494trl.values = true := by
  decide +kernel
theorem c1494trr_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494trr.values = true := by
  decide +kernel
theorem c1494tr_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483138349622) c1494trl c1494trr (by decide +kernel) c1494trl_closed c1494trr_closed
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3544771689681) c1494tl c1494tr (by decide +kernel) c1494tl_closed c1494tr_closed
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 1228221397
noncomputable def c1495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333203c43cdc0c83cc00c0cf03fc0331
noncomputable def c1495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303ccc0e33cb3f23fc8f0e
noncomputable def c1495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1495tl c1495tr
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1495t⟩
theorem c1495tl_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tl.values = true := by
  decide +kernel
theorem c1495tr_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tr.values = true := by
  decide +kernel
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1495tl c1495tr (by decide +kernel) c1495tl_closed c1495tr_closed
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 1292221497
noncomputable def c1496tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3f0001d3b3ea50007dd85754001f763bd50007dd8000a001f6a309f8007da80000000060309c000018000007dd5e51efc00fb9c0
noncomputable def c1496tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1fb833f855de80fbea9ef7a03efaa5f848003fe103f07dc1895ff500fbea90000000ca040001f70281000003ee057eae80fbea9
noncomputable def c1496tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128697340) c1496tll c1496tlr
noncomputable def c1496trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xef540002c7b09f800050efa940002c795d50000b1e52ac0000e0baab00003827e1203ee1f405500003824fd40000e08002800050e
noncomputable def c1496trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x780fbc57ef7a001d5b9f848000c1f03de7dc315feae800756e000a03eeb09eff80fb54e7fd4001d5b95de800756e
noncomputable def c1496tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68618226354) c1496trl c1496trr
noncomputable def c1496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66470756321) c1496tl c1496tr
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1f67dc00038000), (unpackWindows 15 3 5 0xf7ff09ff7bd577bf5740fc01ef001effabbd52baafa94fc240028000), c1496t⟩
theorem c1496tll_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tll.values = true := by
  decide +kernel
theorem c1496tlr_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tlr.values = true := by
  decide +kernel
theorem c1496tl_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128697340) c1496tll c1496tlr (by decide +kernel) c1496tll_closed c1496tlr_closed
theorem c1496trl_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496trl.values = true := by
  decide +kernel
theorem c1496trr_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496trr.values = true := by
  decide +kernel
theorem c1496tr_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68618226354) c1496trl c1496trr (by decide +kernel) c1496trl_closed c1496trr_closed
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66470756321) c1496tl c1496tr (by decide +kernel) c1496tl_closed c1496tr_closed
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 14092221497
noncomputable def c1497tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfbe9939e8000a001f2a00fb80074e403ee3d327a0000335579400000000602e9b800018000007cd5e500004f55794
noncomputable def c1497tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a6698f400000f981503ee01e98940004f4c28103ef39ce7a000000032810000cd30a040001f30281
noncomputable def c1497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67564419560) c1497tll c1497tlr
noncomputable def c1497trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa0001438007ce73d5d01540000e08007e993d5d000139e98f5f748003d5d001e3d33574007b273d5d
noncomputable def c1497trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f39eaf5c007e99abd7001ec9eaf5df748000b9f000ac9eaac8002ce7aab2000a03e6b0800780f9bd7
noncomputable def c1497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 781822642) c1497trl c1497trr
noncomputable def c1497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52930109) c1497tl c1497tr
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9cf4c9eb4cd007a01f339cd939e9931e98001c0018000), (unpackWindows 5 3 5 0x1f7001efba40028000), c1497t⟩
theorem c1497tll_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497tll.values = true := by
  decide +kernel
theorem c1497tlr_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497tlr.values = true := by
  decide +kernel
theorem c1497tl_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67564419560) c1497tll c1497tlr (by decide +kernel) c1497tll_closed c1497tlr_closed
theorem c1497trl_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497trl.values = true := by
  decide +kernel
theorem c1497trr_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497trr.values = true := by
  decide +kernel
theorem c1497tr_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 781822642) c1497trl c1497trr (by decide +kernel) c1497trl_closed c1497trr_closed
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52930109) c1497tl c1497tr (by decide +kernel) c1497tl_closed c1497tr_closed
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 76221597
noncomputable def c1498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383c3c0c8cf23fc833103c40fc00c0cf00ff03cd
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1498t⟩
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  decide +kernel
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 140221597
noncomputable def c1499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383c3c0c8cf23fc80f103343fc00c0cf00cc43cd
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1499t⟩
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  decide +kernel
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 204221597
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3400323cfc403f10cfc7f3f103cc430f003ff0c0f0000c000f0f03c000f1
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f380fc3fc33830ce3c33803ce0c038c00ef00383ff2300c833f20003800ce
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 396221597
noncomputable def c1501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3433103c4ff000c033033c03fc
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0e3c3b3f2cccb0f233c8ff2
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1501t⟩
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tl.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 460221597
noncomputable def c1502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0f0f03233c8ff20cc40f100c0cf00ff03cd
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1502t⟩
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  decide +kernel
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 524221597
noncomputable def c1503tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca069950007bd0ce54001ef400554dfbbd0000a001eea19450007bd0000000006000003d0718000007bcde50b950007bd0
noncomputable def c1503tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1540000e0a99c80f7ca9ce7203df2a4002bf77ca9017203df2a594c80f7ca900007bc0a0400000f7815a32803df2a4b9c80f7ca9
noncomputable def c1503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34484865) c1503tll c1503tlr
noncomputable def c1503trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcaa87bcd8fb3950000a1e015537a2878aaa5e6fda2000af41d4399450000a1ecaa80000e080004de8382000a000143a9950000a1e
noncomputable def c1503trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5e6f403ce72001d57805ccdfb55e2e5579be9b8b9c800755e551803de93a8ca000755e6532001d57a99c800755e
noncomputable def c1503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672102850) c1503trl c1503trr
noncomputable def c1503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2794413097858) c1503tl c1503tr
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9bf603dcf79de6f9bd0f41c0038000), (unpackWindows 15 3 5 0x19ce699c9739653202e68ca655455199caa995172a651402a80028000), c1503t⟩
theorem c1503tll_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tll.values = true := by
  decide +kernel
theorem c1503tlr_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tlr.values = true := by
  decide +kernel
theorem c1503tl_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34484865) c1503tll c1503tlr (by decide +kernel) c1503tll_closed c1503tlr_closed
theorem c1503trl_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503trl.values = true := by
  decide +kernel
theorem c1503trr_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503trr.values = true := by
  decide +kernel
theorem c1503tr_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672102850) c1503trl c1503trr (by decide +kernel) c1503trl_closed c1503trr_closed
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2794413097858) c1503tl c1503tr (by decide +kernel) c1503tl_closed c1503tr_closed
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 588221597
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333203c43cdc0c83fc00c0cf03fc0331
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0030c0cc0e33cb3f23fc8f0e
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 780221597
noncomputable def c1505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f3433103c430d03f03fc00c0cf03fc0031
noncomputable def c1505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e0fcf3f23fc8c0e3ccb0f2c0c8c32ccc8cf2
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1505t⟩
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tl.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tr.values = true := by
  decide +kernel
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 844221597
noncomputable def c1506tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xce7203df2a40550000382653203df2a400000f78154b2803df2a699c80f7ca90000000ca069950007bd0ce54001ef400028007ba8000000006000001ef37946514001ef400001ef0281
noncomputable def c1506tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x339c800755e000179bd20d94c800755e025803de9392ca000755ea672001d57b3950000a1e00127bcd8f99450000a1ecaa80000e08002800050ea654000287800280f79c2
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2794413097858) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ee7bcc0038000), (unpackWindows 11 3 5 0x19ce699cb2994b2804b3395532a651400240028000), c1506t⟩
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506tl.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506tr.values = true := by
  decide +kernel
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2794413097858) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 1036221597
noncomputable def c1507tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1540000e0a99c80f7ca9ce7203df2a74ca00f7ca900007bc0a0400000f7815653203df2a40000003281a654001ef433950007bd0000a001eea00000000180000137a46000001ef37946514001ef400003d23281
noncomputable def c1507tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5e6f483a672001d57b39c800755ed328001d57800280f79c2569803de93994c800755e015579bf49a9950000a1ece540002878002cde950ecaa80000e08002800050e65140002878aad1ef363e
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2794413097858) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7b9ef3bcdf37a40038000), (unpackWindows 12 3 5 0x2ab59ce699cb299d328ad33395532a651402a80028000), c1507t⟩
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507tl.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507tr.values = true := by
  decide +kernel
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2794413097858) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 1100221597
noncomputable def c1508tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550000382a67203df2a739c80f7ca9d32803df2a40001ef0281000003de05594c80f7ca90000000ca069950007bd0ce54001ef400028007ba8000000006000001ef37946514001ef400004de9281
noncomputable def c1508tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xce72001d5780005e6f4836532001d578ba600f7a4ed328001d57a99c800755e01747bcd8fb3950000a1e000b79bf4999450000a1ecaa80000e08002800050ea654000287800280f79c2
noncomputable def c1508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2794413097858) c1508tl c1508tr
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf73de779bc0038000), (unpackWindows 11 3 5 0x2eb39cd3396533a650ba6672aa654ca280028000), c1508t⟩
theorem c1508tl_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tl.values = true := by
  decide +kernel
theorem c1508tr_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tr.values = true := by
  decide +kernel
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2794413097858) c1508tl c1508tr (by decide +kernel) c1508tl_closed c1508tr_closed
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 1164221597
noncomputable def c1509tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca069950007bd0ce54001ef400028007ba8000000006000003d2718000007bcde519450007bd0
noncomputable def c1509tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa2a80000e0b39c80f7ca901540000e0994c80f7ca900007bc0a0400000f7815d32803df2a699c80f7ca9
noncomputable def c1509tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38679169) c1509tll c1509tlr
noncomputable def c1509tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x179bd20e99c800755ece72001d57b4ca000755e000a03de70a9a600f7a4e6532001d578aaa5e6fd26ce5400028780554de9a1e651400028780004de9382000a0001438002bd2750ea654000287954d1ef363e
noncomputable def c1509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3481607865218) c1509tl c1509tr
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3dcf79de6f9bd2f49c0038000), (unpackWindows 13 3 5 0x2a9ace734ce594ce9942aa94d33395532a651402a80028000), c1509t⟩
theorem c1509tll_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tll.values = true := by
  decide +kernel
theorem c1509tlr_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tlr.values = true := by
  decide +kernel
theorem c1509tl_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38679169) c1509tll c1509tlr (by decide +kernel) c1509tll_closed c1509tlr_closed
theorem c1509tr_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tr.values = true := by
  decide +kernel
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3481607865218) c1509tl c1509tr (by decide +kernel) c1509tl_closed c1509tr_closed
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 1228221597
noncomputable def c1510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0fcf03233c8ff20cc40f100c0cf00ff03cd
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1510t⟩
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  decide +kernel
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 12229217
noncomputable def c1511tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x328174d0001e2e273400078b8015078b62e10e400078b8000000006000004547180000a001e280b3400078b8
noncomputable def c1511tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb16c6685d3980f19a19ce603c66850e980f19a1000003c545668700f19a1016603c6684b3980f19a1
noncomputable def c1511tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42873473) c1511tll c1511tlr
noncomputable def c1511trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9cd00001c790e4000071e74d00001c78002800040e721c0000e0a6870000382000078a8e08002c54740e
noncomputable def c1511trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16678b5119d3980074469ce6001d1190e980074462a1c03c5aa8b3400f17369a1c001d118b398007446
noncomputable def c1511tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22580209438) c1511trl c1511trr
noncomputable def c1511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579202) c1511tl c1511tr
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x789e2d3c55151c0038000), (unpackWindows 13 3 5 0x4e7374e659cd0e980b39a1d39a1d341668439002a00028000), c1511t⟩
theorem c1511tll_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tll.values = true := by
  decide +kernel
theorem c1511tlr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tlr.values = true := by
  decide +kernel
theorem c1511tl_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42873473) c1511tll c1511tlr (by decide +kernel) c1511tll_closed c1511tlr_closed
theorem c1511trl_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511trl.values = true := by
  decide +kernel
theorem c1511trr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511trr.values = true := by
  decide +kernel
theorem c1511tr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22580209438) c1511trl c1511trr (by decide +kernel) c1511trl_closed c1511trr_closed
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579202) c1511tl c1511tr (by decide +kernel) c1511tl_closed c1511tr_closed
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 76237217
noncomputable def c1512tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c403f1f0fc303f030fc000f1cc3c3c0f00c3c300f0000c000f0303c003f0
noncomputable def c1512tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc7fff10ffc4cff1f3fc73ff103fc4f3f1fcfc433f130fc7c3f1ccfc70ff1
noncomputable def c1512tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c1512tll c1512tlr
noncomputable def c1512trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33b30ce3033bc00e0c03bc0cec003b0032300cbc3cdc0f34c3cd000c8c00e
noncomputable def c1512trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff03ffc0c3f0333c0fcf03cfc0ff3ce03c0f33cefc33833ce3cf3b0f03
noncomputable def c1512tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c1512trl c1512trr
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1512t⟩
theorem c1512tll_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512tll.values = true := by
  decide +kernel
theorem c1512tlr_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512tlr.values = true := by
  decide +kernel
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c1512tll c1512tlr (by decide +kernel) c1512tll_closed c1512tlr_closed
theorem c1512trl_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512trl.values = true := by
  decide +kernel
theorem c1512trr_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512trr.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c1512trl c1512trr (by decide +kernel) c1512trl_closed c1512trr_closed
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 140237217
noncomputable def c1513tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f100fc433f13cfc430f0000c0c0f0f03c000f1
noncomputable def c1513tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf030c338f0cefc33bc00ec00c8c03230038300e
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1513t⟩
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513tl.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513tr.values = true := by
  decide +kernel
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 204237217
noncomputable def c1514tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xad6a03ceaa40550000382542a03ceaa400000f36152aa003ceaa615a80f3aa90000000ca0615500079c0ad54001e70000280079a8000000006000001e6fba05414001e7000004df7281
noncomputable def c1514tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x29e6f55e000079b100e15a800754e2aa0001d53950a800754ead6a001d53ab55000081e001003cdec9505000081eaaa00000e08002800050e8554000207805500f383e
noncomputable def c1514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244120413058) c1514tl c1514tr
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e679bc0038000), (unpackWindows 10 3 5 0x2b5ac2b5542a5542b5542aa541402a80028000), c1514t⟩
theorem c1514tl_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tl.values = true := by
  decide +kernel
theorem c1514tr_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tr.values = true := by
  decide +kernel
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244120413058) c1514tl c1514tr (by decide +kernel) c1514tl_closed c1514tr_closed
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 2828237217
noncomputable def c1515t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c30033c300e0000c0f030003403cd000c030f0003c4c032
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1515t⟩
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515t.values = true := by
  decide +kernel
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 7948237217
noncomputable def c1516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f20f37032ccc8ff000c033033c00f1
noncomputable def c1516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033c0c33038f0e0c0c3c3
noncomputable def c1516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1516tl c1516tr
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1516t⟩
theorem c1516tl_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tl.values = true := by
  decide +kernel
theorem c1516tr_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tr.values = true := by
  decide +kernel
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1516tl c1516tr (by decide +kernel) c1516tl_closed c1516tr_closed
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 10508237217
noncomputable def c1517tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcde4a06ea90007ac8015403f6b2000000032812dd4001eb215750007ac8000000006000001d9bca0000a001eaa2f750007ac8
noncomputable def c1517tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7500f5bc9000a7ed6ea4b7500f5bc955d403d6f2557b80f5ba9016e03d6ea6eab80f5ba92dee03d6ea6f7b80f5ba9
noncomputable def c1517tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1005333) c1517tll c1517tlr
noncomputable def c1517trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2eab8007556baa40002478aa90007eb2001003b3709575000091ebaa40000e095290000382000a000143af75000091e
noncomputable def c1517trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8800076572dd4001e5d80001eae403001003d60ec0029d9b56655ee001d55af7b8007556016e03f555805500ec96e
noncomputable def c1517tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789066052950) c1517trl c1517trr
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7e9d9b01ea03b00038000), (unpackWindows 13 3 5 0x5ef755ee5bdeeab80b7baa57ba957516ea015400200028000), c1517t⟩
theorem c1517tll_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tll.values = true := by
  decide +kernel
theorem c1517tlr_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tlr.values = true := by
  decide +kernel
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1005333) c1517tll c1517tlr (by decide +kernel) c1517tll_closed c1517tlr_closed
theorem c1517trl_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517trl.values = true := by
  decide +kernel
theorem c1517trr_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517trr.values = true := by
  decide +kernel
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789066052950) c1517trl c1517trr (by decide +kernel) c1517trl_closed c1517trr_closed
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 16908237217
noncomputable def c1518t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0c0380f0300f0c03cd000c030f0003c4c032
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1518t⟩
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518t.values = true := by
  decide +kernel
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 20748237217
noncomputable def c1519tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc403f1c0fc400f130fc3c3f0c03c403f00c3c330f0303c00030003c300f0f03c303f0
noncomputable def c1519tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3cd00f3703cd3ffc43ff1cffc7fff133fc40ff1c3fc4f3f10cfc733f1fcfc7cff1
noncomputable def c1519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c1519tll c1519tlr
noncomputable def c1519trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333cefc33833cecc33bc0ce0c338f0ce0c038c00ef0038c032000cb0032c0038c0ce
noncomputable def c1519trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300fff0f0c00ffc0f0fff0300f0cc3c3cfc0fcf030fc0f0f03fcf380f0333c0cff03
noncomputable def c1519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c1519trl c1519trr
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1519t⟩
theorem c1519tll_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tll.values = true := by
  decide +kernel
theorem c1519tlr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tlr.values = true := by
  decide +kernel
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c1519tll c1519tlr (by decide +kernel) c1519tll_closed c1519tlr_closed
theorem c1519trl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519trl.values = true := by
  decide +kernel
theorem c1519trr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519trr.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c1519trl c1519trr (by decide +kernel) c1519trl_closed c1519trr_closed
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 23308237217
noncomputable def c1520tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ea900003822aa403d6fc4055000038295ee03d6ea400000f571554ae03d6ea6f7b80f5ba90000000ca06f750007ac854b8001eb200028007aa8000000006000001dbbca095d4001eb200003779281
noncomputable def c1520tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1003d60ec08800076d7015403b65baf7b8007556000a76ed5980001eae40354ae001d558aa90007e36001003b770af75000091e000a000143a575000091e54b8000247a57b8007556
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2596576166786) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1dbb01ea03b40038000), (unpackWindows 11 3 5 0xa972f7bcaf754ae554af754aea015400200028000), c1520t⟩
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tl.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tr.values = true := by
  decide +kernel
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2596576166786) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 396237217
noncomputable def c1521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38303c3cb3f230383cdc0c8ff000c0cf003c7332
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1521t⟩
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  decide +kernel
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 460237237
noncomputable def c1522tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x37bd80f9da96ab603e76a55bd80f9da9000003e6054000000328100019820a05cd500f9da9ded4001f361aa50007cd856d4001f3600028007ca800000000600000661d71403a803e67000071f30a74
noncomputable def c1522tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdef6001d5980001f304036ab6001d5980e680f954e7354001d5995bd8007566ded40002c79aa50000b1e56d40002c7b6ab000038201540000e094ab0000382000a00014380029f30ea2
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1911764689) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1f27cc00038000), (unpackWindows 11 3 5 0x1bded5bdb55b001c07377b52b6a7354d5280028000), c1522t⟩
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522tl.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522tr.values = true := by
  decide +kernel
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1911764689) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 460237257
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03c400d0c340cc00c0cf03fc0031
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033038f0e000f0f230cb3323ccb3f2
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 460237277
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1540000e0b39c80f7ca9000179ddae554c80f7ca9000003de055aaa00f7ca9a67203df2a40000003281ce54001ef400071ef3bd05514001ef4000000001800001786dc500028007ba8a654001ef400005e08281
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ef0403001a7bcd5780071ef0a6ea672001d579aaa000755e5532001d57b39c800755e03a803de70b3950000a1e000a7bc36895450000a1ecaa80000e08002800050ea65400028780d500f7a4e
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2794413097858) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf73de67bc00038000), (unpackWindows 12 3 5 0xce734ce554cb554001c0037395532a551406a80028000), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2794413097858) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 460237337
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3403103c4ff000c033033c00cc
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0e3c3b0f230cb3323ccb3f2
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 460237357
noncomputable def c1526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c833103c43cd03303cc00c0cf03fc0031
noncomputable def c1526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033fc8c0e3c38cf2ccc8f32c3cb3f2
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1526t⟩
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tl.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tr.values = true := by
  decide +kernel
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 460237377
noncomputable def c1527tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810000e38ca04055436dbd0a654001ef433950007bd0caa87bcef415450007bd02e54001ef400005e1b714000000006000006dc7180000a001eea15950007bd0
noncomputable def c1527tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2e5579df3455955e77cd1a67203df2a739c80f7ca9000bb6df2a554c80f7ca92e7203df2a405c80f7ca9000003de0572aa00f7ca9cab203df2a559c80f7ca9
noncomputable def c1527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98599553) c1527tll c1527tlr
noncomputable def c1527trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x29ef0da22e55786e8db3950000a1e5514000287a9950000a1e01550dba878000436e382000a000143a8aa0000382ce5579df3440550000382caa80000e08002edc750e
noncomputable def c1527trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcaa87bc29b80001ef0403ce72001d57805cc36d55ecab27bcd578b9c800755e5672001d57b2aa000755e552803de70959500f7a4e5532001d57a99c800755e
noncomputable def c1527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732927473338) c1527trl c1527trr
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2857594485969) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5e1b01ee7bccf78436e86dbb71c0038000), (unpackWindows 16 3 5 0xce734ce559c97395533956405ce554ce554ca9595172a551402a80028000), c1527t⟩
theorem c1527tll_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tll.values = true := by
  decide +kernel
theorem c1527tlr_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tlr.values = true := by
  decide +kernel
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98599553) c1527tll c1527tlr (by decide +kernel) c1527tll_closed c1527tlr_closed
theorem c1527trl_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527trl.values = true := by
  decide +kernel
theorem c1527trr_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527trr.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732927473338) c1527trl c1527trr (by decide +kernel) c1527trl_closed c1527trr_closed
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2857594485969) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 460237397
noncomputable def c1528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0e3c3b0f2ccc8f32cfcb03203c43cd033003033c0ff000c4c32
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1528t⟩
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  decide +kernel
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 460237477
noncomputable def c1529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0e3c3b0f2ccc8f32cfcb03203c43cd03f003033c0ff000c4c32
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1529t⟩
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  decide +kernel
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 460237537
noncomputable def c1530tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca069950007bd0ce54001ef40aa61ef3bd0000a001eea15450007bd000000000600000436f1800001786de515950007bd0
noncomputable def c1530tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x555e77cb1567203df2a699c80f7ca9ce7203df2a4aac80f7ca900017820a0400000f7815caa803df2a554c80f7ca9
noncomputable def c1530tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115225217) c1530tll c1530tlr
noncomputable def c1530trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x555e1b63ea654000287b3950000a1e000a7bc3688002c36f50ea2a80000e0b2aa0000382000a00014395450000a1e
noncomputable def c1530trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ef0403ce72001d578aac9ef355e2a987bc29b959c800755e565403de93b2aa000755e5532001d57a99c800755e
noncomputable def c1530tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1428614511042) c1530trl c1530trr
noncomputable def c1530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1530tl c1530tr
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1786c07b9ef33de10dbc0038000), (unpackWindows 14 3 5 0x339cd3395672aa64aace5542a999caa9952b2a551402a80028000), c1530t⟩
theorem c1530tll_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530tll.values = true := by
  decide +kernel
theorem c1530tlr_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530tlr.values = true := by
  decide +kernel
theorem c1530tl_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115225217) c1530tll c1530tlr (by decide +kernel) c1530tll_closed c1530tlr_closed
theorem c1530trl_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530trl.values = true := by
  decide +kernel
theorem c1530trr_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530trr.values = true := by
  decide +kernel
theorem c1530tr_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1428614511042) c1530trl c1530trr (by decide +kernel) c1530trl_closed c1530trr_closed
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1530tl c1530tr (by decide +kernel) c1530tl_closed c1530tr_closed
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 460237557
noncomputable def c1531tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281a654001ef433950007bd001587bcef415450007bd0000000006000005e1b794000a001eea0b950007bd0
noncomputable def c1531tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2de77cb12e7203df2a699c80f7ca9ce7203df2a405c80f7ca900010dbca0400000f7815caa803df2a554c80f7ca9
noncomputable def c1531tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98599553) c1531tll c1531tlr
noncomputable def c1531trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaca00f79c2ce5400028780029ef0da2000b786d8f95450000a1ea2a80000e0b2aa0000382000a000143a9950000a1e
noncomputable def c1531trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7bc100c05c9ef355e01587bc29ba99c800755ecaa8001d57954c800755e2e72001d57b39c800755e
noncomputable def c1531tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 795912141390) c1531trl c1531trr
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f0d80f73de67bc00038000), (unpackWindows 13 3 5 0x6739a6725ce554c80b9caa802b3395532a2e54aa280028000), c1531t⟩
theorem c1531tll_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531tll.values = true := by
  decide +kernel
theorem c1531tlr_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531tlr.values = true := by
  decide +kernel
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98599553) c1531tll c1531tlr (by decide +kernel) c1531tll_closed c1531tlr_closed
theorem c1531trl_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531trl.values = true := by
  decide +kernel
theorem c1531trr_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531trr.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 795912141390) c1531trl c1531trr (by decide +kernel) c1531trl_closed c1531trr_closed
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 460237577
noncomputable def c1532tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf38ca073950007bd055187bcef400000003281000a001eea15450007bd0000000006000006de71800001786de529950007bd0
noncomputable def c1532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000382ce7203df2a4aaa5e77cb1caa979df2c554c80f7ca9000003de054aaa00f7ca9caa803df2a699c80f7ca9
noncomputable def c1532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98599553) c1532tll c1532tlr
noncomputable def c1532trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x29ef0da2a654000287b3950000a1e01550dbe878002ede750ecaa80000e08000436f382000a00014395450000a1e
noncomputable def c1532trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ef0403ce72001d57954c9ef355e55187bc29b954c800755ea32803de70a99500f7a4ecaa8001d57a99c800755e
noncomputable def c1532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732927473214) c1532trl c1532trr
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2794413097858) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbc3603dcf799ef086dfb79c0038000), (unpackWindows 12 3 5 0xce734ce554ce5542aa8aa33395532a551402a80028000), c1532t⟩
theorem c1532tll_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tll.values = true := by
  decide +kernel
theorem c1532tlr_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tlr.values = true := by
  decide +kernel
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98599553) c1532tll c1532tlr (by decide +kernel) c1532tll_closed c1532tlr_closed
theorem c1532trl_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532trl.values = true := by
  decide +kernel
theorem c1532trr_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532trr.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732927473214) c1532trl c1532trr (by decide +kernel) c1532trl_closed c1532trr_closed
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2794413097858) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 460237597
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c833103c43cd03f03fc00c0cf03fc0031
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0e3c3830333cb3f2ccc8f32c3c8ff2
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1534M : Machine 4 := unpackMachine4 524237217
noncomputable def c1534tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x155365e70000000032812d5479be7021551e6f9c0ad5479be700b5500079c08554001e70000280079a80000000060000031071805414001e702b5500079c0
noncomputable def c1534tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x856b37ceaa6b5acdf3aa9016b37ceaa550acdf3aa92d6b37ceaa4b5a80f3aa9856a03ceaa405a80f3aa9000003cd856aa800f3aa9542a03ceaa6b5a80f3aa9
noncomputable def c1534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34484865) c1534tll c1534tlr
noncomputable def c1534trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2aa079b2e8aaa800f37b28554000207ab55000081e01553622078002800050e000ac41d43aaa8000038201540000e0a0a8000038200013620e09505000081e
noncomputable def c1534trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb551e6c85e000079b100e15a9e6f54ead6a79bd53805acd9754e856a001d53ab5a800754eaaa0001d53950a800754e2d6a001d538b5a9e6f54e
noncomputable def c1534tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2977755510846) c1534trl c1534trr
noncomputable def c1534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724515497) c1534tl c1534tr
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9b2e03ccf379e6c9b10c41c0038000), (unpackWindows 13 3 5 0x56b5856a5ad550a80b5aaa15aaa15516aa541402a80028000), c1534t⟩
theorem c1534tll_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534tll.values = true := by
  decide +kernel
theorem c1534tlr_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534tlr.values = true := by
  decide +kernel
theorem c1534tl_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34484865) c1534tll c1534tlr (by decide +kernel) c1534tll_closed c1534tlr_closed
theorem c1534trl_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534trl.values = true := by
  decide +kernel
theorem c1534trr_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534trr.values = true := by
  decide +kernel
theorem c1534tr_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2977755510846) c1534trl c1534trr (by decide +kernel) c1534trl_closed c1534trr_closed
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724515497) c1534tl c1534tr (by decide +kernel) c1534tl_closed c1534tr_closed
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 588237217
noncomputable def c1535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c0cc0ec3cb3f23c383cdc0c8ff000c0cf003c7332
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1535t⟩
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  decide +kernel
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 716237217
noncomputable def c1536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf03230380f100c0cf03fc03cd
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1536t⟩
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  decide +kernel
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 780237217
noncomputable def c1537t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf333c33bf0cef003b0032300c8300efcfc433f13cfc430f0000c3c0f0003c403cd
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1537t⟩
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 2) c1537t.values = true := by
  decide +kernel
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 844237237
noncomputable def c1538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038333c0c8cf23fc83cc03c400c00c0cf003303cd
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1538t⟩
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  decide +kernel
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 844237257
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0ccf03233c8ff203c40cd00c0cf00f303cd
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 844237277
noncomputable def c1540tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cd000c8f3f100fc433f1fcfc430f003f30c0f0000c000f0f03c000f1
noncomputable def c1540tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf380f330c338f0cefc33bc00e0c038000e300c833f23003800ce
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1540t⟩
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540tl.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540tr.values = true := by
  decide +kernel
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 844237337
noncomputable def c1541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccc0e3c3b3f2c3c8cf23fcb03203c43cd3fc00300cc0cf00f33332
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1541t⟩
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  decide +kernel
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 844237357
noncomputable def c1542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0ccf03233c8ff20cc40f100c0cf00f303cd
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1542t⟩
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  decide +kernel
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 844237377
noncomputable def c1543tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca065750007ac8bdd4001eb20055562dac8000a001eaa25250007ac800000000600000470718000007ac7090b750007ac8
noncomputable def c1543tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55000038295ee03d6ea6f7b80f5ba9000b16d6ea652b80f5ba9000003d5c5552900f5ba9016e03d6ea4b7b80f5ba9
noncomputable def c1543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 101593729) c1543tll c1543tlr
noncomputable def c1543trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb751eb193695d4000247af75000091e015558e2478002c70750ebaa40000e080005638382000a000143a525000091e
noncomputable def c1543trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1eae483bdee001d55805bd62d5562aa47ac5b88b7b8007556baa403d6519529000755694ae001d55a57b8007556
noncomputable def c1543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208965306) c1543trl c1543trr
noncomputable def c1543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519266755458) c1543tl c1543tr
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x158e007a9eb1ac5b1c1c0038000), (unpackWindows 14 3 5 0x2f7bcaf72def295c05baa52baa57baa57516ea949402a80028000), c1543t⟩
theorem c1543tll_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tll.values = true := by
  decide +kernel
theorem c1543tlr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tlr.values = true := by
  decide +kernel
theorem c1543tl_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 101593729) c1543tll c1543tlr (by decide +kernel) c1543tll_closed c1543tlr_closed
theorem c1543trl_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543trl.values = true := by
  decide +kernel
theorem c1543trr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543trr.values = true := by
  decide +kernel
theorem c1543tr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208965306) c1543trl c1543trr (by decide +kernel) c1543trl_closed c1543trr_closed
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519266755458) c1543tl c1543tr (by decide +kernel) c1543tl_closed c1543tr_closed
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 844237397
noncomputable def c1544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccccf23fc8c0e03c43cd00c0cf00f33032
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1544t⟩
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  decide +kernel
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 844237477
noncomputable def c1545tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfff0fffcf3ff30ffc33ff03ffccc3c3c0f00c3c300f0000c000f0303c00ffc
noncomputable def c1545tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f37c3cd00f34f3f1fcfc703cd0cfc4c3f1f0fc403f1003c700f1c0fc733f1
noncomputable def c1545tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c1545tll c1545tlr
noncomputable def c1545trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33b30ce3033bc00e0c03bc0cec0038f3f2fcfc833f2c00c8c032ccfc8c00e
noncomputable def c1545trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33ffccc3f3333ccfcf33cfccff3ce03ccf33cefc33833ce3cf3b0f33
noncomputable def c1545tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c1545trl c1545trr
noncomputable def c1545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1545tl c1545tr
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1545t⟩
theorem c1545tll_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545tll.values = true := by
  decide +kernel
theorem c1545tlr_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545tlr.values = true := by
  decide +kernel
theorem c1545tl_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c1545tll c1545tlr (by decide +kernel) c1545tll_closed c1545tlr_closed
theorem c1545trl_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545trl.values = true := by
  decide +kernel
theorem c1545trr_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545trr.values = true := by
  decide +kernel
theorem c1545tr_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c1545trl c1545trr (by decide +kernel) c1545trl_closed c1545trr_closed
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1545tl c1545tr (by decide +kernel) c1545tl_closed c1545tr_closed
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 844237537
noncomputable def c1546tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55000038295ee03d6ea6f7b80f5ba9532403d6ea40004723281000003d5c5592b80f5ba9bdd4001eb219250007ac895d4001eb200001eb1ca4000000006000005639180000a001eaa00000003281
noncomputable def c1546tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1547ac59980001eae48395ee001d5594c9000755664ae001d55af7b8007556001203d62ea575000091ebdd40002478002d63950ebaa40000e08002800050e64940002478aa600f5946
noncomputable def c1546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519266755458) c1546tl c1546tr
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x563901ea7ac40038000), (unpackWindows 11 3 5 0x17bde57bb25753245532f754aea649402a80028000), c1546t⟩
theorem c1546tl_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tl.values = true := by
  decide +kernel
theorem c1546tr_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tr.values = true := by
  decide +kernel
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519266755458) c1546tl c1546tr (by decide +kernel) c1546tl_closed c1546tr_closed
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 844237557
noncomputable def c1547tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbdee03d6ea4055000038264ae03d6ea400000f57152b2403d6ea657b80f5ba90000000ca065750007ac8bdd4001eb200028007aa8000000006000001eb1ca46494001eb200005639281
noncomputable def c1547tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x29eb166600007ab920e57b80075562b24001d55992b8007556bdee001d55af75000091e001203d62e9925000091ebaa40000e08002800050e95d4000247805600f5946
noncomputable def c1547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519266755458) c1547tl c1547tr
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7ac40038000), (unpackWindows 10 3 5 0x2f7bcaf764ae56480565eea95d4c9280028000), c1547t⟩
theorem c1547tl_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tl.values = true := by
  decide +kernel
theorem c1547tr_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tr.values = true := by
  decide +kernel
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519266755458) c1547tl c1547tr (by decide +kernel) c1547tl_closed c1547tr_closed
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 844237577
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x92a40000e0af7b80f5ba901540000e0992b80f5ba9000003d5c564c900f5ba995ee03d6ea4000000328195d4001eb22f750007ac8000a001eaa0000000018000011c9c6000001eb1ca46494001eb2000064e3281
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1eae483bdee001d558aa91eb166664ae001d55952600f59469324001d55a57b8007556015558e647a575000091ebdd40002478002c72750e000158e4e08002800050e6494000247800480f58ba
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206461522818) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b1c80f53d631c9c0038000), (unpackWindows 12 3 5 0xbdef2bdd92bc9922aa4a932f754aea649402a80028000), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206461522818) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 844237597
noncomputable def c1549tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1540000e0a4a9000038295ee03d6ea52c900f5ba964ae03d6ea6f7b80f5ba90000000ca065750007ac8bdd4001eb200028007aa8000000006000001eb1ca46494001eb2000000f5715
noncomputable def c1549tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1eae483000158e520ef7b800755664ae001d55a57b800755600127ac599800480f58ba025803d651a575000091e000a0001439925000091ebdd400024792c90007556
noncomputable def c1549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206461522818) c1549tl c1549tr
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7ac40038000), (unpackWindows 11 3 5 0x17bde57bb2574b2404b2f754aea649400240028000), c1549t⟩
theorem c1549tl_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tl.values = true := by
  decide +kernel
theorem c1549tr_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tr.values = true := by
  decide +kernel
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206461522818) c1549tl c1549tr (by decide +kernel) c1549tl_closed c1549tr_closed
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 3468237217
noncomputable def c1550t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccf0cf3c0cff03303ccc03cd300c800f1000c030f0f0034300e
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1550t⟩
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550t.values = true := by
  decide +kernel
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 11148237217
noncomputable def c1551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33ccf33c383333fcf3f2c0cb0f203c403033c0ff00f34c0e
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1551t⟩
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  decide +kernel
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 23948237217
noncomputable def c1552tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f1f0fc403f1003c700f1c0fc7c0f00c3c300f0000c000f0303c330f0
noncomputable def c1552tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0038c00e000cb0032300cb03cd30f37f3f1ccfc4f3f100f37c3cd
noncomputable def c1552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1552tll c1552tlr
noncomputable def c1552trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf380f330cf3b33ce3cf3b30ce3c33bc0ce0c038c0ce0c33bf0ce
noncomputable def c1552trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ffccfccf3f3fcfccff33ffccc3f3333ccfcf33cfccc33f3
noncomputable def c1552tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200499) c1552trl c1552trr
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1552t⟩
theorem c1552tll_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552tll.values = true := by
  decide +kernel
theorem c1552tlr_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552tlr.values = true := by
  decide +kernel
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1552tll c1552tlr (by decide +kernel) c1552tll_closed c1552tlr_closed
theorem c1552trl_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552trl.values = true := by
  decide +kernel
theorem c1552trr_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552trr.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200499) c1552trl c1552trr (by decide +kernel) c1552trl_closed c1552trr_closed
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 1036237217
noncomputable def c1553tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32818554001e702b5500079c0015479be76150500079c0000000006000004d89180000a001e6a0b5500079c0
noncomputable def c1553tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb37ceaa615a80f3aa9ad6a03ceaa550a80f3aa9000003cd856aa800f3aa9016a03ceaa4b5a80f3aa9
noncomputable def c1553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 51524225) c1553tll c1553tlr
noncomputable def c1553trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15479b2c9a155000081ead540002078002cd8950e82a00000e0aaa80000382000a0001439505000081e
noncomputable def c1553trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x79b120eb5a800754e016a79bd538b5a800754e2d5403ce0faaa8000754e542a001d53a15a800754e
noncomputable def c1553tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733098227634) c1553trl c1553trr
noncomputable def c1553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1553tl c1553tr
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x799e6f3cd936240038000), (unpackWindows 13 3 5 0x56b5856a5ad550a80b5aaa15aaa15516aa541402a80028000), c1553t⟩
theorem c1553tll_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tll.values = true := by
  decide +kernel
theorem c1553tlr_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tlr.values = true := by
  decide +kernel
theorem c1553tl_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 51524225) c1553tll c1553tlr (by decide +kernel) c1553tll_closed c1553tlr_closed
theorem c1553trl_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553trl.values = true := by
  decide +kernel
theorem c1553trr_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553trr.values = true := by
  decide +kernel
theorem c1553tr_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733098227634) c1553trl c1553trr (by decide +kernel) c1553trl_closed c1553trr_closed
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1553tl c1553tr (by decide +kernel) c1553tl_closed c1553tr_closed
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 1100237217
noncomputable def c1554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38333c3cb3f230383cdc0c8ff000c0cf003c7332
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1554t⟩
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  decide +kernel
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 1164237217
noncomputable def c1555tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810000938ca06b5500079c02aa079be762aa81e6f9d85414001e70155500079c0000000006000003127180000a001e6a215500079c0
noncomputable def c1555tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x555537ceb0615a80f3aa9ad6a03ceaa40554df3ac1aaaa03ceaa550a80f3aa92aa003ceaa6aa800f3aa92aaa03ceaa555a80f3aa9
noncomputable def c1555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996885) c1555tll c1555tlr
noncomputable def c1555trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b55000081e01553626078002b12750e5414000207a155000081eaaa00000e080004d89382ad5537ceb04055000038282a00000e08002800050e
noncomputable def c1555trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x79b120eb5a800754e2aaa79bd53aaaa9e6f54e542a001d53955a800754e542c03cdec955500f383eaaa0001d53a15a800754e
noncomputable def c1555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732323826470) c1555trl c1555trr
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290641484481) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3ccf379e6c9b12c49c0038000), (unpackWindows 15 3 5 0x15ad615aaab5542b5554aaad5502aa15aaa1552aaa541402a80028000), c1555t⟩
theorem c1555tll_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tll.values = true := by
  decide +kernel
theorem c1555tlr_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tlr.values = true := by
  decide +kernel
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996885) c1555tll c1555tlr (by decide +kernel) c1555tll_closed c1555tlr_closed
theorem c1555trl_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555trl.values = true := by
  decide +kernel
theorem c1555trr_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555trr.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732323826470) c1555trl c1555trr (by decide +kernel) c1555trl_closed c1555trr_closed
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290641484481) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 1228237217
noncomputable def c1556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33c3b3f23038333ccc83cdc0c8ff000c0cf003c70f2
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1556t⟩
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  decide +kernel
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 1292253297
noncomputable def c1557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f3fdc0c8c0e03c70f100c0cf033303fd
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1557t⟩
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  decide +kernel
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 2572253297
noncomputable def c1558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f303800fc0c83fdcff4c3203c4ccc00c40cc00c0cf0c3330f1
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1558t⟩
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  decide +kernel
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 3852253297
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc7cf033330f000c00f033c3ccc
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccec03f00e3038ccefff40320ff73fd3ff7032
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 8972253297
noncomputable def c1560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f032f0c8c0e30c40f100c0cf033303fd
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1560t⟩
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  decide +kernel
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 10252253297
noncomputable def c1561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1c3c7ccc03c43f1c333cf003330f000c00f033c0ccc
noncomputable def c1561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f333b00e303bcce30c8032c0c8ffd0ff73fdfff7c32
noncomputable def c1561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1561tl c1561tr
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1561t⟩
theorem c1561tl_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tl.values = true := by
  decide +kernel
theorem c1561tr_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tr.values = true := by
  decide +kernel
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1561tl c1561tr (by decide +kernel) c1561tl_closed c1561tr_closed
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 15372253297
noncomputable def c1562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b03fcff7032f0c80f1c3c4ccc00c0cf030c43fd
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1562t⟩
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  decide +kernel
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 16652253297
noncomputable def c1563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f30cb3fdc0c8c0ec3c4ccc03c40cc00c0cf0c3303fd
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1563t⟩
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  decide +kernel
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 20492253297
noncomputable def c1564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff03230380f100c0cf033303fd
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1564t⟩
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  decide +kernel
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 21772253297
noncomputable def c1565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f303bc0efff43fd3ff703233c7ccc03c7cf000c0cf03333cf1
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1565t⟩
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  decide +kernel
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 23052253297
noncomputable def c1566tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3303cc3fc3ff03333cf00fc30f000c00f033c33f0
noncomputable def c1566tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4ff1ffc43fdc3c43f13f33fcc03c73f1
noncomputable def c1566tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1566tll c1566tlr
noncomputable def c1566trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30380ceffc800ec0383f2cfc8cf200cb032f3c8ff2
noncomputable def c1566trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ffcf38fce333bcce0f3bfce
noncomputable def c1566tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1566trl c1566trr
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1566t⟩
theorem c1566tll_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tll.values = true := by
  decide +kernel
theorem c1566tlr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tlr.values = true := by
  decide +kernel
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1566tll c1566tlr (by decide +kernel) c1566tll_closed c1566tlr_closed
theorem c1566trl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566trl.values = true := by
  decide +kernel
theorem c1566trr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566trr.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1566trl c1566trr (by decide +kernel) c1566trl_closed c1566trr_closed
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 2572253397
noncomputable def c1567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f03230380f100c0cf033303fd
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1567t⟩
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  decide +kernel
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 7692253397
noncomputable def c1568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3830fcfcb332c3c8c0e0ff4fcc03c4ff000c0cf03333032
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1568t⟩
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  decide +kernel
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 10252253397
noncomputable def c1569tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x780074540000000ca06f7500edac82dd403b6b2157500edac801547466b215750007ac8bdd4001eb200028007aa80000000060000022071802dd4001eb22ea90007ac8
noncomputable def c1569tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbdee76d6ea4002a335ba9baae76d6ea4b7b9db5ba955ee76d6ea557b80f5ba9bdee03d6ea6eab80f5ba9000003d5e5405b80f5ba92dee03d6ea405b9db5ba9
noncomputable def c1569tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68039297) c1569tll c1569tlr
noncomputable def c1569trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbaa400024780551d1091e000a881d439575000091ebdd40002479529000038200007440e08055000038255d403d6f26f7500f5bc9baa40000e08002800050e
noncomputable def c1569trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2dd403a259800000e883f55ee03b555af7b80ed556016e746555957b8007556bdee001d55aeab8007556bdd4001e4d8aa900e8cc22dee001d558b7b80ed556
noncomputable def c1569tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206461552290) c1569trl c1569trr
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787322198985) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x7464e8800ed01d0881c0038000), (unpackWindows 12 3 5 0xbdeeabdcb7bdd57016f754af752aea2dd402a80028000), c1569t⟩
theorem c1569tll_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tll.values = true := by
  decide +kernel
theorem c1569tlr_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tlr.values = true := by
  decide +kernel
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68039297) c1569tll c1569tlr (by decide +kernel) c1569tll_closed c1569tlr_closed
theorem c1569trl_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569trl.values = true := by
  decide +kernel
theorem c1569trr_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569trr.values = true := by
  decide +kernel
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206461552290) c1569trl c1569trr (by decide +kernel) c1569trl_closed c1569trr_closed
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787322198985) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 15372253397
noncomputable def c1570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4ccc00c0cf0f3c3ccc
noncomputable def c1570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc0e3ff7ffdc0cbc0e
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1570t⟩
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tl.values = true := by
  decide +kernel
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tr.values = true := by
  decide +kernel
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 20492253397
noncomputable def c1571tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5500edae0bdd4001eb22ea90007ac8001e001d150b750007ac8000000006000001d11180000a001eaa15750007ac8
noncomputable def c1571tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb7500f5bc955ee03d6ea6f7b80f5ba9000a76d6ea6eab80f5ba90000888ca0400000f5795016e03d6ea4b7b80f5ba9
noncomputable def c1571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1571tll c1571tlr
noncomputable def c1571trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ea9000091e000a7445439575000091ebdd400024795290000382bdd403d6f240550000382baa40000e08002800050e
noncomputable def c1571trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3a22fef7b8007556016e03b5558b7b80075562dd4001e4d805500e8c46baae001d55957b8007556
noncomputable def c1571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733365696162) c1571trl c1571trr
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474516966345) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1d1101da03a00038000), (unpackWindows 12 3 5 0xbdeeabdcb7bdd57016f754af752aea2dd402a80028000), c1571t⟩
theorem c1571tll_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tll.values = true := by
  decide +kernel
theorem c1571tlr_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tlr.values = true := by
  decide +kernel
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1571tll c1571tlr (by decide +kernel) c1571tll_closed c1571tlr_closed
theorem c1571trl_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571trl.values = true := by
  decide +kernel
theorem c1571trr_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571trr.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733365696162) c1571trl c1571trr (by decide +kernel) c1571trl_closed c1571trr_closed
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474516966345) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 23052253397
noncomputable def c1572tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaa403b6b82ea90007ac8001e001d150aa900edae055d4001eb22f750007ac8000000006000002227180000a001eaa0aa90007ac8
noncomputable def c1572tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15476d6f2405500f5bc955d403d6f26f7500f5bc9baae03d6ea557b80f5ba90001138ca0400000f57952aae03d6ea6f7b80f5ba9
noncomputable def c1572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1572tll c1572tlr
noncomputable def c1572trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaa40002478002a22750e55d4000247af75000091e54a40000e080001d11382bdd476d6f240550000382baa40000e08002800050e
noncomputable def c1572trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3a22fef7b80075562aae03b555aeab80ed5562aae001d55aeab800755654b0001da8957500079362aa403a311957b8007556
noncomputable def c1572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22847494430) c1572trl c1572trr
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474547112905) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xe8880ed01d0889c0038000), (unpackWindows 11 3 5 0x17bdd57bdd572aaf7548aa95eea55d402a80028000), c1572t⟩
theorem c1572tll_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572tll.values = true := by
  decide +kernel
theorem c1572tlr_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572tlr.values = true := by
  decide +kernel
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1572tll c1572tlr (by decide +kernel) c1572tll_closed c1572tlr_closed
theorem c1572trl_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572trl.values = true := by
  decide +kernel
theorem c1572trr_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572trr.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22847494430) c1572trl c1572trr (by decide +kernel) c1572trl_closed c1572trr_closed
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474547112905) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 1292253497
noncomputable def c1573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc0ef03bffd0ff4ffdc0c8cf1f3f00f1f3c0030c0c0cf033f3cf1
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1573t⟩
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  decide +kernel
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 2572253497
noncomputable def c1574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcc0c40fc00c0cf0f3c30fc
noncomputable def c1574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30c8c0e303fffd0ff73fd3ff7032
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1574t⟩
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tl.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tr.values = true := by
  decide +kernel
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 3852253497
noncomputable def c1575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc0f3ff7ffdc0cbcfc03c7cf000c0cf033f03fd
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1575t⟩
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  decide +kernel
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 10252253497
noncomputable def c1576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f03230380f100c0cf033f03fd
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1576t⟩
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  decide +kernel
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 15372253497
noncomputable def c1577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303bc3fc0c8ffdfff7c3203c7cfcf0c7cf000c0cf033f03fd
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1577t⟩
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  decide +kernel
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 16652253497
noncomputable def c1578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ef0ff0323ff7ffdf0cbcfc03c7cf000c0cf033f03fd
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1578t⟩
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  decide +kernel
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 20492253497
noncomputable def c1579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03230380f100c0cf033f03fd
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1579t⟩
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  decide +kernel
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 23052253497
noncomputable def c1580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc7cf033f30f000c00f033c3cfc
noncomputable def c1580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccef0ff00e3038ccefff40320ff73fd3ff7032
noncomputable def c1580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1580tl c1580tr
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1580t⟩
theorem c1580tl_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tl.values = true := by
  decide +kernel
theorem c1580tr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tr.values = true := by
  decide +kernel
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1580tl c1580tr (by decide +kernel) c1580tl_closed c1580tr_closed
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 7692253597
noncomputable def c1581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3038f0ec3cb032cccb3f203c4cfc3ff0cf000c03303fc03fd
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1581t⟩
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  decide +kernel
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 10252253597
noncomputable def c1582tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x780074d4bdd4001eb215260007ac8015474e6b20b750007ac8000000006000002607180000a001eaa25750007ac8
noncomputable def c1582tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ea900f5bb195ee03d6ea6f7b80f5ba9000a9cd6ea552b80f5ba90001038ca0400000f5795016e03d6ea4b7b80f5ba9
noncomputable def c1582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1582tll c1582tlr
noncomputable def c1582trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x551d3091e95d4000247af75000091e54980002478002800050ebaa40000e0a4c90000382000074c0e08002a60750e
noncomputable def c1582trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3a60fc05b9d395562dd403a659a57b80075562aa403a730952b80075562dee001d55af7b8007556
noncomputable def c1582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206461552166) c1582trl c1582trr
noncomputable def c1582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1582tl c1582tr
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xe9c9d3001d2981c0038000), (unpackWindows 13 3 5 0x5ef795ee5bdd52b80b7baa4a932f754aea2dd402a80028000), c1582t⟩
theorem c1582tll_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tll.values = true := by
  decide +kernel
theorem c1582tlr_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tlr.values = true := by
  decide +kernel
theorem c1582tl_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1582tll c1582tlr (by decide +kernel) c1582tll_closed c1582tlr_closed
theorem c1582trl_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582trl.values = true := by
  decide +kernel
theorem c1582trr_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582trr.values = true := by
  decide +kernel
theorem c1582tr_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206461552166) c1582trl c1582trr (by decide +kernel) c1582trl_closed c1582trr_closed
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1582tl c1582tr (by decide +kernel) c1582tl_closed c1582tr_closed
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 20492253597
noncomputable def c1583tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x562e03d6ea4aac00f5bb1bdee03d6ea40002623281000003d5e5717b80f5ba9001e001d3531750007ac85618001eb200028007aa8000000006000001d31180bdd4001eb200000003281
noncomputable def c1583tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x158b8007556000003a62fef7b80075562ab0001d89805500e9c46c5ee001d55af75000091ec5d40002478002800050ebaa40000e0b0c90000382000a74c5439586000091e
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3a6203a40038000), (unpackWindows 10 3 5 0xaac2b17c5ef7bdd58662eabdd402a80028000), c1583t⟩
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tl.values = true := by
  decide +kernel
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tr.values = true := by
  decide +kernel
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 23052253597
noncomputable def c1584tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550000382962e03d6ea552c00f5bb1bdee03d6ea400044e3281000003d5e5717b80f5ba9001e001d3531750007ac89618001eb200028007aa8000000006000002627180bdd4001eb200000003281
noncomputable def c1584tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x962e001d55800000e98bfbdee001d55952c00076262aa403a711b17b80075569618000247af75000091ec5d40002478002800050ec3240000e080001d31382000a989d4380551d3191e
noncomputable def c1584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206461522818) c1584tl c1584tr
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1d3101d2989c0038000), (unpackWindows 11 3 5 0xa96258be2f7bdee554a58662eabdd402a80028000), c1584t⟩
theorem c1584tl_closed : every (GhostNGram.checkLocal c1584M c1584S 2) c1584tl.values = true := by
  decide +kernel
theorem c1584tr_closed : every (GhostNGram.checkLocal c1584M c1584S 2) c1584tr.values = true := by
  decide +kernel
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 2) c1584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206461522818) c1584tl c1584tr (by decide +kernel) c1584tl_closed c1584tr_closed
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 1292261297
noncomputable def c1585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f1c3c4ccc00c0cf0f3c3ccc
noncomputable def c1585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc0cbc323038ffdf3f43fdcff7ffd
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1585t⟩
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tl.values = true := by
  decide +kernel
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tr.values = true := by
  decide +kernel
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 14092261297
noncomputable def c1586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7c3103c70f1f3c0ccc00c0c3033c3ccc
noncomputable def c1586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0ffffdc0cbc320ff73fdc3f4cfdf3f4ffd
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1586t⟩
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  decide +kernel
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 1292261397
noncomputable def c1587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f7ff1f0f73f1c3c43f13fc7c313333ccc33c003003c30f0f3c00f1
noncomputable def c1587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ff338c0e333830ff0c8032c0c8ffd0ff73fdfff700e
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1587t⟩
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tl.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tr.values = true := by
  decide +kernel
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 2572261397
noncomputable def c1588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f1c3c7c3d3333ccc00c0cf0f3c3c31
noncomputable def c1588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fc0cbc32cff4ffdfff4c0e
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1588t⟩
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tl.values = true := by
  decide +kernel
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tr.values = true := by
  decide +kernel
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 3852261397
noncomputable def c1589tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf3333f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1589tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff7c3d33f7cfdcfc4ff103c70f10fc7ff1
noncomputable def c1589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1589tll c1589tlr
noncomputable def c1589trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e30383f2cfc800ef0c80f2fff4032c0cb0f2
noncomputable def c1589trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3ffce0c3f30f0f3b3cec338ccef338fce
noncomputable def c1589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1589trl c1589trr
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1589t⟩
theorem c1589tll_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tll.values = true := by
  decide +kernel
theorem c1589tlr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tlr.values = true := by
  decide +kernel
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1589tll c1589tlr (by decide +kernel) c1589tll_closed c1589tlr_closed
theorem c1589trl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589trl.values = true := by
  decide +kernel
theorem c1589trr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589trr.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1589trl c1589trr (by decide +kernel) c1589trl_closed c1589trr_closed
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 7692261397
noncomputable def c1590tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1148000b9d000003e62540004b798950000000ca0629beddb7348a6e0000a040004a83281000b496f2a0008edd4924000a001f2a229b80077140000000060000052541800022775249229b9ddb734
noncomputable def c1590tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x45203ba97c114bb6ea5f0154ea4b74937680eedd24ddaedbb7480003a92a47000a0001439372800038201540000e08008d25b4e58a6fb751b2400880074e50452ea4afb4002d25450e
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2378235201225) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1496f6ed9ddba4a9b750eea3a9276dc03b80038000), (unpackWindows 5 3 5 0x4537002208a40028000), c1590t⟩
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tl.values = true := by
  decide +kernel
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tr.values = true := by
  decide +kernel
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2378235201225) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 10252261397
noncomputable def c1591tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf0f33c03cf0c33c3f0f0033c0ccf0cc3c3c0f00c3c300f0000c000f0303c0f0f0
noncomputable def c1591tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c7fcf1003c7f0ccfc0c700f1fcfc3c3f03cfc303f0ff3c003f030fc0f0cc
noncomputable def c1591tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c1591tlll c1591tllr
noncomputable def c1591tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff1cffc4fff1f3fc70ff133fc43ff1fcfc733f13cfc7c3f1c0fc4c3f10cfc40ff1
noncomputable def c1591tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0ff4c3fdff3f73cfd3f3f403fdfc3f730fd3c3f7f33dfc0f4f33d0c3f43cfd
noncomputable def c1591tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1591tlrl c1591tlrr
noncomputable def c1591tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1591tll c1591tlr
noncomputable def c1591trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30332fc0c80332300c80032c00cbc0323fff43ffdcfff4f3fd0cff733fdfcff7fffd
noncomputable def c1591trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303b0c0e0c038c00ef003bf00ef33c80cf2c33cb00f2f0cc800f2f03cb000e
noncomputable def c1591trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1591trll c1591trlr
noncomputable def c1591trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc338f0cef033bf30e3033830ce30c3bfc0ec0c3b3c0ef30383c0e3f03bc30e
noncomputable def c1591trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30f0cc3cf3cefcf3b330f0cf38fcceff3383cce3333bcccecf33b33ce
noncomputable def c1591trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c1591trrl c1591trrr
noncomputable def c1591tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c1591trl c1591trr
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1591t⟩
theorem c1591tlll_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tlll.values = true := by
  decide +kernel
theorem c1591tllr_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tllr.values = true := by
  decide +kernel
theorem c1591tll_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c1591tlll c1591tllr (by decide +kernel) c1591tlll_closed c1591tllr_closed
theorem c1591tlrl_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tlrl.values = true := by
  decide +kernel
theorem c1591tlrr_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tlrr.values = true := by
  decide +kernel
theorem c1591tlr_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1591tlrl c1591tlrr (by decide +kernel) c1591tlrl_closed c1591tlrr_closed
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1591tll c1591tlr (by decide +kernel) c1591tll_closed c1591tlr_closed
theorem c1591trll_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591trll.values = true := by
  decide +kernel
theorem c1591trlr_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591trlr.values = true := by
  decide +kernel
theorem c1591trl_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1591trll c1591trlr (by decide +kernel) c1591trll_closed c1591trlr_closed
theorem c1591trrl_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591trrl.values = true := by
  decide +kernel
theorem c1591trrr_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591trrr.values = true := by
  decide +kernel
theorem c1591trr_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c1591trrl c1591trrr (by decide +kernel) c1591trrl_closed c1591trrr_closed
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c1591trl c1591trr (by decide +kernel) c1591trl_closed c1591trr_closed
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 2) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 14092261397
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4ccc00c0cf0f3c3ccc
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f303833f3cff0320ff4ffdfff7c32
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 15372261397
noncomputable def c1593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f40f133c7cf13333ccc00c0cf0f3c3c31
noncomputable def c1593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc0e0cfcf3fc0cbc320ff4ffdfff4c0e
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1593t⟩
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  decide +kernel
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 20492261397
noncomputable def c1594tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x229b80002810000000ca07aac00eddf8ef54001f783aac0007de00154eab77e00028007da82f54001f78229b8007714000000006000005655180002277564915d50007de0
noncomputable def c1594tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xef5403efb84bd51dbbee1000b56efaa4bd500fbee1575403efb84bde80fbea9577a03efaa405e80fbea9000003ee2541148000b9deaba03efaa7bde80fbea9
noncomputable def c1594tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78262913) c1594tll c1594tlr
noncomputable def c1594trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xeab000030795d50007c36000b59554395d50000c1eef54000307baac000038256300000e093728000382ef5476efb8400880074ed01540000e08002800050e
noncomputable def c1594trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xeacab1c11480eeadfef7a001d5bbaae80ed56e017aeab55bbaae800756e2f7a001d5bbaac00eef56563c001dae8aaf1dd56ca0154eacbd595de800756e
noncomputable def c1594tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 813122280502) c1594trl c1594trr
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1500316942049) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xacaa7755d5900ee755a03b40038000), (unpackWindows 15 3 5 0x1def55de97bdeaba02f7aac45370023dea95d517aa015408a40028000), c1594t⟩
theorem c1594tll_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594tll.values = true := by
  decide +kernel
theorem c1594tlr_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594tlr.values = true := by
  decide +kernel
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78262913) c1594tll c1594tlr (by decide +kernel) c1594tll_closed c1594tlr_closed
theorem c1594trl_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594trl.values = true := by
  decide +kernel
theorem c1594trr_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594trr.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 813122280502) c1594trl c1594trr (by decide +kernel) c1594trl_closed c1594trr_closed
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1500316942049) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 21772261397
noncomputable def c1595tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc4fcc3333cccff30ff00fc33f033c003003c30f0f3c3ff0
noncomputable def c1595tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff7cfd0ff70fdfcf40fd33f7c3dffc4c3dcfc4cf1f3c43f13fc4f3d
noncomputable def c1595tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1595tll c1595tlr
noncomputable def c1595trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303800ec03b3f2f3c83f2ffc80f2cccbf32f0cbffd00cb0320ccb0f2
noncomputable def c1595trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cfffcecf38fce0cffccec338ccefc3830ecc38f0e03383ce
noncomputable def c1595tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1595trl c1595trr
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1595t⟩
theorem c1595tll_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tll.values = true := by
  decide +kernel
theorem c1595tlr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tlr.values = true := by
  decide +kernel
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1595tll c1595tlr (by decide +kernel) c1595tll_closed c1595tlr_closed
theorem c1595trl_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595trl.values = true := by
  decide +kernel
theorem c1595trr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595trr.values = true := by
  decide +kernel
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1595trl c1595trr (by decide +kernel) c1595trl_closed c1595trr_closed
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1596M : Machine 4 := unpackMachine4 23052261397
noncomputable def c1596tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f00c3c330f000fc0c0f0000c000f0c03c3c0f0
noncomputable def c1596tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc700f100fc7f031f0fc0f0ccfc33000f1
noncomputable def c1596tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c1596tlll c1596tllr
noncomputable def c1596tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff103fc70ff133fc4f3f1f0fc433f1ccfc7f3f1
noncomputable def c1596tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ff730fd00ff4f03dcffc4fff1fffc430fd
noncomputable def c1596tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1596tlrl c1596tlrr
noncomputable def c1596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1596tll c1596tlr
noncomputable def c1596trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00e003cb00f2c0038c032f0ff40032c00cbf032
noncomputable def c1596trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc338c0cef0338c30e0c038030ec0c3bc30e
noncomputable def c1596trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c1596trll c1596trlr
noncomputable def c1596trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccef33383ccecf33b0cce3c33bf0ce03338ccce
noncomputable def c1596trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccff333f3ccfff3ce0cf3b33ce3cf38333f
noncomputable def c1596trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261326) c1596trrl c1596trrr
noncomputable def c1596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c1596trl c1596trr
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1596t⟩
theorem c1596tlll_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tlll.values = true := by
  decide +kernel
theorem c1596tllr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tllr.values = true := by
  decide +kernel
theorem c1596tll_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c1596tlll c1596tllr (by decide +kernel) c1596tlll_closed c1596tllr_closed
theorem c1596tlrl_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tlrl.values = true := by
  decide +kernel
theorem c1596tlrr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tlrr.values = true := by
  decide +kernel
theorem c1596tlr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1596tlrl c1596tlrr (by decide +kernel) c1596tlrl_closed c1596tlrr_closed
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1596tll c1596tlr (by decide +kernel) c1596tll_closed c1596tlr_closed
theorem c1596trll_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596trll.values = true := by
  decide +kernel
theorem c1596trlr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596trlr.values = true := by
  decide +kernel
theorem c1596trl_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c1596trll c1596trlr (by decide +kernel) c1596trll_closed c1596trlr_closed
theorem c1596trrl_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596trrl.values = true := by
  decide +kernel
theorem c1596trrr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596trrr.values = true := by
  decide +kernel
theorem c1596trr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261326) c1596trrl c1596trrr (by decide +kernel) c1596trrl_closed c1596trrr_closed
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c1596trl c1596trr (by decide +kernel) c1596trl_closed c1596trr_closed
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 1292261497
noncomputable def c1597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c3103c4cf1f3c0cfc00c303033c3cfc
noncomputable def c1597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc32303bc0e3ff7ffd33f7cfd0ff7032
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1597t⟩
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tl.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tr.values = true := by
  decide +kernel
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 14092261497
noncomputable def c1598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3f3c3103c7cf000c3c3033c0cfc
noncomputable def c1598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc32303bffdf3f43fd3ff7032
noncomputable def c1598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1598tl c1598tr
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1598t⟩
theorem c1598tl_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tl.values = true := by
  decide +kernel
theorem c1598tr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tr.values = true := by
  decide +kernel
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1598tl c1598tr (by decide +kernel) c1598tl_closed c1598tr_closed
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 2572261597
noncomputable def c1599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc3c4c3df0f7cfcf0c7cf000c0cf033f00f1
noncomputable def c1599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf30383cfcf3fffdc0cb3fdf3f43fd3ff7c32
noncomputable def c1599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1599tl c1599tr
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1599t⟩
theorem c1599tl_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599tl.values = true := by
  decide +kernel
theorem c1599tr_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599tr.values = true := by
  decide +kernel
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1599tl c1599tr (by decide +kernel) c1599tl_closed c1599tr_closed
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 3852261597
noncomputable def c1600tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4cfcf3f0cf000c00f0c3c3cf0
noncomputable def c1600tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f4ff1c3c43f1cfc7ff1
noncomputable def c1600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1600tll c1600tlr
noncomputable def c1600trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03bc320038032cff4ffdfff7032
noncomputable def c1600trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fcce033b0ce33383cf
noncomputable def c1600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1600trl c1600trr
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1600t⟩
theorem c1600tll_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tll.values = true := by
  decide +kernel
theorem c1600tlr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tlr.values = true := by
  decide +kernel
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1600tll c1600tlr (by decide +kernel) c1600tll_closed c1600tlr_closed
theorem c1600trl_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600trl.values = true := by
  decide +kernel
theorem c1600trr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600trr.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1600trl c1600trr (by decide +kernel) c1600trl_closed c1600trr_closed
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 7692261597
noncomputable def c1601tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x4c96400001405f7ca0001dd6885f28000775a0d84e0001dd680004c7456549000050001dd280000000000c000000595583004c9640007445000055958dd28
noncomputable def c1601tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x132591d158d5585f7c01dd7ca4d85f00775f2964d8401dd7ce404c90000191d00001558314040000007753150000158dd4c55f7df00775f29
noncomputable def c1601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c1601tll c1601tlr
noncomputable def c1601trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x559558a0e7ca6800001c0a139a0000070200014000028389645000007020004c000725d400135958c9750132515956634014a00000702
noncomputable def c1601trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x4c90074566785f7c000729d8d85f0001ca76000011595593c014a4565635a85f2800006878d84e00001a1e64d8400073919f7df0001ca76
noncomputable def c1601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 553921932171806) c1601trl c1601trr
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 165257464275289) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x165635955874564565401d10001c0000), (unpackWindows 13 3 6 0x193613617e17df7df7d32590004cd84e2593617ca7df2804c9000140000), c1601t⟩
theorem c1601tll_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601tll.values = true := by
  decide +kernel
theorem c1601tlr_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601tlr.values = true := by
  decide +kernel
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c1601tll c1601tlr (by decide +kernel) c1601tll_closed c1601tlr_closed
theorem c1601trl_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601trl.values = true := by
  decide +kernel
theorem c1601trr_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601trr.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 553921932171806) c1601trl c1601trr (by decide +kernel) c1601trl_closed c1601trr_closed
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 165257464275289) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 8972261597
noncomputable def c1602tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3d0fcf7f3f10cfc4f3f13c0f7f0fcfc0c430f0000c3c0f03c3f000f1
noncomputable def c1602tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cffcf3ff0ce0c038f0ce0cf3cc032fc0c803fdffcf430fdc00cbc00e
noncomputable def c1602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c1602tl c1602tr
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1602t⟩
theorem c1602tl_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602tl.values = true := by
  decide +kernel
theorem c1602tr_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602tr.values = true := by
  decide +kernel
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c1602tl c1602tr (by decide +kernel) c1602tl_closed c1602tr_closed
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 10252261597
noncomputable def c1603tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff0cffc0cff003fc30ff0f3fc3c0f00c3c300f0000c000f0303c330f0
noncomputable def c1603tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f13cfc7c3f1c0fc4c3f10cfc400f1c03c7f0fcfffc0f0fcfc0c403f1
noncomputable def c1603tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1603tlll c1603tllr
noncomputable def c1603tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fd3c3f7f03dfffc4f03d0c3f43ff1cffc4cff103fc70ff1f3fc4fff1
noncomputable def c1603tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cffd0fff70ffdfcff40ffd33ff433fdccff4c3fd00ff703fdf0ff4f3fd
noncomputable def c1603tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1603tlrl c1603tlrr
noncomputable def c1603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1603tll c1603tlr
noncomputable def c1603trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff233fcbc3f2c0fc8c3f203fc8c032fc0c800323fff7fffdc00c803f2
noncomputable def c1603trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0effc383f0e33c3bcf0ecfc38300e03c38c00e0003b000ef003b0f0e
noncomputable def c1603trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249842) c1603trll c1603trlr
noncomputable def c1603trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ceccf38c3ce00f3b03cef0f3b30ce3c33bc0cec0338c0ce0c33bf0ce
noncomputable def c1603trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cffcf3c33cf3ff3bffceccf3fcfce0ff3b0fcefcf380fce33f3b3fce
noncomputable def c1603trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c1603trrl c1603trrr
noncomputable def c1603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1603trl c1603trr
noncomputable def c1603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c1603tl c1603tr
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1603t⟩
theorem c1603tlll_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tlll.values = true := by
  decide +kernel
theorem c1603tllr_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tllr.values = true := by
  decide +kernel
theorem c1603tll_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1603tlll c1603tllr (by decide +kernel) c1603tlll_closed c1603tllr_closed
theorem c1603tlrl_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tlrl.values = true := by
  decide +kernel
theorem c1603tlrr_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tlrr.values = true := by
  decide +kernel
theorem c1603tlr_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1603tlrl c1603tlrr (by decide +kernel) c1603tlrl_closed c1603tlrr_closed
theorem c1603tl_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1603tll c1603tlr (by decide +kernel) c1603tll_closed c1603tlr_closed
theorem c1603trll_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603trll.values = true := by
  decide +kernel
theorem c1603trlr_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603trlr.values = true := by
  decide +kernel
theorem c1603trl_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249842) c1603trll c1603trlr (by decide +kernel) c1603trll_closed c1603trlr_closed
theorem c1603trrl_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603trrl.values = true := by
  decide +kernel
theorem c1603trrr_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603trrr.values = true := by
  decide +kernel
theorem c1603trr_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c1603trrl c1603trrr (by decide +kernel) c1603trrl_closed c1603trrr_closed
theorem c1603tr_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1603trl c1603trr (by decide +kernel) c1603trl_closed c1603trr_closed
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c1603tl c1603tr (by decide +kernel) c1603tl_closed c1603tr_closed
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 14092261597
noncomputable def c1604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c0cf0f3c3cfc
noncomputable def c1604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff30383ff3fff0320ff4ffdfff7c32
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1604t⟩
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  decide +kernel
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 15372261597
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c0cf0f3c3cfc
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff30383ff3fff0320ff4ffdfff7c32
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 16652261597
noncomputable def c1606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f7ff1f0f73f1c3c43f13fc7c3133f3cfc33c003003c30f0f3c00f1
noncomputable def c1606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff338c0e33383fff0c8032c0c8ffd0ff73fdfff700e
noncomputable def c1606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1606tl c1606tr
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1606t⟩
theorem c1606tl_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tl.values = true := by
  decide +kernel
theorem c1606tr_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tr.values = true := by
  decide +kernel
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1606tl c1606tr (by decide +kernel) c1606tl_closed c1606tr_closed
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 20492261597
noncomputable def c1607tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a6e0000a07dd50007de05798001f7819e60007de0002277d66900028007da80000000060000056751808a6e001de53bd50007de0
noncomputable def c1607tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ccf00fbeb157ba03efaa59ee80fbea92abc03efac7bde80fbea900013a8ca0400000fb89504520002e77dde80fbea9
noncomputable def c1607tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1607tll c1607tlr
noncomputable def c1607trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19e60000c1e000b59d543bbd50000c1ef754000307bccc00003824dca0000e080550000382eab00000e08002800050e
noncomputable def c1607trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11480efadf57ba001d5b99ee800756e0000faceb1fbde800756e2abc77d59395e600eff560154facfd5bdde800756e
noncomputable def c1607tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4178734773822) c1607trl c1607trr
noncomputable def c1607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2281731309) c1607tl c1607tr
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b3a9df57d6603bc0038000), (unpackWindows 16 3 5 0xf33c55799eeabddf77bdef629b80116798af33dd577aa015408a40028000), c1607t⟩
theorem c1607tll_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607tll.values = true := by
  decide +kernel
theorem c1607tlr_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607tlr.values = true := by
  decide +kernel
theorem c1607tl_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1607tll c1607tlr (by decide +kernel) c1607tll_closed c1607tlr_closed
theorem c1607trl_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607trl.values = true := by
  decide +kernel
theorem c1607trr_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607trr.values = true := by
  decide +kernel
theorem c1607tr_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4178734773822) c1607trl c1607trr (by decide +kernel) c1607trl_closed c1607trr_closed
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2281731309) c1607tl c1607tr (by decide +kernel) c1607tl_closed c1607tr_closed
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 21772261597
noncomputable def c1608tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c4cf000c00f0c3c3cf0
noncomputable def c1608tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff7ff10fc73f13fc7c3d
noncomputable def c1608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1608tll c1608tlr
noncomputable def c1608trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cec038c0e033bc32fff4032c0c800e
noncomputable def c1608trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcfcef3383cecf3bfce
noncomputable def c1608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1608trl c1608trr
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1608t⟩
theorem c1608tll_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tll.values = true := by
  decide +kernel
theorem c1608tlr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tlr.values = true := by
  decide +kernel
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1608tll c1608tlr (by decide +kernel) c1608tll_closed c1608tlr_closed
theorem c1608trl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608trl.values = true := by
  decide +kernel
theorem c1608trr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608trr.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1608trl c1608trr (by decide +kernel) c1608trl_closed c1608trr_closed
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 23052261597
noncomputable def c1609tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc703f1003c7f0fcfc0c700f1cc3c3c0f00c3c300f0000c000f0303c0f0fc
noncomputable def c1609tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3fd000cb03fdcc3f403fd30ff7f3f13c0f733f1f0fc433f13cfc430fd
noncomputable def c1609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1609tll c1609tlr
noncomputable def c1609trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3b03ce3c33830cecc33bf0ce0033bc00e0c038000e300cbf0323003b00ce
noncomputable def c1609trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc33ff3ff3bffceccfffcfce0ff3b0fcef0f380fce33f3b3fce
noncomputable def c1609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c1609trl c1609trr
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1609t⟩
theorem c1609tll_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tll.values = true := by
  decide +kernel
theorem c1609tlr_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tlr.values = true := by
  decide +kernel
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1609tll c1609tlr (by decide +kernel) c1609tll_closed c1609tlr_closed
theorem c1609trl_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609trl.values = true := by
  decide +kernel
theorem c1609trr_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609trr.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c1609trl c1609trr (by decide +kernel) c1609trl_closed c1609trr_closed
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 2636277217
noncomputable def c1610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc3c4cf1f3c7cf000c303033c00f1
noncomputable def c1610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff038c03333f032cff4ffdfff4c0e
noncomputable def c1610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1610tl c1610tr
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1610t⟩
theorem c1610tl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tl.values = true := by
  decide +kernel
theorem c1610tr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tr.values = true := by
  decide +kernel
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1610tl c1610tr (by decide +kernel) c1610tl_closed c1610tr_closed
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 2764277217
noncomputable def c1611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03333f3fdc0c8c0ec3c703d00c0cf003c43fd
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1611t⟩
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  decide +kernel
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 2828277217
noncomputable def c1612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03333c003c0c8c0ec00f03d0ff40f100c0cf0c3c73fd
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1612t⟩
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  decide +kernel
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 3020277217
noncomputable def c1613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cccfcff7032303803dc0f40f100c0cf0c3c43fd
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1613t⟩
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  decide +kernel
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 3084277217
noncomputable def c1614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303d0ff4ff10fc73f1ffc7cf003c70f000c00f033c30f1
noncomputable def c1614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf333bcce300c00ec0380323ff7ffdc0c8c0e
noncomputable def c1614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1614tl c1614tr
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1614t⟩
theorem c1614tl_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tl.values = true := by
  decide +kernel
theorem c1614tr_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tr.values = true := by
  decide +kernel
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1614tl c1614tr (by decide +kernel) c1614tl_closed c1614tr_closed
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 3468277217
noncomputable def c1615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333cc0efff703230cf3fdc0f43fd03c403033c3cf0c3c4ffd
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1615t⟩
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  decide +kernel
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 3724277217
noncomputable def c1616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fdffc73f13fc703dc3c7cf003c70f000c00f033c03f1
noncomputable def c1616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fccec338cce30cf00e303b032fff403200380ce
noncomputable def c1616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1616tl c1616tr
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1616t⟩
theorem c1616tl_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616tl.values = true := by
  decide +kernel
theorem c1616tr_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616tr.values = true := by
  decide +kernel
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1616tl c1616tr (by decide +kernel) c1616tl_closed c1616tr_closed
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 3788277217
noncomputable def c1617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33cccf30cf03230380cf0ff403dc0f40f100c0cf0c3c73fd
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1617t⟩
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  decide +kernel
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 5196277217
noncomputable def c1618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f333f0323038003c3c43fd00c0cf003c73fd
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1618t⟩
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  decide +kernel
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 5644277217
noncomputable def c1619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc43fd0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c1619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff338003c03f00e30380323ff7ffdc0c8cce
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1619t⟩
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tl.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tr.values = true := by
  decide +kernel
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 5836277217
noncomputable def c1620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333f00f303c033c0c8c0ec0cc3fd03f70fd03c403030c0cf0c3c73fd
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1620t⟩
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  decide +kernel
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 6284277217
noncomputable def c1621tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1621tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbffd00cb0320ff73fdcfc4ff1ffc4ffd
noncomputable def c1621tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1621tll c1621tlr
noncomputable def c1621trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfceff3bcce0f3b3ce033b0ce003b00e3038cce
noncomputable def c1621trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccf003f00f033fccf
noncomputable def c1621tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1621trl c1621trr
noncomputable def c1621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1621tl c1621tr
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1621t⟩
theorem c1621tll_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tll.values = true := by
  decide +kernel
theorem c1621tlr_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tlr.values = true := by
  decide +kernel
theorem c1621tl_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1621tll c1621tlr (by decide +kernel) c1621tll_closed c1621tlr_closed
theorem c1621trl_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621trl.values = true := by
  decide +kernel
theorem c1621trr_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621trr.values = true := by
  decide +kernel
theorem c1621tr_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1621trl c1621trr (by decide +kernel) c1621trl_closed c1621trr_closed
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1621tl c1621tr (by decide +kernel) c1621tl_closed c1621tr_closed
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 7692277257
noncomputable def c1622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f03230380f100c0cf00c303fd
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1622t⟩
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  decide +kernel
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 7692277357
noncomputable def c1623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdc0c80310cc40f10c300cc00c0cf03fc03cc
noncomputable def c1623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0e3c38ccf33cb3f2ccc8f32c3c8ff2
noncomputable def c1623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1623tl c1623tr
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1623t⟩
theorem c1623tl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tl.values = true := by
  decide +kernel
theorem c1623tr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tr.values = true := by
  decide +kernel
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1623tl c1623tr (by decide +kernel) c1623tl_closed c1623tr_closed
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 7692277457
noncomputable def c1624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7f3c03c433c00c0cf0f3c0f3c
noncomputable def c1624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0e333f0320ff4ffdfff4c0e
noncomputable def c1624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1624tl c1624tr
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1624t⟩
theorem c1624tl_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tl.values = true := by
  decide +kernel
theorem c1624tr_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tr.values = true := by
  decide +kernel
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1624tl c1624tr (by decide +kernel) c1624tl_closed c1624tr_closed
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 9804277217
noncomputable def c1625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4f3dfcf40f100c0cf0f3c033d
noncomputable def c1625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcf3333fc0efff70323038cf3
noncomputable def c1625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1625tl c1625tr
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1625t⟩
theorem c1625tl_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tl.values = true := by
  decide +kernel
theorem c1625tr_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tr.values = true := by
  decide +kernel
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1625tl c1625tr (by decide +kernel) c1625tl_closed c1625tr_closed
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 11916277217
noncomputable def c1626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf3c3b3f23038003ccc83fdc0c8ff000c0cf003c70f2
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1626t⟩
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  decide +kernel
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 12044277217
noncomputable def c1627tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x838ca06f751d9bac80000000ca04b751d9bac855d403eeb22f7500fbac855d4766eb200553219ac8bdd4001eb22ea90007ac82dd4001eb2000000001800001041c6000028007aa855d4001eb20b7500fbac8
noncomputable def c1627tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbdeecdd6ea4b7bb375ba955eecdd6ea405bb375ba955ee7dd6ea6f7b9f75ba9baaecdd6ea6eab9f75ba9000b0cd6ea405b9f75ba955ee03d6ea405b80f5ba9baae03d6ea4b7b80f5ba9bdee03d6ea4b7b9f75ba9
noncomputable def c1627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1005461) c1627tll c1627tlr
noncomputable def c1627trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbaae001d55aea90007db2baa403b3708055320891ebdd4000247aea9000091e2aa47643288002c10750e0000c820e08002800050ebaa40000e0957500f5bc9bdd403d6f24055000038254a40000e09575000091e
noncomputable def c1627trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x780076570000764100c00000ec83fbdd4001e5baf7b9d9b5562dd4764259af7500ec96e2dee766d55957b80fb556bdee03ed55805bb21955655ee001d55af7b80075562dee03ed55957b9d9b556
noncomputable def c1627tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789066052950) c1627trl c1627trr
noncomputable def c1627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787322198985) c1627tl c1627tr
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1d9b01f6c864ec800ec6411041c0038000), (unpackWindows 12 3 5 0xbdeeabdcb7bdd57016f754af752aea2dd402a80028000), c1627t⟩
theorem c1627tll_closed : every (GhostNGram.checkLocal c1627M c1627S 2) c1627tll.values = true := by
  decide +kernel
theorem c1627tlr_closed : every (GhostNGram.checkLocal c1627M c1627S 2) c1627tlr.values = true := by
  decide +kernel
theorem c1627tl_closed : every (GhostNGram.checkLocal c1627M c1627S 2) c1627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1005461) c1627tll c1627tlr (by decide +kernel) c1627tll_closed c1627tlr_closed
theorem c1627trl_closed : every (GhostNGram.checkLocal c1627M c1627S 2) c1627trl.values = true := by
  decide +kernel
theorem c1627trr_closed : every (GhostNGram.checkLocal c1627M c1627S 2) c1627trr.values = true := by
  decide +kernel
theorem c1627tr_closed : every (GhostNGram.checkLocal c1627M c1627S 2) c1627tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789066052950) c1627trl c1627trr (by decide +kernel) c1627trl_closed c1627trr_closed
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 2) c1627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787322198985) c1627tl c1627tr (by decide +kernel) c1627tl_closed c1627tr_closed
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 12556277217
noncomputable def c1628tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810001048ca06f7500fbac82dd403eeb2157500fbac80154766eb815750007ac8bdd4001eb200028007aa80000000060000032091802dd4001eb22ea90007ac8
noncomputable def c1628tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xacdd6ea4b7500f5bc92dee7dd6ea557b9f75ba9bdee7dd6ea6f7b80f5ba9016e7dd6ea4b7b80f5ba9016e03d6ea6eab80f5ba955ee03d6ea6eab9f75ba9
noncomputable def c1628tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1005461) c1628tll c1628tlr
noncomputable def c1628trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbaa4001f6c8aac00ecdc2bdd4000247aea9000091e01547643098002800050e000ac82543aea90000382bdd403d6f24055000038254a40000e09575000091e
noncomputable def c1628trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b20fc0078007657bdd4001e5b8b7500ec96e0000764120d57b80fb556bdee03ed55af7b80075562dee001d55957b80075562dee03ed55805b9d9b556
noncomputable def c1628tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207132640598) c1628trl c1628trr
noncomputable def c1628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474516966345) c1628tl c1628tr
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x766c07d9d9001d8c8240038000), (unpackWindows 12 3 5 0xbdeeabdcb7bdd57016f754af752aea2dd402a80028000), c1628t⟩
theorem c1628tll_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tll.values = true := by
  decide +kernel
theorem c1628tlr_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tlr.values = true := by
  decide +kernel
theorem c1628tl_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1005461) c1628tll c1628tlr (by decide +kernel) c1628tll_closed c1628tlr_closed
theorem c1628trl_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628trl.values = true := by
  decide +kernel
theorem c1628trr_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628trr.values = true := by
  decide +kernel
theorem c1628tr_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207132640598) c1628trl c1628trr (by decide +kernel) c1628trl_closed c1628trr_closed
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474516966345) c1628tl c1628tr (by decide +kernel) c1628tl_closed c1628tr_closed
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 12684277217
noncomputable def c1629tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810000938ca04aa91d9bae055d403eeb22f7500fbac8baa4766eb82f750007ac82aa4001eb200028007aa800000000600000412718055d4001eb22ea90007ac8
noncomputable def c1629tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x553375bc955d4cdd6f2557500f5bc9bdee7dd6ea405500f5bc9bdd403d6f24aab9f75ba9baae7dd6ea557b80f5ba92aae03d6ea6eab80f5ba9bdee03d6ea557b9f75ba9
noncomputable def c1629tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1005461) c1629tll c1629tlr
noncomputable def c1629trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ea90007db254b003b3708055320991ebdd4000247aea9000091e2aa47643098002800050e000b049d439529000038201540000e0aea900003820000c824e09575000091e
noncomputable def c1629trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b20fc0078007657bdd4001e5b957500ec96e0000764120ef7b80fb5562aae766d55af7b8007556baae001d55957b800755655ee03ed55aeab9d9b556
noncomputable def c1629tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733231478102) c1629trl c1629trr
noncomputable def c1629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3261276314569) c1629tl c1629tr
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x3b3603ecec800ec6413049c0038000), (unpackWindows 11 3 5 0x17bdd57bdd572aaf7548aa95eea55d402a80028000), c1629t⟩
theorem c1629tll_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629tll.values = true := by
  decide +kernel
theorem c1629tlr_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629tlr.values = true := by
  decide +kernel
theorem c1629tl_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1005461) c1629tll c1629tlr (by decide +kernel) c1629tll_closed c1629tlr_closed
theorem c1629trl_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629trl.values = true := by
  decide +kernel
theorem c1629trr_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629trr.values = true := by
  decide +kernel
theorem c1629tr_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733231478102) c1629trl c1629trr (by decide +kernel) c1629trl_closed c1629trr_closed
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3261276314569) c1629tl c1629tr (by decide +kernel) c1629tl_closed c1629tr_closed
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 15436277217
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f4cf1f3c7cf000c303033c00f1
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333fcc0e3ff7ffdc0cbc0e
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 15564277217
noncomputable def c1631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc0efff7032f00fc3d0ff7cf000c0cf003c4ffd
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1631t⟩
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  decide +kernel
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 15628277217
noncomputable def c1632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7c3d0ff40f100c0cf0f3c30f1
noncomputable def c1632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333fc003fff7032303b003
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1632t⟩
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tl.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tr.values = true := by
  decide +kernel
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 15820277217
noncomputable def c1633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff303bffdc0cbc030ff4c3df0f7cf000c0cf003c4ffd
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1633t⟩
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  decide +kernel
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 15884277217
noncomputable def c1634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff03b032303bc033ff7c3d0ff7cf000c0cf003c7ffd
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1634t⟩
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  decide +kernel
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 16268277217
noncomputable def c1635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc0efff7032f0cfc3d0ff7cf000c0cf003c4ffd
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1635t⟩
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  decide +kernel
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 16524277217
noncomputable def c1636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc7c3d0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c1636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff333bccef0cf032c03bffdcff4ffd00c8c0e
noncomputable def c1636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1636tl c1636tr
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1636t⟩
theorem c1636tl_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tl.values = true := by
  decide +kernel
theorem c1636tr_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tr.values = true := by
  decide +kernel
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1636tl c1636tr (by decide +kernel) c1636tl_closed c1636tr_closed
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 16588277217
noncomputable def c1637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc0efff7032f0cfc3d0ff7cf000c0cf003c4ffd
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1637t⟩
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  decide +kernel
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 16652277217
noncomputable def c1638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffc0c8c0ef0383fd3ff7cf000c0cf003c7ffd
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1638t⟩
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  decide +kernel
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 17996277217
noncomputable def c1639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cf1f3c7cf000c303033c00f1
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc0efff7032303bc03
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1639t⟩
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tl.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 18636277217
noncomputable def c1640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fcc0efff7032f0cc3fd33f7cfdf3c0030f0c0cf003c4ffd
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1640t⟩
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  decide +kernel
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 20492277357
noncomputable def c1641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff33c8ff230380f10ff43cc00c0cf00cc7032
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1641t⟩
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  decide +kernel
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 24460277217
noncomputable def c1642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0f0cc3f33fc3fdc0c80f100c0cf003f4c0e
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1642t⟩
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  decide +kernel
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 24716277217
noncomputable def c1643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcf0ecfc8c0e0f0f3320ff70323fc00300cc0cf003c70f2
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1643t⟩
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  decide +kernel
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 24844277217
noncomputable def c1644tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x838ca065ad0007ac80154d8e6b2000000032812dd4001eb22f750007ac8000000006000004507180000a001eaa35750007ac8
noncomputable def c1644tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ea90000382000b1cd6ea552d00f5be901540000e0b57b80f5ba9016e03d6ea4b7b80f5ba9bdee03d6ea65ab80f5ba9
noncomputable def c1644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1005461) c1644tll c1644tlr
noncomputable def c1644trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x152d0007d3696b40002478055362891e2aa476c728af75000091e0000d8a0e08002800050e000b141d43b575000091e
noncomputable def c1644trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x780076d72dd476c65980001db1403000003b62fe5ab80075562dee001d55af7b8007556d5ee001d55805bb639556
noncomputable def c1644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206462496070) c1644trl c1644trr
noncomputable def c1644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3687497859970) c1644tl c1644tr
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd8e4ed880ed6c51141c0038000), (unpackWindows 14 3 5 0x25ad2a5a96afabdef7b96f7016f754b5755eea2dd402a80028000), c1644t⟩
theorem c1644tll_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644tll.values = true := by
  decide +kernel
theorem c1644tlr_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644tlr.values = true := by
  decide +kernel
theorem c1644tl_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1005461) c1644tll c1644tlr (by decide +kernel) c1644tll_closed c1644tlr_closed
theorem c1644trl_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644trl.values = true := by
  decide +kernel
theorem c1644trr_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644trr.values = true := by
  decide +kernel
theorem c1644tr_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206462496070) c1644trl c1644trr (by decide +kernel) c1644trl_closed c1644trr_closed
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3687497859970) c1644tl c1644tr (by decide +kernel) c1644tl_closed c1644tr_closed
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 25100277217
noncomputable def c1645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcffc0c83fd3ff40f100c0cf033f4c0e
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1645t⟩
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  decide +kernel
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 25356277217
noncomputable def c1646tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ea90000382563403d6fa40550000382d5ee03d6ea400000f5795bdee03d6ea71ab80f5ba90000000ca075750007ac8c6b4001eb200028007aa8000000006000003629180bdd4001eb200004523281
noncomputable def c1646tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b62fc00780076d7c6ae001d55af7b8007556d5ee001d5580001db14835634001f4db1ad000091e015476c709af75000091e000a0001438002b62950ed5d40002478aac00edd46
noncomputable def c1646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3687497859970) c1646tl c1646tr
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1db101dad8a40038000), (unpackWindows 11 3 5 0x18d6958d1558c6afabdef7beaeabdd402a80028000), c1646t⟩
theorem c1646tl_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646tl.values = true := by
  decide +kernel
theorem c1646tr_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646tr.values = true := by
  decide +kernel
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3687497859970) c1646tl c1646tr (by decide +kernel) c1646tl_closed c1646tr_closed
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 25484277217
noncomputable def c1647tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd6a40000e080550000382baa40000e0b1ab80f5ba9bdee03d6ea757b80f5ba9963403d6fa400024e3281c6b4001eb200000003281bdd4001eb2000000001800001149c6000028007aa8d5d4001eb2000000f5795
noncomputable def c1647tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x780076d7000076c520c00000ed8bfd5ee001d55952c00edd46bdee001d55b1ab80075562aa476c709b1ad000091e0154d8a647af75000091e000a0001438002c52750ed5d4000247a58d0007d36
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56791938) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xed880ed6c53149c0038000), (unpackWindows 12 3 5 0xc6b52c6952c6357d5ef7bdcaa96aeabdd402a80028000), c1647t⟩
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tl.values = true := by
  decide +kernel
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tr.values = true := by
  decide +kernel
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56791938) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 12293217
noncomputable def c1648tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x193980f19a19ce603c6684a8600f19a10001158ca0400000f1595432603c668593400078b89cd0001e2e000280078a0000000006000001e2b1804310001e2e00000003281
noncomputable def c1648tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x64e6001d11a7398007446015003c58b8a8600074464326001d1190c4000071e64d00001c78002800040e621c0000e0a6870000382000a78ad03a734000071e
noncomputable def c1648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579202) c1648tl c1648tr
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e278ac0038000), (unpackWindows 10 3 5 0x2739b273432654327343268431002a00028000), c1648t⟩
theorem c1648tl_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tl.values = true := by
  decide +kernel
theorem c1648tr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tr.values = true := by
  decide +kernel
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579202) c1648tl c1648tr (by decide +kernel) c1648tl_closed c1648tr_closed
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 12309217
noncomputable def c1649tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9ce603c66840540000382732603c668400000f1595439803c668593980f19a10000000ca0593400078b89cd0001e2e000280078a00000000060000045671807310001e2e00002ce3281
noncomputable def c1649tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x193980074469ce6001d1190e60007446015078adc78a8700f162e7326001d119cc4000071e64d00001c78002800040e9a1c0000e080001e2b382000b159d03a734000071e
noncomputable def c1649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1685506229122) c1649tl c1649tr
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf13c57159c0038000), (unpackWindows 11 3 5 0x139cd939b9932a1c87327343268731002a00028000), c1649t⟩
theorem c1649tl_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tl.values = true := by
  decide +kernel
theorem c1649tr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tr.values = true := by
  decide +kernel
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1685506229122) c1649tl c1649tr (by decide +kernel) c1649tl_closed c1649tr_closed
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 76317237
noncomputable def c1650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fdc0c8c0e03303cc00c0cf000300f1
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1650t⟩
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  decide +kernel
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 76317257
noncomputable def c1651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c330380c3c0c80fd0ff4c3203c43cc00c400c00c0cf0033003d
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1651t⟩
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  decide +kernel
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 76317277
noncomputable def c1652tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc403fd00fc433f13cfc430f000f30c0f0000c000f0f03c000f1
noncomputable def c1652tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0ce03f0c00ce0c338f0ce3003bc00ec00c8c03200038300e
noncomputable def c1652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1652tl c1652tr
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1652t⟩
theorem c1652tl_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652tl.values = true := by
  decide +kernel
theorem c1652tr_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652tr.values = true := by
  decide +kernel
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1652tl c1652tr (by decide +kernel) c1652tl_closed c1652tr_closed
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 76317337
noncomputable def c1653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33038f0ec3cb032cccb3f203c40cc0f30cf000c03303fc03fd
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1653t⟩
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  decide +kernel
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 76317357
noncomputable def c1654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383c3c0c8cf23fc833103c40cc00c0cf00f303fd
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1654t⟩
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  decide +kernel
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 76317377
noncomputable def c1655tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x551eadac82dd4001eb225750007ac8bdd4001eb2000400f583c000000006000005619180000a001eaa15250007ac8
noncomputable def c1655tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d5b5ba92dee03d6ea657b80f5ba9bdee03d6ea405b80f5ba900010c8ca0400000f5795baa403d6ea552b80f5ba9
noncomputable def c1655tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1655tll c1655tlr
noncomputable def c1655trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb7500f593695d4000247af75000091e00007ac3288002d61950e92a40000e0aea90000382000a0001439525000091e
noncomputable def c1655trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7abd00c05b9ead55601547ac259a57b8007556baa4001d55952b80075562dee001d55af7b8007556
noncomputable def c1655tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732561364674) c1655trl c1655trr
noncomputable def c1655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1655tl c1655tr
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b0c80f53d607ab40038000), (unpackWindows 13 3 5 0x5ef795ee5bdd52b80b7baa57baa57516ea549402a80028000), c1655t⟩
theorem c1655tll_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655tll.values = true := by
  decide +kernel
theorem c1655tlr_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655tlr.values = true := by
  decide +kernel
theorem c1655tl_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1655tll c1655tlr (by decide +kernel) c1655tll_closed c1655tlr_closed
theorem c1655trl_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655trl.values = true := by
  decide +kernel
theorem c1655trr_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655trr.values = true := by
  decide +kernel
theorem c1655tr_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732561364674) c1655trl c1655trr (by decide +kernel) c1655trl_closed c1655trr_closed
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1655tl c1655tr (by decide +kernel) c1655tl_closed c1655tr_closed
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 76317397
noncomputable def c1656tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc030f0cc3c0c0f0000c000f0c03c3c0f0
noncomputable def c1656tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c7c3cc003c703cc30fc3c3f000f30c3cc
noncomputable def c1656tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197616) c1656tlll c1656tllr
noncomputable def c1656tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc4f3f1fcfc433f1c0fc4c3f1f0fc733f1
noncomputable def c1656tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ff7fff100ff73ff133fc7cff10ffc4fff1
noncomputable def c1656tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c1656tlrl c1656tlrr
noncomputable def c1656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1656tll c1656tlr
noncomputable def c1656trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc038c00ef0038c032f0ff40032c00cb000e
noncomputable def c1656trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3833ceccf38f0cef033830cecc33bf0ce
noncomputable def c1656trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1656trll c1656trlr
noncomputable def c1656trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff0f3fc33ff0fcfc3c3f0ccfc30ff0fff03cfc0cff03f3c0c0f03c3c0ccf030fc0c0fc3
noncomputable def c1656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c1656trl c1656trr
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1656t⟩
theorem c1656tlll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlll.values = true := by
  decide +kernel
theorem c1656tllr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tllr.values = true := by
  decide +kernel
theorem c1656tll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197616) c1656tlll c1656tllr (by decide +kernel) c1656tlll_closed c1656tllr_closed
theorem c1656tlrl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlrl.values = true := by
  decide +kernel
theorem c1656tlrr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlrr.values = true := by
  decide +kernel
theorem c1656tlr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c1656tlrl c1656tlrr (by decide +kernel) c1656tlrl_closed c1656tlrr_closed
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1656tll c1656tlr (by decide +kernel) c1656tll_closed c1656tlr_closed
theorem c1656trll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trll.values = true := by
  decide +kernel
theorem c1656trlr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trlr.values = true := by
  decide +kernel
theorem c1656trl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1656trll c1656trlr (by decide +kernel) c1656trll_closed c1656trlr_closed
theorem c1656trr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trr.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c1656trl c1656trr (by decide +kernel) c1656trl_closed c1656trr_closed
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 76317477
noncomputable def c1657tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f1003c433f13cfc430f0000c0c0f0f03c003fc
noncomputable def c1657tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc30c338f0cefc33bc00ec00c8c03230038300e
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1657t⟩
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tl.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tr.values = true := by
  decide +kernel
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 76317537
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x65ee03d6ea6f7b80f5ba92a9803d6ea40005639281000003d5e554cb80f5ba9bdd4001eb214c50007ac865d4001eb200028007aa8000000006000001eb1ca0001003d62f00000003281
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x29eb156600007abd00d97b80075562a98001d5594cb8007556bdee001d559975000091ebdd40002478002800050e62a40000e0aea900003825314000247805500f5646
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7ac40038000), (unpackWindows 10 3 5 0x2f7bb2f7532e5532f7532ea531402a80028000), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 76317557
noncomputable def c1659tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c403f1f0ff303fc30ff000f1cc3c3c0f00c3c300f0000c000f0303c003fc
noncomputable def c1659tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc7fff10ffc4cff1f3fc73ff103fc4f3f1fcfc433f130fc7c3f1ccfc70ff1
noncomputable def c1659tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c1659tll c1659tlr
noncomputable def c1659trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33b30ce3033bc00e0c03bc0cec003b0032300cbc3fdc0ff4c3fd000c8c00e
noncomputable def c1659trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc3fff0c3fc333f0fcfc3cff0ff3ce03f0f33cefc33833ce3cf3b0fc3
noncomputable def c1659tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c1659trl c1659trr
noncomputable def c1659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1659tl c1659tr
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1659t⟩
theorem c1659tll_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659tll.values = true := by
  decide +kernel
theorem c1659tlr_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659tlr.values = true := by
  decide +kernel
theorem c1659tl_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c1659tll c1659tlr (by decide +kernel) c1659tll_closed c1659tlr_closed
theorem c1659trl_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659trl.values = true := by
  decide +kernel
theorem c1659trr_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659trr.values = true := by
  decide +kernel
theorem c1659tr_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c1659trl c1659trr (by decide +kernel) c1659trl_closed c1659trr_closed
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1659tl c1659tr (by decide +kernel) c1659tl_closed c1659tr_closed
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1660M : Machine 4 := unpackMachine4 76317577
noncomputable def c1660tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55000038265ee03d6ea6f7b80f5ba9549803d6ea40004723281000003d5e564cb80f5ba9bdd4001eb224c50007ac865d4001eb200028007aa8000000006000005639180001003d62f00000003281
noncomputable def c1660tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1547ac65980001eaf40365ee001d5595260007556932e001d55af7b800755600007ac7289975000091ebdd40002478002d63950ebaa40000e08002800050e93140002478aa900f5646
noncomputable def c1660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1694633034626) c1660tl c1660tr
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x563901ea7ac40038000), (unpackWindows 11 3 5 0x17bdd97bc9972aa4a932f7532ea931402a80028000), c1660t⟩
theorem c1660tl_closed : every (GhostNGram.checkLocal c1660M c1660S 2) c1660tl.values = true := by
  decide +kernel
theorem c1660tr_closed : every (GhostNGram.checkLocal c1660M c1660S 2) c1660tr.values = true := by
  decide +kernel
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 2) c1660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1694633034626) c1660tl c1660tr (by decide +kernel) c1660tl_closed c1660tr_closed
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 76317597
noncomputable def c1661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30ff703230383fc00c0cf003f00f1
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1661t⟩
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  decide +kernel
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 140317217
noncomputable def c1662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f03230380fd00c0cf003c43fd
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1662t⟩
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  decide +kernel
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 204317217
noncomputable def c1663tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff400320cfc4f3f1fcfc430f0003c4c0f0000c000f0f03c003f1
noncomputable def c1663tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ce03f0c30ce3c33bf0cef0038300e300c8000e3003800ce
noncomputable def c1663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1663tl c1663tr
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1663t⟩
theorem c1663tl_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tl.values = true := by
  decide +kernel
theorem c1663tr_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tr.values = true := by
  decide +kernel
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1663tl c1663tr (by decide +kernel) c1663tl_closed c1663tr_closed
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 7948317217
noncomputable def c1664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f0c0cf303b0f2cfc8f0ec0c80f10ff4cf000c03303fc3332
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1664t⟩
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  decide +kernel
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 10508317217
noncomputable def c1665tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32818554001e702b5500079c0015479e670150500079c0000000006000004dd7180000a001e6a0b5500079c0
noncomputable def c1665tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000382856a03ceaa6b5a80f3aa9000b3cceaa550a80f3aa9000003cda56aa800f3aa9016a03ceaa4b5a80f3aa9
noncomputable def c1665tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61747841) c1665tll c1665tlr
noncomputable def c1665trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aa8000754ead5400020780001e6eba22aa003cf2e9505000081eaaa00000e08002800050e000b375d43a155000081e
noncomputable def c1665trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1003cdcdcb5500f3866000079b500c05a9e7954e2d6a001d53a15a800754ead6a001d5380551e6e85e
noncomputable def c1665tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1445927613774) c1665trl c1665trr
noncomputable def c1665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244120413058) c1665tl c1665tr
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xf3ccdd701e679b80038000), (unpackWindows 13 3 5 0x56b5856a5ad550a80b5aaa15aaa15516aa541402a80028000), c1665t⟩
theorem c1665tll_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665tll.values = true := by
  decide +kernel
theorem c1665tlr_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665tlr.values = true := by
  decide +kernel
theorem c1665tl_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61747841) c1665tll c1665tlr (by decide +kernel) c1665tll_closed c1665tlr_closed
theorem c1665trl_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665trl.values = true := by
  decide +kernel
theorem c1665trr_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665trr.values = true := by
  decide +kernel
theorem c1665tr_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1445927613774) c1665trl c1665trr (by decide +kernel) c1665trl_closed c1665trr_closed
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244120413058) c1665tl c1665tr (by decide +kernel) c1665tl_closed c1665tr_closed
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 15628317217
noncomputable def c1666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ffc0c8c0e0f0ccfd0ff40f100c0cf030f4ffd
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1666t⟩
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  decide +kernel
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 16908317217
noncomputable def c1667tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4cf000c00f0c3c3cf0
noncomputable def c1667tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e00cb0320038ffdffc43fdcff7ffd
noncomputable def c1667tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1667tll c1667tlr
noncomputable def c1667trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf38fceff3bcce033b0ce33383ce
noncomputable def c1667trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ff3f0ffc303fc3ff
noncomputable def c1667tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c1667trl c1667trr
noncomputable def c1667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1667tl c1667tr
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1667t⟩
theorem c1667tll_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tll.values = true := by
  decide +kernel
theorem c1667tlr_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tlr.values = true := by
  decide +kernel
theorem c1667tl_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1667tll c1667tlr (by decide +kernel) c1667tll_closed c1667tlr_closed
theorem c1667trl_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667trl.values = true := by
  decide +kernel
theorem c1667trr_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667trr.values = true := by
  decide +kernel
theorem c1667tr_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c1667trl c1667trr (by decide +kernel) c1667trl_closed c1667trr_closed
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1667tl c1667tr (by decide +kernel) c1667tl_closed c1667tr_closed
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 20748317217
noncomputable def c1668tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ab003ceaa40550000382c56a03ceaa400000f3695ad6a03ceaa558a80f3aa90000000ca0715500079c05614001e70000280079a8000000006000001e6fba0ad54001e7000004df7281
noncomputable def c1668tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1e6d403001003cdedcaac000754ec56a001d53958a800754e000a79bd579585000081e015403cf0fab55000081ec2a00000e08002800050ec554000207ab5a800754e
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931315180418) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e679bc0038000), (unpackWindows 10 3 5 0xaac2b15c56b5ad558562aaad5402a80028000), c1668t⟩
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668tl.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668tr.values = true := by
  decide +kernel
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931315180418) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 23308317217
noncomputable def c1669tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2aa80000382543003ceaa40550000382c56a03ceaa400000f3695ad6a03ceaa618a80f3aa90000000ca0715500079c08614001e70000280079a8000000006000004df7180ad54001e7000003ee3281
noncomputable def c1669tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x79b500c00400f37b75430001d53b15a800754e862a001d5380551e6f85e2aa003cf0fa185000081e000079bee8ab55000081e000a0001438002cdf750ec554000207ab5a800754e
noncomputable def c1669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3343632040834) c1669tl c1669tr
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x4df701e679bc0038000), (unpackWindows 11 3 5 0xa86218ae2b5ad6a554218562aaad5402a80028000), c1669t⟩
theorem c1669tl_closed : every (GhostNGram.checkLocal c1669M c1669S 2) c1669tl.values = true := by
  decide +kernel
theorem c1669tr_closed : every (GhostNGram.checkLocal c1669M c1669S 2) c1669tr.values = true := by
  decide +kernel
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 2) c1669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3343632040834) c1669tl c1669tr (by decide +kernel) c1669tl_closed c1669tr_closed
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 396317217
noncomputable def c1670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e0f0f3f2cccb0f230380f10ff4cf000c03303fc3032
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1670t⟩
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  decide +kernel
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 460317237
noncomputable def c1671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e0f0ccf20ff70323fc83cc0cc400c00c0cf003300f1
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1671t⟩
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  decide +kernel
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 460317257
noncomputable def c1672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383c3c0c8cf23fc80f103f43cc00c0cf00cc43fd
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1672t⟩
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  decide +kernel
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 460317277
noncomputable def c1673tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff400323cfc403f10cfc7f3f103cc430f003f30c0f0000c000f0f03c000f1
noncomputable def c1673tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f380fc3fc33830ce3c33803ce0c038c00ef00383ff2300c833f20003800ce
noncomputable def c1673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1673tl c1673tr
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1673t⟩
theorem c1673tl_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tl.values = true := by
  decide +kernel
theorem c1673tr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tr.values = true := by
  decide +kernel
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1673tl c1673tr (by decide +kernel) c1673tl_closed c1673tr_closed
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 460317337
noncomputable def c1674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff433103c4ff000c033033c03cc
noncomputable def c1674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0e3c3b3f2cccb0f233c8ff2
noncomputable def c1674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1674tl c1674tr
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1674t⟩
theorem c1674tl_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tl.values = true := by
  decide +kernel
theorem c1674tr_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tr.values = true := by
  decide +kernel
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1674tl c1674tr (by decide +kernel) c1674tl_closed c1674tr_closed
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 460317357
noncomputable def c1675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0f0f03233c8ff20cc40f100c0cf00f303fd
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1675t⟩
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  decide +kernel
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 460317377
noncomputable def c1676tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca065950007bd0ce54001ef40055476dbd0000a001eea29250007bd0000000006000006dc7180000178edc50b950007bd0
noncomputable def c1676tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1540000e0a59c80f7ca9ce7203df2a4002edb7ca9017203df2a692c80f7ca9000178a0a0400000f7895a52403df2a4b9c80f7ca9
noncomputable def c1676tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59650689) c1676tll c1676tlr
noncomputable def c1676trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2e5578ee8db3950000a1e01551dba8780029ef1da2000bb71d43a9250000a1ecaa80000e08000476e382000a000143a5950000a1e
noncomputable def c1676trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ef1403ce72001d57805cc76d55ecaa87bc69b8b9c800755e552803de51a949000755ea4b2001d57a59c800755e
noncomputable def c1676tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732927604410) c1676trl c1676trr
noncomputable def c1676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519535190914) c1676tl c1676tr
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbc7603dcf78c76e8edbb71c0038000), (unpackWindows 15 3 5 0x19ce659c9739a4b202e554a6554a5259caa595172aa49402a80028000), c1676t⟩
theorem c1676tll_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676tll.values = true := by
  decide +kernel
theorem c1676tlr_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676tlr.values = true := by
  decide +kernel
theorem c1676tl_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59650689) c1676tll c1676tlr (by decide +kernel) c1676tll_closed c1676tlr_closed
theorem c1676trl_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676trl.values = true := by
  decide +kernel
theorem c1676trr_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676trr.values = true := by
  decide +kernel
theorem c1676tr_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732927604410) c1676trl c1676trr (by decide +kernel) c1676trl_closed c1676trr_closed
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519535190914) c1676tl c1676tr (by decide +kernel) c1676tl_closed c1676tr_closed
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 460317397
noncomputable def c1677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c833103c43fd03303cc00c0cf03fc0031
noncomputable def c1677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0e3c3830333cb3f2ccc8f32c3c8ff2
noncomputable def c1677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1677tl c1677tr
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1677t⟩
theorem c1677tl_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tl.values = true := by
  decide +kernel
theorem c1677tr_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tr.values = true := by
  decide +kernel
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1677tl c1677tr (by decide +kernel) c1677tl_closed c1677tr_closed
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 460317477
noncomputable def c1678tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbdee03d6ea40550000382942e03d6ea400000f57956ca003d6ea617b80f5ba90000000ca061750007ac8bdd4001eb200028007aa80000000060000055f96949414001eb2000055e8281
noncomputable def c1678tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x69eaf96600007abd00e17b80075566ca0001d55a50b8007556bdee001d55af75000091e000a7abf28a505000091ebaa40000e08002800050e85d400024780d900f583e
noncomputable def c1678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244388848514) c1678tl c1678tr
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7abc0038000), (unpackWindows 11 3 5 0x17bde17bca170364d940006deea85d528280028000), c1678t⟩
theorem c1678tl_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tl.values = true := by
  decide +kernel
theorem c1678tr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tr.values = true := by
  decide +kernel
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244388848514) c1678tl c1678tr (by decide +kernel) c1678tl_closed c1678tr_closed
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 460317537
noncomputable def c1679tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1540000e0a59c80f7ca9ce7203df2a594900f7ca9000178a0a0400000f7895a4b203df2a400000032819654001ef433950007bd0000a001eea0000000018000011dbc6000005e3b794a494001ef400006de3281
noncomputable def c1679tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ef1403ce72001d578aa61ef1a6ea4b2001d5794ca00f79466524001d57a59c800755e000a7bc768a5950000a1ece540002878002c76f50ecaa80000e08002800050ea49400028780555e3b63e
noncomputable def c1679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519535190914) c1679tl c1679tr
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f1d80f73de31dbc0038000), (unpackWindows 12 3 5 0xce732ce692ca994652455333954b2aa49402a80028000), c1679t⟩
theorem c1679tl_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tl.values = true := by
  decide +kernel
theorem c1679tr_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tr.values = true := by
  decide +kernel
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519535190914) c1679tl c1679tr (by decide +kernel) c1679tl_closed c1679tr_closed
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 460317557
noncomputable def c1680tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550000382967203df2a739c80f7ca9652403df2a4000476f281000003de25692c80f7ca90000000ca065950007bd0ce54001ef400028007ba8000000006000005e3b794a494001ef400005e28281
noncomputable def c1680tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1587bc69b80001ef14039672001d579949000755ea4b2001d57b39c800755e000b78ed8fb3950000a1e000a7bc768a9250000a1ecaa80000e08002800050e96540002878aca00f7946
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519535190914) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x5e3b01ee7bc40038000), (unpackWindows 11 3 5 0x19ce659cd2592b28ca48056672a965549280028000), c1680t⟩
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tl.values = true := by
  decide +kernel
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tr.values = true := by
  decide +kernel
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519535190914) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 460317577
noncomputable def c1681tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca065950007bd0ce54001ef400028007ba8000000006000006de7180000178ede529250007bd0
noncomputable def c1681tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x92a80000e0b39c80f7ca901540000e0a92c80f7ca9000178a0a0400000f7895652403df2a659c80f7ca9
noncomputable def c1681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63844993) c1681tll c1681tlr
noncomputable def c1681tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7bc500f39c800755e55187bc69ba92c800755ea32803de519949000755e9672001d5780029ef1da2ce540002878055476fa1ea4940002878000476f382000a0001438002ede750e96540002878aaa5e3b63e
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3481607865218) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x178ec07b9ef18edfb79c0038000), (unpackWindows 13 3 5 0x6739967349668ca15546524aa333954b2aa49402a80028000), c1681t⟩
theorem c1681tll_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tll.values = true := by
  decide +kernel
theorem c1681tlr_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tlr.values = true := by
  decide +kernel
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63844993) c1681tll c1681tlr (by decide +kernel) c1681tll_closed c1681tlr_closed
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tr.values = true := by
  decide +kernel
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3481607865218) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 460317597
noncomputable def c1682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0f0f03233c8ff20cc40f100c0cf00ff03fd
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1682t⟩
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  decide +kernel
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 524317217
noncomputable def c1683tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32817554001e702b5500079c0015536de7020e500079c0000000006000003507180000a001e6a0b5500079c0
noncomputable def c1683tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000382756a03ceaa6b5a80f3aa9000adbceaa60ea80f3aa9000003cda5550700f3aa9016a03ceaa4b5a80f3aa9
noncomputable def c1683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34484865) c1683tll c1683tlr
noncomputable def c1683trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa81e6dba27554000207ab55000081e015536a2078002b50750eaaa00000e080004da8382000a000143a0e5000081e
noncomputable def c1683trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x79b500c05acdb754e2d5479b6179d5a800754e541c001d53a0ea800754e2d6a001d53ab5a800754e
noncomputable def c1683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931316176694) c1683trl c1683trr
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969242506114) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x136dc0799e6d9b50d41c0038000), (unpackWindows 14 3 5 0x2b5abab52d6b075405ad550541d5aa9d5516aa839402a80028000), c1683t⟩
theorem c1683tll_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tll.values = true := by
  decide +kernel
theorem c1683tlr_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tlr.values = true := by
  decide +kernel
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34484865) c1683tll c1683tlr (by decide +kernel) c1683tll_closed c1683tlr_closed
theorem c1683trl_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683trl.values = true := by
  decide +kernel
theorem c1683trr_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683trr.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931316176694) c1683trl c1683trr (by decide +kernel) c1683trl_closed c1683trr_closed
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969242506114) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 588317217
noncomputable def c1684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3c33c3b3f23038003ccc83fdc0c8ff000c0cf003c70f2
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1684t⟩
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  decide +kernel
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 716317237
noncomputable def c1685tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f100ff7f3ccccf30f3cc003c4c0ccf033330f0000c030f0c003033cc
noncomputable def c1685tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fccc03230ff7c3fd0c038cff3
noncomputable def c1685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c1685tl c1685tr
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1685t⟩
theorem c1685tl_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tl.values = true := by
  decide +kernel
theorem c1685tr_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tr.values = true := by
  decide +kernel
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c1685tl c1685tr (by decide +kernel) c1685tl_closed c1685tr_closed
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 716317257
noncomputable def c1686tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc30333c0cc3c333300c000c030f0cc3c3f00c
noncomputable def c1686tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fdc00f7c03d303f7c0313cf33f3cc300c400f1
noncomputable def c1686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c1686tll c1686tlr
noncomputable def c1686trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f3303cfc0f33c3cf303230ff7c3fd300c8300e
noncomputable def c1686trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcc0ff3ccfccf3f3fcfcc3ff3
noncomputable def c1686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c1686trl c1686trr
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1686t⟩
theorem c1686tll_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tll.values = true := by
  decide +kernel
theorem c1686tlr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tlr.values = true := by
  decide +kernel
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c1686tll c1686tlr (by decide +kernel) c1686tll_closed c1686tlr_closed
theorem c1686trl_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686trl.values = true := by
  decide +kernel
theorem c1686trr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686trr.values = true := by
  decide +kernel
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c1686trl c1686trr (by decide +kernel) c1686trl_closed c1686trr_closed
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 716317277
noncomputable def c1687tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ccfcf3330f00cf3333cc303c3c0f0000c000f0c03c030f0
noncomputable def c1687tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fdc0ff733f13cfc7f3f130fc7c3f1c03c403f1c0fc433f1
noncomputable def c1687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1687tll c1687tlr
noncomputable def c1687trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0ce0c33bc00e0c038c0ce300cb000ef0ff40032c00c8c00e
noncomputable def c1687trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33c33bf0ce03fcfcff3
noncomputable def c1687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c1687trl c1687trr
noncomputable def c1687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1687tl c1687tr
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1687t⟩
theorem c1687tll_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tll.values = true := by
  decide +kernel
theorem c1687tlr_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tlr.values = true := by
  decide +kernel
theorem c1687tl_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1687tll c1687tlr (by decide +kernel) c1687tll_closed c1687tlr_closed
theorem c1687trl_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687trl.values = true := by
  decide +kernel
theorem c1687trr_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687trr.values = true := by
  decide +kernel
theorem c1687tr_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c1687trl c1687trr (by decide +kernel) c1687trl_closed c1687trr_closed
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1687tl c1687tr (by decide +kernel) c1687tl_closed c1687tr_closed
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 716317337
noncomputable def c1688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33038f0ec3cb032cccb3f203c4ccc3f30ff000c0cf00c303fd
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1688t⟩
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688t.values = true := by
  decide +kernel
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 716317357
noncomputable def c1689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3330fcc03c4c0c00c0cf03fc0f0c
noncomputable def c1689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33038f0e03cf0f20ff7032cccb3f2
noncomputable def c1689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1689tl c1689tr
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1689t⟩
theorem c1689tl_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tl.values = true := by
  decide +kernel
theorem c1689tr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tr.values = true := by
  decide +kernel
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1689tl c1689tr (by decide +kernel) c1689tl_closed c1689tr_closed
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 716317377
noncomputable def c1690tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55000038295ee03d6ea6f7b80f5ba92aa403d6ea400055b5281000003d5e5552b80f5ba900007ab6b825750007ac8bdd4001eb2000480f583c000000006000028007aa85494001eb200000003281
noncomputable def c1690tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa7ab55580001eaf48395ee001d558aa9000755654ae001d55af7b8007556015403d64daf75000091e00007ac3099525000091ebaa40000e08002800050e95d4000247800c00f56c2
noncomputable def c1690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519266755458) c1690tl c1690tr
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7ab40038000), (unpackWindows 10 3 5 0x2f7bcaf754ae554af754aea549402a80028000), c1690t⟩
theorem c1690tl_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690tl.values = true := by
  decide +kernel
theorem c1690tr_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690tr.values = true := by
  decide +kernel
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519266755458) c1690tl c1690tr (by decide +kernel) c1690tl_closed c1690tr_closed
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 716317477
noncomputable def c1691t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff33c33bf0cef003b0032300c8300efcfc400f13cfc430f0000c3c0f00cff003fd
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1691t⟩
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691t.values = true := by
  decide +kernel
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 716317537
noncomputable def c1692tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f7b80f5ba9632e03d6ea597b80f5ba9000003d5e54000000328100011c8ca054c600f5ba965d4001eb2000480f58bc6314001eb200001eb1ca4000000006000005639180000a001eaa2f750007ac8
noncomputable def c1692tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1547ac59980001eaf48365ee001d5594c60007556632e001d55af7b8007556bdd400024798c5000091e65d40002478002800050e62a40000e0aea90000382000b58e5438aa600f5646
noncomputable def c1692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1692tl c1692tr
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x563901ea7ac40038000), (unpackWindows 11 3 5 0x17bdd97bb19753185532f7532ea631402a80028000), c1692t⟩
theorem c1692tl_closed : every (GhostNGram.checkLocal c1692M c1692S 2) c1692tl.values = true := by
  decide +kernel
theorem c1692tr_closed : every (GhostNGram.checkLocal c1692M c1692S 2) c1692tr.values = true := by
  decide +kernel
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 2) c1692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1692tl c1692tr (by decide +kernel) c1692tl_closed c1692tr_closed
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 716317557
noncomputable def c1693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff70323038ffc00c0cf033f00f1
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1693t⟩
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  decide +kernel
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 716317577
noncomputable def c1694tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd000c8f3f100fc433f1fcfc430f00cff0c0f0000c000f0f03c000f1
noncomputable def c1694tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f380ff33c33bf0ce00f38300e00338c00e300c8000ef003830ce
noncomputable def c1694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1694tl c1694tr
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1694t⟩
theorem c1694tl_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tl.values = true := by
  decide +kernel
theorem c1694tr_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tr.values = true := by
  decide +kernel
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1694tl c1694tr (by decide +kernel) c1694tl_closed c1694tr_closed
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 8460317217
noncomputable def c1695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf0e0fcf3f2cccb0f23038ffd33f43fd3fc00300cc0cf003c7032
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1695t⟩
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  decide +kernel
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 11020317217
noncomputable def c1696tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1838ca06f750007ac8015557eeb2000000032819414001eb20b750007ac8000000006000003f07180000a001eaa21750007ac8
noncomputable def c1696tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000382bdee03d6ea4002bf75ba9001203d5ed4b7b80f5ba954a003d6ea405b80f5ba9942e03d6ea617b80f5ba9
noncomputable def c1696tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1005205) c1696tll c1696tlr
noncomputable def c1696trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ea900f583e85d4000247af75000091e015557e2478002bf0750ebaa40000e0800055f8382000a000143a505000091e
noncomputable def c1696trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1eafc272aa47abf788b751eaf96e00007ab520ef7b8007556942e001d558b7b800755685ee001d55805bd5fb556
noncomputable def c1696tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453846459734) c1696trl c1696trr
noncomputable def c1696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244388848514) c1696tl c1696tr
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x157eeafc00f53d5efc1c0038000), (unpackWindows 14 3 5 0x2f7bc2f72def285c05bdd5254a17baa17516ea941402a80028000), c1696t⟩
theorem c1696tll_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696tll.values = true := by
  decide +kernel
theorem c1696tlr_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696tlr.values = true := by
  decide +kernel
theorem c1696tl_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1005205) c1696tll c1696tlr (by decide +kernel) c1696tll_closed c1696tlr_closed
theorem c1696trl_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696trl.values = true := by
  decide +kernel
theorem c1696trr_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696trr.values = true := by
  decide +kernel
theorem c1696tr_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453846459734) c1696trl c1696trr (by decide +kernel) c1696trl_closed c1696trr_closed
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244388848514) c1696tl c1696tr (by decide +kernel) c1696tl_closed c1696tr_closed
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 12300317217
noncomputable def c1697tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x127abf7840550000382bdee03d6ea770b80f5ba985ee03d6ea400480f57b5000003d5a56f750007ac80000000ca077050007ac8000000006000028007aa885d4001eb213b800f5ba9
noncomputable def c1697tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55f848300007abf09ef7b8007556dc2e001d55a17b800755600007ab520ef75000091e027603d60fb705000091ebaa40000e08002800050e85d400024793b80007556
noncomputable def c1697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244388848514) c1697tl c1697tr
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7abc0038000), (unpackWindows 11 3 5 0x4eef7bc2f7dc2e9dc2f7542eadc1400240028000), c1697t⟩
theorem c1697tl_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tl.values = true := by
  decide +kernel
theorem c1697tr_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tr.values = true := by
  decide +kernel
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244388848514) c1697tl c1697tr (by decide +kernel) c1697tl_closed c1697tr_closed
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 21260317217
noncomputable def c1698tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550000382bdee03d6ea400480f57b5d42e03d6ea400000f569556a003d6ea617b80f5ba90000000ca061750007ac8bdd4001eb200028007aa80000000060000055f9180d414001eb200003f23281
noncomputable def c1698tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7ab520c0001eafca7bdee001d55b50b800755685ee001d5580551eafd662ab403d60fa175000091ebdd40002478002d5f950ebaa40000e08002800050ed41400024795a80007556
noncomputable def c1698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244388848514) c1698tl c1698tr
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x55f901ea7abc0038000), (unpackWindows 11 3 5 0x556af7bc2f7d42ead42f7542ead41402a80028000), c1698t⟩
theorem c1698tl_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tl.values = true := by
  decide +kernel
theorem c1698tr_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tr.values = true := by
  decide +kernel
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244388848514) c1698tl c1698tr (by decide +kernel) c1698tl_closed c1698tr_closed
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 23820317217
noncomputable def c1699tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x82a40000e0800480f57b501540000e0a17b80f5ba996a003d6ea750b80f5ba9bdee03d6ea400064e3281bdd4001eb200000003281d414001eb2000000001800000fc9c6000028007aa885d4001eb2000000f5695
noncomputable def c1699tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1eafca72aa47abf5980001ead48385ee001d55a5a80007556d42e001d55af7b8007556015557e647a175000091ebdd40002478002bf2750e000157e4e08002800050ed414000247952d00f583e
noncomputable def c1699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206461522818) c1699tl c1699tr
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2afc80f53d5efc9c0038000), (unpackWindows 12 3 5 0x54b57bde17bea172aa52d42f7542ead41402a80028000), c1699t⟩
theorem c1699tl_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tl.values = true := by
  decide +kernel
theorem c1699tr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tr.values = true := by
  decide +kernel
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206461522818) c1699tl c1699tr (by decide +kernel) c1699tl_closed c1699tr_closed
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 844317217
noncomputable def c1700tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f1c0fc730f0003c700f1303c3c0f0000c000f0c03c030f0
noncomputable def c1700tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x32c00cb03fd30ff7c3fd3cfc7f3f1f0fc433f1ccfc403fd
noncomputable def c1700tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1700tll c1700tlr
noncomputable def c1700trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0ce0cf3830cecc338f0ce0c038c0cec0038c00ef003bc0ce
noncomputable def c1700trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33cf3bf3ce03fcfcff3
noncomputable def c1700tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1700trl c1700trr
noncomputable def c1700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1700tl c1700tr
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1700t⟩
theorem c1700tll_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700tll.values = true := by
  decide +kernel
theorem c1700tlr_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700tlr.values = true := by
  decide +kernel
theorem c1700tl_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1700tll c1700tlr (by decide +kernel) c1700tll_closed c1700tlr_closed
theorem c1700trl_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700trl.values = true := by
  decide +kernel
theorem c1700trr_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700trr.values = true := by
  decide +kernel
theorem c1700tr_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1700trl c1700trr (by decide +kernel) c1700trl_closed c1700trr_closed
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1700tl c1700tr (by decide +kernel) c1700tl_closed c1700tr_closed
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 9868317217
noncomputable def c1701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33320cf43fdc0c80f100c0cf03fc003d
noncomputable def c1701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333c0f3cfc8c0e3c383f3
noncomputable def c1701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1701tl c1701tr
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1701t⟩
theorem c1701tl_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701tl.values = true := by
  decide +kernel
theorem c1701tr_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701tr.values = true := by
  decide +kernel
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1701tl c1701tr (by decide +kernel) c1701tl_closed c1701tr_closed
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 11148317217
noncomputable def c1702tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20a80000382ad6a03ceaa40550000382542a03ceaa400000f36952aa003ceaa615a80f3aa90000000ca06b5500079c0000079e676150500079c00000000060000280079a88554001e7000004f33281
noncomputable def c1702tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x79b520c00480f3737000a79e553a15a800754ead6a001d53805500f38662aa0001d5380001e6eb26002c03cf2ea155000081e000a0001439505000081ead54000207950a800754e
noncomputable def c1702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931315180418) c1702tl c1702tr
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3cf203cc0038000), (unpackWindows 10 3 5 0x2b5ac2b5542a5542b5542aa541402a80028000), c1702t⟩
theorem c1702tl_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tl.values = true := by
  decide +kernel
theorem c1702tr_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tr.values = true := by
  decide +kernel
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931315180418) c1702tl c1702tr (by decide +kernel) c1702tl_closed c1702tr_closed
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 16268317217
noncomputable def c1703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfffc0c8c0e0fcfcfd0ff40f100c0cf0f0f7ffd
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1703t⟩
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  decide +kernel
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 17548317217
noncomputable def c1704tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4cf000c00f0c3c3cf0
noncomputable def c1704tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e00cb0320038ffdffc43fdcff7ffd
noncomputable def c1704tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1704tll c1704tlr
noncomputable def c1704trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fce0f3b3ce3f38ccef0380cec33bcce
noncomputable def c1704trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffcfccff3ffcfcff
noncomputable def c1704tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1704trl c1704trr
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1704t⟩
theorem c1704tll_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tll.values = true := by
  decide +kernel
theorem c1704tlr_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tlr.values = true := by
  decide +kernel
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1704tll c1704tlr (by decide +kernel) c1704tll_closed c1704tlr_closed
theorem c1704trl_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704trl.values = true := by
  decide +kernel
theorem c1704trr_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704trr.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1704trl c1704trr (by decide +kernel) c1704trl_closed c1704trr_closed
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 23948317217
noncomputable def c1705tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x32c00cbf3f10cfc4f3f100ff430f0003c4c0f0000c000f0f03c003f1
noncomputable def c1705tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc33fffc33803ce03f3800ce0c33bc00e00038c00e0c038f0ce
noncomputable def c1705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1705tl c1705tr
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1705t⟩
theorem c1705tl_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tl.values = true := by
  decide +kernel
theorem c1705tr_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tr.values = true := by
  decide +kernel
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1705tl c1705tr (by decide +kernel) c1705tl_closed c1705tr_closed
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 1036317217
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xad6a03ceaa40550000382b3aa03ceaa400000f3695559c03ceaa5d5a80f3aa90000000ca05d5500079c0ad54001e70000280079a8000000006000004da9180b394001e7000003523281
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b5a800754e000079b520ecea800754e2aac03cdcd9567000754e756a001d539d55000081ead540002078002cda950eaaa00000e08002800050eb39400020780551e6db26
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969242506114) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf33cdb36a40038000), (unpackWindows 11 3 5 0x555ab5abab5b3aaab3ab553aaab39402a80028000), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969242506114) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 1100317217
noncomputable def c1707tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b5a80f3aa901540000e0acea80f3aa9000003cda54b6700f3aa9756a03ceaa6b5500079c00000000ca06ce500079c00000000060000280079a87554001e7000004da9281
noncomputable def c1707tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xad6a001d5380001e6d4832d9c001d53acea800754e756a001d53ab55000081e000a79b6c9ace5000081eaaa00000e08002800050e7554000207805b00f3736
noncomputable def c1707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969242506114) c1707tl c1707tr
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e679b40038000), (unpackWindows 10 3 5 0x5b56b5756b6754b6756aa755567280028000), c1707t⟩
theorem c1707tl_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tl.values = true := by
  decide +kernel
theorem c1707tr_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tr.values = true := by
  decide +kernel
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969242506114) c1707tl c1707tr (by decide +kernel) c1707tl_closed c1707tr_closed
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 1164317217
noncomputable def c1708tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ca80000382ad6a03ceaa40550000382b3aa03ceaa400000f3695859c03ceaa5d5a80f3aa90000000ca05d5500079c0ad54001e70000280079a8000000006000003527180b394001e70000024e3281
noncomputable def c1708tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xad6a001d5380001e6d483b3aa001d53950b00f3736859c001d539d5a800754e015536a6079d55000081ead540002078002b52750e000136a4e08002800050eb3940002078aa81e6db26
noncomputable def c1708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931315180418) c1708tl c1708tr
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x799e6d9b52d49c0038000), (unpackWindows 12 3 5 0x542d5ad5d5ad9d52aa10b3ab553aaab39402a80028000), c1708t⟩
theorem c1708tl_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tl.values = true := by
  decide +kernel
theorem c1708tr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tr.values = true := by
  decide +kernel
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931315180418) c1708tl c1708tr (by decide +kernel) c1708tl_closed c1708tr_closed
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 1228317217
noncomputable def c1709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f3c0c8c0e03c403033c03fd
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1709t⟩
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  decide +kernel
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 10316645257
noncomputable def c1710tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c800f1c03c4c032c0c30c30c000c0c00c00c330031
noncomputable def c1710tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc033cccc30f30c00cf0c30c0cc3c0cc8c3320c03b0cc3
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c1710t⟩
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tl.values = true := by
  decide +kernel
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tr.values = true := by
  decide +kernel
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 11596645257
noncomputable def c1711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb0323fc43f1cfc7ff103c700c00c70f000c00f000330f1
noncomputable def c1711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf330c0c3c30fcc33c0c303cc0cccec038c0ef33bf03
noncomputable def c1711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1711tl c1711tr
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1711t⟩
theorem c1711tl_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711tl.values = true := by
  decide +kernel
theorem c1711tr_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711tr.values = true := by
  decide +kernel
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1711tl c1711tr (by decide +kernel) c1711tl_closed c1711tr_closed
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 20556645257
noncomputable def c1712tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003100030c00c000c4c3f0000c003f0c0fc3c3f0
noncomputable def c1712tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc43ff1cffc4cff1c03c40ff1c3fc7cff1
noncomputable def c1712tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1712tll c1712tlr
noncomputable def c1712trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf38c0cef033b000e000c8c0320c0c8300e
noncomputable def c1712trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03ff30c3003ff00c33cf3bf3ce0030c30c3
noncomputable def c1712tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1712trl c1712trr
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1712t⟩
theorem c1712tll_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tll.values = true := by
  decide +kernel
theorem c1712tlr_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tlr.values = true := by
  decide +kernel
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1712tll c1712tlr (by decide +kernel) c1712tll_closed c1712tlr_closed
theorem c1712trl_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712trl.values = true := by
  decide +kernel
theorem c1712trr_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712trr.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1712trl c1712trr (by decide +kernel) c1712trl_closed c1712trr_closed
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 21836645257
noncomputable def c1713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff100c83f1cfc4ff100c40f100c000cc0330f1
noncomputable def c1713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff0c3330fcc3333bcce30cb00e30380c3
noncomputable def c1713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1713tl c1713tr
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1713t⟩
theorem c1713tl_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tl.values = true := by
  decide +kernel
theorem c1713tr_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tr.values = true := by
  decide +kernel
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1713tl c1713tr (by decide +kernel) c1713tl_closed c1713tr_closed
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 76709337
noncomputable def c1714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10c3330cc33000c00c0c303cc300c
noncomputable def c1714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc33c380c3330f0f2c0c8332ccc8c0e
noncomputable def c1714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1714tl c1714tr
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1714t⟩
theorem c1714tl_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tl.values = true := by
  decide +kernel
theorem c1714tr_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tr.values = true := by
  decide +kernel
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1714tl c1714tr (by decide +kernel) c1714tl_closed c1714tr_closed
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 76789337
noncomputable def c1715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc03c40ccc3303cc3cc300c00c0c300cc330c
noncomputable def c1715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cf0e330c3c30fcb3f2c0cb332c3c8c0e
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1715t⟩
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tl.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tr.values = true := by
  decide +kernel
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 76797337
noncomputable def c1716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cc300ccc330f3000c0c300cc300c
noncomputable def c1716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0cc0ec0cb332c3c8f0e
noncomputable def c1716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1716tl c1716tr
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1716t⟩
theorem c1716tl_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tl.values = true := by
  decide +kernel
theorem c1716tr_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tr.values = true := by
  decide +kernel
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1716tl c1716tr (by decide +kernel) c1716tl_closed c1716tr_closed
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 7756645357
noncomputable def c1717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc3203c4c313cc7032cf3330cc33300c00c03300c30031
noncomputable def c1717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cfc33c38cc3033f3f2ffcb0f23ccbf32f3c8c0e
noncomputable def c1717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1717tl c1717tr
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1717t⟩
theorem c1717tl_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tl.values = true := by
  decide +kernel
theorem c1717tr_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tr.values = true := by
  decide +kernel
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1717tl c1717tr (by decide +kernel) c1717tl_closed c1717tr_closed
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1718M : Machine 4 := unpackMachine4 20556645357
noncomputable def c1718tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe5d005bebc0054016faf02dd005bebc2f74016faf0017000020711cc000081c000000006000003d6f180000005bd8525cc000081c
noncomputable def c1718tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x397badf5ba1016eb7d6e84b7badf5ba1bdeeb7d6e840002dec281972405bebc000000032810000b78ca04002adf5ba1
noncomputable def c1718tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1222188137200) c1718tlll c1718tllr
noncomputable def c1718tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x47240000e0ae8e0010de1e4b800437840540000382e4b8b7d6f240028010de1972eb7d6e84a8e2df5bc9ba38b7d6f24a8e0010de1
noncomputable def c1718tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x392e016f92ee4b800024b8a8e016f92eba3805be4b8a8e000092e000a0001038002816f40e000af5bd03ae8e000092e
noncomputable def c1718tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2596576166786) c1718tlrl c1718tlrr
noncomputable def c1718tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1222905912225) c1718tll c1718tlr
noncomputable def c1718trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9724002f8faf74000be3ee5d0002f8f91c9000be3e000af5bd6c8054000be3eba38f5be4bb92e3d6f92e000a05bd6c8b74000be3e
noncomputable def c1718trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b816f456017600017091cd80005c2973600017091c92debe3e2dd0b7af8faf742debe3ee5d0b7af8fa5c92debe3e
noncomputable def c1718trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22596730430) c1718trll c1718trlr
noncomputable def c1718trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11cbbd6f4562deef5bd15af7bbd6f456e5eef5bd15a5cb816f456bdee05bd15b97b816f456472e05bd15805bbd6f456
noncomputable def c1718trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x392e000b7ef000a002dfbca8e000b7efba38002dfbee8e0007c4b0000b7ade5c0028007c232a38001f12f92e0007c4b
noncomputable def c1718trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2597311673430) c1718trrl c1718trrr
noncomputable def c1718tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789067527254) c1718trl c1718trr
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 725377022254) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x3d6f02deb7ac0058000), (unpackWindows 17 3 5 0x725cba3854725cba397e5ef7bdcb7b80b797248e4b9745ee82dd002a00028000), c1718t⟩
theorem c1718tlll_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tlll.values = true := by
  decide +kernel
theorem c1718tllr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tllr.values = true := by
  decide +kernel
theorem c1718tll_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1222188137200) c1718tlll c1718tllr (by decide +kernel) c1718tlll_closed c1718tllr_closed
theorem c1718tlrl_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tlrl.values = true := by
  decide +kernel
theorem c1718tlrr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tlrr.values = true := by
  decide +kernel
theorem c1718tlr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2596576166786) c1718tlrl c1718tlrr (by decide +kernel) c1718tlrl_closed c1718tlrr_closed
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1222905912225) c1718tll c1718tlr (by decide +kernel) c1718tll_closed c1718tlr_closed
theorem c1718trll_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718trll.values = true := by
  decide +kernel
theorem c1718trlr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718trlr.values = true := by
  decide +kernel
theorem c1718trl_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22596730430) c1718trll c1718trlr (by decide +kernel) c1718trll_closed c1718trlr_closed
theorem c1718trrl_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718trrl.values = true := by
  decide +kernel
theorem c1718trrr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718trrr.values = true := by
  decide +kernel
theorem c1718trr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2597311673430) c1718trrl c1718trrr (by decide +kernel) c1718trrl_closed c1718trrr_closed
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789067527254) c1718trl c1718trr (by decide +kernel) c1718trl_closed c1718trr_closed
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 725377022254) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 7756645377
noncomputable def c1719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc33f0cc0e3ccb0f23c38c3203c7032cc300300cc300cc333332
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1719t⟩
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  decide +kernel
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 9036645377
noncomputable def c1720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf3fc8c0e330f03230c833100c300c03c4cf2
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1720t⟩
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  decide +kernel
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 20556645377
noncomputable def c1721tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a240739d5116939ce72c2a240039d5005901ce75445a40001cb1169000e72c000000006000003aad18001640001c7116901ce72c
noncomputable def c1721tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x45a000396e805401d5b360150e756cd916800005ba01500000e08002800040e2a24e739d5000000032810001568ca04002baad40e
noncomputable def c1721tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23951370068) c1721tll c1721tlr
noncomputable def c1721trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a2c073a15805439ceaca2a2ce73ab28a8b000e8560150073ab28a8b01ceaca45a0e7396e8002800eaca2a2c003ab28002b9ceaca
noncomputable def c1721trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5439d595b2a2c072e50ca8b39cb9430150075656c002b9d592300000755a5c00039d5697000a001e48ca8b000b943
noncomputable def c1721tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724567910486) c1721trl c1721trr
noncomputable def c1721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1196150285754) c1721tl c1721tr
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xe7540eab9ce039c0039d568000), (unpackWindows 4 3 5 0x2a2c02a00028000), c1721t⟩
theorem c1721tll_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721tll.values = true := by
  decide +kernel
theorem c1721tlr_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721tlr.values = true := by
  decide +kernel
theorem c1721tl_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23951370068) c1721tll c1721tlr (by decide +kernel) c1721tll_closed c1721tlr_closed
theorem c1721trl_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721trl.values = true := by
  decide +kernel
theorem c1721trr_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721trr.values = true := by
  decide +kernel
theorem c1721tr_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724567910486) c1721trl c1721trr (by decide +kernel) c1721trl_closed c1721trr_closed
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1196150285754) c1721tl c1721tr (by decide +kernel) c1721tl_closed c1721tr_closed
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 21836645377
noncomputable def c1722t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30c00ff0c338c00e0c038c0c3300c803f1c00c8c00c000c3000c003c43032
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1722t⟩
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722t.values = true := by
  decide +kernel
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 76717437
noncomputable def c1723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cd3fc43f1cfc7ff103c403cc0f00f000c0c30c3c30f1
noncomputable def c1723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30c0c33c0ff03c30fcce0c0cc0ec0cb00e333b303
noncomputable def c1723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1723tl c1723tr
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1723t⟩
theorem c1723tl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tl.values = true := by
  decide +kernel
theorem c1723tr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tr.values = true := by
  decide +kernel
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1723tl c1723tr (by decide +kernel) c1723tl_closed c1723tr_closed
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 7756645457
noncomputable def c1724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fcf0c3103c733c00c303c0cf0f3c
noncomputable def c1724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf330fcc3333cc0ef3c7032f0cbc0e
noncomputable def c1724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1724tl c1724tr
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1724t⟩
theorem c1724tl_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tl.values = true := by
  decide +kernel
theorem c1724tr_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tr.values = true := by
  decide +kernel
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1724tl c1724tr (by decide +kernel) c1724tl_closed c1724tr_closed
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 23116645457
noncomputable def c1725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c3c4032c0c8c3100c003cc0f00f1
noncomputable def c1725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ff0c3330f3ce30380ce0f380c3
noncomputable def c1725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1725tl c1725tr
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1725t⟩
theorem c1725tl_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tl.values = true := by
  decide +kernel
theorem c1725tr_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tr.values = true := by
  decide +kernel
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1725tl c1725tr (by decide +kernel) c1725tl_closed c1725tr_closed
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 21836645477
noncomputable def c1726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb3f13fc7ff103c70f100c003cc0f03f1
noncomputable def c1726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fccc3f30c0fff3380c3c038c0e333b0c3
noncomputable def c1726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1726tl c1726tr
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1726t⟩
theorem c1726tl_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tl.values = true := by
  decide +kernel
theorem c1726tr_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tr.values = true := by
  decide +kernel
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1726tl c1726tr (by decide +kernel) c1726tl_closed c1726tr_closed
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 76709537
noncomputable def c1727tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6554004f362b550013cd8000a004f3614c50013cd82d54004f3600044f2e99c0001974f2818ab000099c0000000060005b000099caaac0002670aab02799c4
noncomputable def c1727tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2e679aa901540000e08b5a8279aa9656a09e6aa6b5a8279aa9aa9809e6aa405a8279aa90000000ca040003a79281000009e5c554ca8279aa9
noncomputable def c1727tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22900063448) c1727tll c1727tlr
noncomputable def c1727trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2aa60013566532a004d59ab55000064e01553cb9938b55027964e2a9809e62e94c5000064eaa980000e080004f2e382000a0001439955000064e
noncomputable def c1727trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b550007b3301553cc6ccd4c50007b332d54001eccd9550007b33016b3ccd59800065c7403656a004d59ab5a8013566000b974d5980028007b2b
noncomputable def c1727tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780207732070) c1727trl c1727trr
noncomputable def c1727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1693827728258) c1727tl c1727tr
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x13ccf33cba6004e7970000), (unpackWindows 13 3 5 0x56b5656a5ad54ca80b5aa995aa995516aa531402a80028000), c1727t⟩
theorem c1727tll_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tll.values = true := by
  decide +kernel
theorem c1727tlr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tlr.values = true := by
  decide +kernel
theorem c1727tl_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22900063448) c1727tll c1727tlr (by decide +kernel) c1727tll_closed c1727tlr_closed
theorem c1727trl_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727trl.values = true := by
  decide +kernel
theorem c1727trr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727trr.values = true := by
  decide +kernel
theorem c1727tr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780207732070) c1727trl c1727trr (by decide +kernel) c1727trl_closed c1727trr_closed
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1693827728258) c1727tl c1727tr (by decide +kernel) c1727tl_closed c1727tr_closed
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 76717537
noncomputable def c1728tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03c4c03c003c4003c30fc3c3f0c00f003f00c3c330f0303c00030003c300f0f03c303f0
noncomputable def c1728tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf34fff1fffc43ff133fc7cff1cffc40ff13cfc7f3f10cfc703f130fc7c3f1ccfc70ff1
noncomputable def c1728tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1728tll c1728tlr
noncomputable def c1728trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf38f0cefc33830ce3033bc0cecc33bc00ec0038c00ec00c8c3cdf0f340032300c8300e
noncomputable def c1728trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc30fc0c30c30f00c3ffc0c00c33030f3f03f3c0c3f03c3c0cf3cefcf380f0333c0cff03
noncomputable def c1728tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1728trl c1728trr
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1728t⟩
theorem c1728tll_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tll.values = true := by
  decide +kernel
theorem c1728tlr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tlr.values = true := by
  decide +kernel
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1728tll c1728tlr (by decide +kernel) c1728tll_closed c1728tlr_closed
theorem c1728trl_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728trl.values = true := by
  decide +kernel
theorem c1728trr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728trr.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1728trl c1728trr (by decide +kernel) c1728trl_closed c1728trr_closed
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 76789537
noncomputable def c1729tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21550013cd8000197cf2800028013cd86414004f362aab000099c0000000060005b000099c82ac00026700044f2f99c
noncomputable def c1729tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1540000e0a15a8279aa9ad6a09e6aa54c80279aa90000000ca040003e79281000009e5e5590a8279aa9
noncomputable def c1729tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2977754594520) c1729tll c1729tlr
noncomputable def c1729trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14c800135668554000193ab55000064e01553cbd938aa6027983eaa980000e080004f2f382000a0001439905000064e
noncomputable def c1729trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad54001eccd9050007b338554001eccc00065e7403856a004d59ab5a8013566000b97cd5980028007b2b
noncomputable def c1729tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1720805569894) c1729trl c1729trr
noncomputable def c1729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2243583542146) c1729tl c1729tr
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x279cbe6004e7978000), (unpackWindows 11 3 5 0x15ad615ab21553205532b5542aa641402a80028000), c1729t⟩
theorem c1729tll_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729tll.values = true := by
  decide +kernel
theorem c1729tlr_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729tlr.values = true := by
  decide +kernel
theorem c1729tl_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2977754594520) c1729tll c1729tlr (by decide +kernel) c1729tll_closed c1729tlr_closed
theorem c1729trl_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729trl.values = true := by
  decide +kernel
theorem c1729trr_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729trr.values = true := by
  decide +kernel
theorem c1729tr_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1720805569894) c1729trl c1729trr (by decide +kernel) c1729trl_closed c1729trr_closed
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 2) c1729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2243583542146) c1729tl c1729tr (by decide +kernel) c1729tl_closed c1729tr_closed
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 76797537
noncomputable def c1730tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5314004f36000402798bc000a004f362aab000099c0000000060005b000099c62ac00026700004f31ca0
noncomputable def c1730tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad6a09e6aa54ca8279aa9656a09e6aa40000279795ad54004f3600000003281000198e4a04aa60279aa9
noncomputable def c1730tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1740804013272) c1730tll c1730tlr
noncomputable def c1730trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb3cc5599955000064ead540001938055027964662980000e0aaa60000382000a00014394c5000064e
noncomputable def c1730trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad54001eccd4c50007b336554001eccc0004f2f403532a004d59995a8013566ad6a004d5980028007b2b
noncomputable def c1730tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731755132262) c1730trl c1730trr
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x4f2004e7988000), (unpackWindows 10 3 5 0x2b5ab2b5532a5532b5532aa531402a80028000), c1730t⟩
theorem c1730tll_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tll.values = true := by
  decide +kernel
theorem c1730tlr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tlr.values = true := by
  decide +kernel
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1740804013272) c1730tll c1730tlr (by decide +kernel) c1730tll_closed c1730tlr_closed
theorem c1730trl_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730trl.values = true := by
  decide +kernel
theorem c1730trr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730trr.values = true := by
  decide +kernel
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731755132262) c1730trl c1730trr (by decide +kernel) c1730trl_closed c1730trr_closed
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 7756645577
noncomputable def c1731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332cff00f1c0cb33c00c0330c0f30fc
noncomputable def c1731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc33f0cc0e33cb3f23fc8f0e
noncomputable def c1731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1731tl c1731tr
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1731t⟩
theorem c1731tl_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tl.values = true := by
  decide +kernel
theorem c1731tr_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tr.values = true := by
  decide +kernel
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1731tl c1731tr (by decide +kernel) c1731tl_closed c1731tr_closed
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 9036645577
noncomputable def c1732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff23038cc303c703200c303c0cc4cf2
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1732t⟩
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  decide +kernel
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 20556645577
noncomputable def c1733tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x45a4003df514a9000f7d482a4003df52d09000f7d452a40001e720a9000079c000000006000003ead18001640001e72d09000079c
noncomputable def c1733tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb424f7bdf50a893def7d452a4f7bdf520a93def7d4b42407bdf5116901ef7d42a2407bdf514a901ef7d482a407bdf500593def7d4
noncomputable def c1733tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23892785108) c1733tlll c1733tllr
noncomputable def c1733tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150f7d6cd8002800040e000afab503805401f5b3652940000e0a0a500003820000000ca0400055a328101500000e0ad050000382
noncomputable def c1733tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb41407bd4f9168000f53e529407bd4fa0a501ef53e5294003d4fa0a5000f53e829400014fad05000053e45a000014fad05000f53e
noncomputable def c1733tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1418681386302) c1733tlrl c1733tlrr
noncomputable def c1733tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1196481771476) c1733tll c1733tlr
noncomputable def c1733trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x529407beb2a0a5000facab414003eb29168000faca45a0f7bd4f8002800faca5294f7bd4fa0a53def53eb414f7bd4f94a5000faca
noncomputable def c1733trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a2cf7beb2a0a53defacab414f7beb291683defaca000af7beb280543defacab41407beb2916801efaca2a2c07beb294a53defaca
noncomputable def c1733trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2243317136074) c1733trll c1733trlr
noncomputable def c1733trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x45a0001e4ad4a5000792b8294001e4aed05000792b0000f7d5a5c00280079232a2c07be158a8b3def856000007d5a5c002bdf5923
noncomputable def c1733trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150f7d656d1683df592b2a2c07d650ca8b3df59435294f7d64ae0a53df592b829407d64aed0501f592b45a007d64aed053df592b
noncomputable def c1733trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1418683439403) c1733trrl c1733trrr
noncomputable def c1733tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724507359318) c1733trl c1733trr
noncomputable def c1733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1196150420798) c1733tl c1733tr
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xf7d40fabdef03de003df568000), (unpackWindows 8 3 5 0x2a2c8b42d05414a529402a00028000), c1733t⟩
theorem c1733tlll_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tlll.values = true := by
  decide +kernel
theorem c1733tllr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tllr.values = true := by
  decide +kernel
theorem c1733tll_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23892785108) c1733tlll c1733tllr (by decide +kernel) c1733tlll_closed c1733tllr_closed
theorem c1733tlrl_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tlrl.values = true := by
  decide +kernel
theorem c1733tlrr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tlrr.values = true := by
  decide +kernel
theorem c1733tlr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1418681386302) c1733tlrl c1733tlrr (by decide +kernel) c1733tlrl_closed c1733tlrr_closed
theorem c1733tl_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1196481771476) c1733tll c1733tlr (by decide +kernel) c1733tll_closed c1733tlr_closed
theorem c1733trll_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733trll.values = true := by
  decide +kernel
theorem c1733trlr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733trlr.values = true := by
  decide +kernel
theorem c1733trl_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2243317136074) c1733trll c1733trlr (by decide +kernel) c1733trll_closed c1733trlr_closed
theorem c1733trrl_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733trrl.values = true := by
  decide +kernel
theorem c1733trrr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733trrr.values = true := by
  decide +kernel
theorem c1733trr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1418683439403) c1733trrl c1733trrr (by decide +kernel) c1733trrl_closed c1733trrr_closed
theorem c1733tr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724507359318) c1733trl c1733trr (by decide +kernel) c1733trl_closed c1733trr_closed
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1196150420798) c1733tl c1733tr (by decide +kernel) c1733tl_closed c1733tr_closed
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 21836645577
noncomputable def c1734tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16407bdf520a9000f7d4b424003df50b69000f7d482a40001e72d09000079c00000000600059000079c52a40001e714a9000f7d4
noncomputable def c1734tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x328182a4f7bdf52d093def7d42da4f7bdf500593def7d482a407bdf52d0901ef7d42da407bdf514a93def7d4
noncomputable def c1734tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1419757156308) c1734tlll c1734tllr
noncomputable def c1734tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20a5000053e000a07d6cd8002bdf5b36529400014fad05000038201500000e094a5000038282940000e08002800040e
noncomputable def c1734tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb6801ef53e529407bd4fa0a501ef53eb41407bd4fad05000f53e2da000014f94a5000f53e8294003d4f8b68000f53e
noncomputable def c1734tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3093718631742) c1734tlrl c1734tlrr
noncomputable def c1734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65720961) c1734tll c1734tlr
noncomputable def c1734trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x829407beb2ad05000faca2da0003eb294a501efaca000a003eb294a5000faca8294f7bd4fad053def53e2da0f7bd4fa0a5000faca
noncomputable def c1734trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b000f856b414f7beb28b683defaca016cf7beb294a53defaca2da007beb2805b01efaca000af7beb2a0a53defaca
noncomputable def c1734trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3093720660682) c1734trll c1734trlr
noncomputable def c1734trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14a501f592b8294001e4aed05000792b2da0001e4ac0028007923016cf7be15800001f56970000f7d5a5d4a5000792b
noncomputable def c1734trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2bdf595b2da0f7d64ac05b01f5943016cf7d650e0a53df592bb41407d64acb6801f592b5294f7d64aed053df592b
noncomputable def c1734trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2243317160235) c1734trrl c1734trrr
noncomputable def c1734tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24429656150) c1734trl c1734trr
noncomputable def c1734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1418746328382) c1734tl c1734tr
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1efa81f57bde07bc0078000), (unpackWindows 7 3 5 0x2d8b685a0a8294a5280028000), c1734t⟩
theorem c1734tlll_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734tlll.values = true := by
  decide +kernel
theorem c1734tllr_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734tllr.values = true := by
  decide +kernel
theorem c1734tll_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1419757156308) c1734tlll c1734tllr (by decide +kernel) c1734tlll_closed c1734tllr_closed
theorem c1734tlrl_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734tlrl.values = true := by
  decide +kernel
theorem c1734tlrr_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734tlrr.values = true := by
  decide +kernel
theorem c1734tlr_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3093718631742) c1734tlrl c1734tlrr (by decide +kernel) c1734tlrl_closed c1734tlrr_closed
theorem c1734tl_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65720961) c1734tll c1734tlr (by decide +kernel) c1734tll_closed c1734tlr_closed
theorem c1734trll_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734trll.values = true := by
  decide +kernel
theorem c1734trlr_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734trlr.values = true := by
  decide +kernel
theorem c1734trl_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3093720660682) c1734trll c1734trlr (by decide +kernel) c1734trll_closed c1734trlr_closed
theorem c1734trrl_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734trrl.values = true := by
  decide +kernel
theorem c1734trrr_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734trrr.values = true := by
  decide +kernel
theorem c1734trr_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2243317160235) c1734trrl c1734trrr (by decide +kernel) c1734trrl_closed c1734trrr_closed
theorem c1734tr_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24429656150) c1734trl c1734trr (by decide +kernel) c1734trl_closed c1734trr_closed
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1418746328382) c1734tl c1734tr (by decide +kernel) c1734tl_closed c1734tr_closed
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 7820661217
noncomputable def c1735tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30d003700df3c70f133c43f10cc7f3000c733000c03303cc00f1
noncomputable def c1735tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f2ccc8c320cc8f3200c83cdcf34ccd03370cdf337032
noncomputable def c1735tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1735tll c1735tlr
noncomputable def c1735trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc338ccefc3b30e3c380cef03b00e3038ff20fcb3f2003830e
noncomputable def c1735trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033cfc3ff0f0cf0f0ccc3f30c0c3cf38fcec30f3c3
noncomputable def c1735tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1735trl c1735trr
noncomputable def c1735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1735tl c1735tr
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1735t⟩
theorem c1735tll_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tll.values = true := by
  decide +kernel
theorem c1735tlr_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tlr.values = true := by
  decide +kernel
theorem c1735tl_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1735tll c1735tlr (by decide +kernel) c1735tll_closed c1735tlr_closed
theorem c1735trl_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735trl.values = true := by
  decide +kernel
theorem c1735trr_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735trr.values = true := by
  decide +kernel
theorem c1735tr_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1735trl c1735trr (by decide +kernel) c1735trl_closed c1735trr_closed
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1735tl c1735tr (by decide +kernel) c1735tl_closed c1735tr_closed
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 20620661217
noncomputable def c1736tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f13fc3ff000c03f0cfc0031
noncomputable def c1736tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f340cdffc400dc0370cd
noncomputable def c1736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1736tll c1736tlr
noncomputable def c1736trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce033b0ce333b00ec0c8c320038c0e
noncomputable def c1736trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff330fcc303fc0c3cf38fceff3b0c3
noncomputable def c1736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1736trl c1736trr
noncomputable def c1736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1736tl c1736tr
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1736t⟩
theorem c1736tll_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tll.values = true := by
  decide +kernel
theorem c1736tlr_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tlr.values = true := by
  decide +kernel
theorem c1736tl_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1736tll c1736tlr (by decide +kernel) c1736tll_closed c1736tlr_closed
theorem c1736trl_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736trl.values = true := by
  decide +kernel
theorem c1736trr_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736trr.values = true := by
  decide +kernel
theorem c1736tr_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1736trl c1736trr (by decide +kernel) c1736trl_closed c1736trr_closed
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1736tl c1736tr (by decide +kernel) c1736tl_closed c1736tr_closed
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 7820677217
noncomputable def c1737tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc3c3000c303030c0330
noncomputable def c1737tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0343f10034cf10cc40f1c3c7cf1
noncomputable def c1737tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1737tlll c1737tllr
noncomputable def c1737tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c80f2c3cb33230c83323cc80320f373cd333730d03370cdf337032
noncomputable def c1737tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1737tll c1737tlr
noncomputable def c1737trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3bc0e0c3b00ecfc8ff20038c0e
noncomputable def c1737trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ce3f38ccefc380cec3383ce
noncomputable def c1737trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1737trll c1737trlr
noncomputable def c1737trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f30fc03c30f033ffc3cf0cfc3f30c0c3c30ccc30f0c00f
noncomputable def c1737tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1737trl c1737trr
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1737t⟩
theorem c1737tlll_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tlll.values = true := by
  decide +kernel
theorem c1737tllr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tllr.values = true := by
  decide +kernel
theorem c1737tll_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1737tlll c1737tllr (by decide +kernel) c1737tlll_closed c1737tllr_closed
theorem c1737tlr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tlr.values = true := by
  decide +kernel
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1737tll c1737tlr (by decide +kernel) c1737tll_closed c1737tlr_closed
theorem c1737trll_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737trll.values = true := by
  decide +kernel
theorem c1737trlr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737trlr.values = true := by
  decide +kernel
theorem c1737trl_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1737trll c1737trlr (by decide +kernel) c1737trll_closed c1737trlr_closed
theorem c1737trr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737trr.values = true := by
  decide +kernel
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1737trl c1737trr (by decide +kernel) c1737trl_closed c1737trr_closed
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 20620677217
noncomputable def c1738tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f13fc3ff000c03f0cfc0031
noncomputable def c1738tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323f37fcd00c83cdffc400dc0373cd
noncomputable def c1738tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1738tll c1738tlr
noncomputable def c1738trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3bcce0f3b3ce033b0ce003b00e3038cce
noncomputable def c1738trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffccc3000c0c3c30fcc3
noncomputable def c1738tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1738trl c1738trr
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1738t⟩
theorem c1738tll_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tll.values = true := by
  decide +kernel
theorem c1738tlr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tlr.values = true := by
  decide +kernel
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1738tll c1738tlr (by decide +kernel) c1738tll_closed c1738tlr_closed
theorem c1738trl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738trl.values = true := by
  decide +kernel
theorem c1738trr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738trr.values = true := by
  decide +kernel
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1738trl c1738trr (by decide +kernel) c1738trl_closed c1738trr_closed
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 140693217
noncomputable def c1739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0cf0e330f0f2c0cb33230380cdc03730d3cc003030c033003c70cd
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1739t⟩
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739t.values = true := by
  decide +kernel
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 7820709217
noncomputable def c1740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc33f0cc0e3ccb0f23c38c32c337032c0340300cc00f1cc37332
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1740t⟩
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  decide +kernel
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 20620709217
noncomputable def c1741tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a240039d55169000e73545a40739cd516939ce7350001558ca04059000071d000000006000003aab1800000000ca051690000735
noncomputable def c1741tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x45a00039ae805401d5b2e0150e756cb916800006ba01500000e08002800040e2a240739d5405939ce7552a24e739d54002baab40e
noncomputable def c1741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23892649813) c1741tll c1741tlr
noncomputable def c1741trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a2c073a15805439ceaca2a2ce73ab28a8b000e8560150073ab28a8b01ceaca45a0e739ae8002800eaca2a2c003ab28002b9ceaca
noncomputable def c1741trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5439d595b2a2c073650ca8b39cd9430150075656c002b9d59230000075565c00039d5597000a001e48ca8b000d943
noncomputable def c1741tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724567910486) c1741trl c1741trr
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1196150286010) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xe7540eab9ce039c0039d558000), (unpackWindows 4 3 5 0x2a2c02a00028000), c1741t⟩
theorem c1741tll_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tll.values = true := by
  decide +kernel
theorem c1741tlr_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tlr.values = true := by
  decide +kernel
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23892649813) c1741tll c1741tlr (by decide +kernel) c1741tll_closed c1741tlr_closed
theorem c1741trl_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741trl.values = true := by
  decide +kernel
theorem c1741trr_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741trr.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724567910486) c1741trl c1741trr (by decide +kernel) c1741trl_closed c1741trr_closed
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1196150286010) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 7820717217
noncomputable def c1742tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f2300cb303203334c00d30334cccd033c400f1303c73330000c03330300c4ccf1
noncomputable def c1742tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf0cc0cfcc30f33030c30c33c300c0c3003cc00c330e0c03b300eccc383303
noncomputable def c1742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c1742tl c1742tr
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1742t⟩
theorem c1742tl_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742tl.values = true := by
  decide +kernel
theorem c1742tr_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742tr.values = true := by
  decide +kernel
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c1742tl c1742tr (by decide +kernel) c1742tl_closed c1742tr_closed
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 20620717217
noncomputable def c1743tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x57b000024740001dfb61501700002476eaf00efdf00000000060000280efdf08abc03bf7c00000003281
noncomputable def c1743tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x57a80000e08bc88000382f7220000e095751dfbbf9017800023255ee00008c9445477eefe40550000382
noncomputable def c1743tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1105180849) c1743tll c1743tlr
noncomputable def c1743tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbabc004b98c0028012e638abc004b98e2af0007c530178001df1d5ee00077c7babc001f14c0003f6c4038aae03bd5baeab80ef56e55d4001fcfa2af0000a1ebabc00028791150007f3e022203bd5b80028007c2b
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3bf603bc0038000), (unpackWindows 12 3 5 0xbabd15795ee00bcbaaf155c088aaea445400200028000), c1743t⟩
theorem c1743tll_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tll.values = true := by
  decide +kernel
theorem c1743tlr_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tlr.values = true := by
  decide +kernel
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1105180849) c1743tll c1743tlr (by decide +kernel) c1743tll_closed c1743tlr_closed
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tr.values = true := by
  decide +kernel
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 7820749217
noncomputable def c1744tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf40fdc0f7cf100f433dc3c7f3003c733000c03303cc0cf1
noncomputable def c1744tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233c8f320ccb33203c8032c0c83fd33f7cfdcff4c32
noncomputable def c1744tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1744tll c1744tlr
noncomputable def c1744trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33383ce0338f0efc3b0ce0c38c0ef03800ecfc8ff2c03b30e
noncomputable def c1744trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf3f0ffc3c33fcc30f0f0c33f380c3330f3c3
noncomputable def c1744tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1744trl c1744trr
noncomputable def c1744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1744tl c1744tr
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1744t⟩
theorem c1744tll_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tll.values = true := by
  decide +kernel
theorem c1744tlr_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tlr.values = true := by
  decide +kernel
theorem c1744tl_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1744tll c1744tlr (by decide +kernel) c1744tll_closed c1744tlr_closed
theorem c1744trl_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744trl.values = true := by
  decide +kernel
theorem c1744trr_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744trr.values = true := by
  decide +kernel
theorem c1744tr_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1744trl c1744trr (by decide +kernel) c1744trl_closed c1744trr_closed
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1744tl c1744tr (by decide +kernel) c1744tl_closed c1744tr_closed
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 20620749217
noncomputable def c1745tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ff000c03f0cfc3ff0
noncomputable def c1745tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ffdfff43fdffc403dc0f73fd
noncomputable def c1745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1745tll c1745tlr
noncomputable def c1745trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cec338ccef338c0e30c800ec0380ce
noncomputable def c1745trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffcc303ff0c33f3bfce030ccc3
noncomputable def c1745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1745trl c1745trr
noncomputable def c1745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1745tl c1745tr
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1745t⟩
theorem c1745tll_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tll.values = true := by
  decide +kernel
theorem c1745tlr_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tlr.values = true := by
  decide +kernel
theorem c1745tl_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1745tll c1745tlr (by decide +kernel) c1745tll_closed c1745tlr_closed
theorem c1745trl_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745trl.values = true := by
  decide +kernel
theorem c1745trr_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745trr.values = true := by
  decide +kernel
theorem c1745tr_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1745trl c1745trr (by decide +kernel) c1745trl_closed c1745trr_closed
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1745tl c1745tr (by decide +kernel) c1745tl_closed c1745tr_closed
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 140773217
noncomputable def c1746tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8c6207d62850c881f58a1646207d6286289000079d01640001e75889000079d2a1807d628400055632818c50003eb2000000032814310003eb2000000001800000faac600002800fac86450003eb2000001f5595
noncomputable def c1746tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8c50001e4cd0c400079336450001e4ce318800f4564322003d159918800f456000a001e48e314000063e431000018f9914000063e000afaad03988600003828a180000e08002800040e015007d58b8a86000f456
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579202) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ea003df558000), (unpackWindows 10 3 5 0x2318b231432254323143228431002a00028000), c1746t⟩
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tl.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tr.values = true := by
  decide +kernel
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579202) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 7820789217
noncomputable def c1747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332c3f73fdc0cb03d00c033003c733d
noncomputable def c1747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc33f0cc0e33cb3f23fc8f0e
noncomputable def c1747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1747tl c1747tr
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1747t⟩
theorem c1747tl_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tl.values = true := by
  decide +kernel
theorem c1747tr_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tr.values = true := by
  decide +kernel
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1747tl c1747tr (by decide +kernel) c1747tl_closed c1747tr_closed
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 20620789217
noncomputable def c1748tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8324003df560c9000079db4240001e758c9000f7d50001558ca04059000079d000000006000003eab1800000000ca058c9000079d
noncomputable def c1748tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6324f7bdf5516901ef7d50164f7bdf54a893def7d5632407bdf560c901ef7d545a4003df5405901ef7d52a2407bdf56d0901ef7d5
noncomputable def c1748tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3094792435669) c1748tlll c1748tllr
noncomputable def c1748tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150f7d6cb8002800040e000afaad03805401f5b2e63180000e0a0c60000382b424f7bdf551693def7d501500000e0ad060000382
noncomputable def c1748tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb41807bd8f9168000f63e631807bd8fa0c601ef63e6318003d8fa0c6000f63e831800018fad06000063e45a000018fad06000f63e
noncomputable def c1748tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702417663550) c1748tlrl c1748tlrr
noncomputable def c1748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2253043726293) c1748tll c1748tlr
noncomputable def c1748trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x631807beb2a0c6000facab418003eb29168000faca45a0f7bd8f8002800faca6318f7bd8fa0c63def63eb418f7bd8f98c6000faca
noncomputable def c1748trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a2cf7beb2a0c63defacab418f7beb291683defaca000af7beb280543defacab41807beb2916801efaca2a2c07beb298c63defaca
noncomputable def c1748trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2252175506122) c1748trll c1748trlr
noncomputable def c1748trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x45a0001e4cd8c600079338318001e4ced0600079330000f7d565c00280079232a2c07be158a8b3def856000007d565c002bdf5923
noncomputable def c1748trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150f7d656d1683df59332a2c07d650ca8b3df59436318f7d64ce0c63df5933831807d64ced0601f593345a007d64ced063df5933
noncomputable def c1748trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702419716403) c1748trrl c1748trrr
noncomputable def c1748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724507359318) c1748trl c1748trr
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1196150421054) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xf7d40fabdef03de003df558000), (unpackWindows 8 3 5 0x2a2c8b42d06418c631802a00028000), c1748t⟩
theorem c1748tlll_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tlll.values = true := by
  decide +kernel
theorem c1748tllr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tllr.values = true := by
  decide +kernel
theorem c1748tll_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3094792435669) c1748tlll c1748tllr (by decide +kernel) c1748tlll_closed c1748tllr_closed
theorem c1748tlrl_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tlrl.values = true := by
  decide +kernel
theorem c1748tlrr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tlrr.values = true := by
  decide +kernel
theorem c1748tlr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702417663550) c1748tlrl c1748tlrr (by decide +kernel) c1748tlrl_closed c1748tlrr_closed
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2253043726293) c1748tll c1748tlr (by decide +kernel) c1748tll_closed c1748tlr_closed
theorem c1748trll_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748trll.values = true := by
  decide +kernel
theorem c1748trlr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748trlr.values = true := by
  decide +kernel
theorem c1748trl_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2252175506122) c1748trll c1748trlr (by decide +kernel) c1748trll_closed c1748trlr_closed
theorem c1748trrl_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748trrl.values = true := by
  decide +kernel
theorem c1748trrr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748trrr.values = true := by
  decide +kernel
theorem c1748trr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702419716403) c1748trrl c1748trrr (by decide +kernel) c1748trrl_closed c1748trrr_closed
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724507359318) c1748trl c1748trr (by decide +kernel) c1748trl_closed c1748trr_closed
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1196150421054) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 2828693217
noncomputable def c1749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34cf1f3c40f100c303000c70f1
noncomputable def c1749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00f033ccc330c8c0ef03bcc3
noncomputable def c1749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1749tl c1749tr
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1749t⟩
theorem c1749tl_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tl.values = true := by
  decide +kernel
theorem c1749tr_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tr.values = true := by
  decide +kernel
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1749tl c1749tr (by decide +kernel) c1749tl_closed c1749tr_closed
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 2828773217
noncomputable def c1750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0cbff1cfc4ff100f40f1c3c70f000c00f000c43f1
noncomputable def c1750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cff30c00fc03c0c3c30cccec038c0ef338cc3
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1750t⟩
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tl.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tr.values = true := by
  decide +kernel
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 7948661217
noncomputable def c1751tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x37cf10fc70f10cc40f133c7f30ccc0f30f0c0030c0c0c300cc0031
noncomputable def c1751tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf203cb0f2ccc8c320cc8f3200c8ccdf3340cd0c3730dc337032
noncomputable def c1751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1751tll c1751tlr
noncomputable def c1751trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f383cecf3b0cefc380ce333b30ef03830ec03b3f23fc800e3038f0e
noncomputable def c1751trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfcc3f00f0c3c0cfff0f3c33f0fcc3c30ccc30f0c00f
noncomputable def c1751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1751trl c1751trr
noncomputable def c1751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1751tl c1751tr
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1751t⟩
theorem c1751tll_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tll.values = true := by
  decide +kernel
theorem c1751tlr_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tlr.values = true := by
  decide +kernel
theorem c1751tl_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1751tll c1751tlr (by decide +kernel) c1751tll_closed c1751tlr_closed
theorem c1751trl_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751trl.values = true := by
  decide +kernel
theorem c1751trr_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751trr.values = true := by
  decide +kernel
theorem c1751tr_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1751trl c1751trr (by decide +kernel) c1751trl_closed c1751trr_closed
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1751tl c1751tr (by decide +kernel) c1751tl_closed c1751tr_closed
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 7948693217
noncomputable def c1752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f00fcc3ccc33038f0e3f0f33203370323cc003030c033003c70f2
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1752t⟩
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  decide +kernel
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 7948701217
noncomputable def c1753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233c80cdc0cb3323cc033100c0c300cc00f1
noncomputable def c1753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f30fc33c3cf330cfc33fc8c0e3c3b00f
noncomputable def c1753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1753tl c1753tr
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1753t⟩
theorem c1753tl_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tl.values = true := by
  decide +kernel
theorem c1753tr_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tr.values = true := by
  decide +kernel
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1753tl c1753tr (by decide +kernel) c1753tl_closed c1753tr_closed
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 7948709217
noncomputable def c1754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2c0c8332ccc80f100c0c303cc00cd
noncomputable def c1754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc03c30fcc3cfc33c380c3330c00f
noncomputable def c1754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1754tl c1754tr
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1754t⟩
theorem c1754tl_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754tl.values = true := by
  decide +kernel
theorem c1754tr_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754tr.values = true := by
  decide +kernel
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1754tl c1754tr (by decide +kernel) c1754tl_closed c1754tr_closed
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 7948717217
noncomputable def c1755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03c303030ccc3033703200c0c3003c4c0e
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1755t⟩
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  decide +kernel
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 7948773217
noncomputable def c1756tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2689ae2b8a0000aebae2826862e2b8a02a26b8ae281889ae2b8a0000ab8ae280a862e2b8a0000000006000002e2b1800000ebac6018862e2b8a0
noncomputable def c1756tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a26003af40a86000ebd06218003af42686000ebd06226ebae282689baeb8a06218ebae2826863aeb8a02a26ebae280002800ebd0
noncomputable def c1756tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723226900640) c1756tlll c1756tllr
noncomputable def c1756tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x113445719b1015175c66c400001d7595015115c66c50c445719b10001758ca0400045715959a26003af4000000032810001158ca040005d71595
noncomputable def c1756tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x44d175c573513445715cd015175c57350c45d715cd44d0075e6c405445715cd44d175c66c405401d79b14310075e6c50c445715cd
noncomputable def c1756tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152222960049) c1756tlrl c1756tlrr
noncomputable def c1756tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1686177377232) c1756tll c1756tlr
noncomputable def c1756trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x545d7162e431175c58b8054457162e431115c58b9134457162e000a0001038002ae2b40e4310075d73513401d75cd01500000e08002baeb40e
noncomputable def c1756trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6226b8ad1198862e2b4469a18b8ad118a89ae2b446431000032e91340000cba0150075d8b90c401d762e44d0075d8b8a862e2b446
noncomputable def c1756trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1182287730222) c1756trll c1756trlr
noncomputable def c1756trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa89800e45e62260039178a86000e45e6218003917a686000e45e2a26ebad119889baeb4462a18ebad1198863aeb4469a18ebad11a689baeb446
noncomputable def c1756trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x44e80001d9d8898019a239a26006688d0ca00007676218006688e6860019a2301680001c7c0028007a232a18006688ca898019a23
noncomputable def c1756trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2648250049630) c1756trrl c1756trrr
noncomputable def c1756tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2648298402886) c1756trl c1756trr
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22550509005) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x75eeb8c571001cebad7158000), (unpackWindows 11 3 5 0x1344d88995139a18c430a862268431002a00028000), c1756t⟩
theorem c1756tlll_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tlll.values = true := by
  decide +kernel
theorem c1756tllr_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tllr.values = true := by
  decide +kernel
theorem c1756tll_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723226900640) c1756tlll c1756tllr (by decide +kernel) c1756tlll_closed c1756tllr_closed
theorem c1756tlrl_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tlrl.values = true := by
  decide +kernel
theorem c1756tlrr_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tlrr.values = true := by
  decide +kernel
theorem c1756tlr_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152222960049) c1756tlrl c1756tlrr (by decide +kernel) c1756tlrl_closed c1756tlrr_closed
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1686177377232) c1756tll c1756tlr (by decide +kernel) c1756tll_closed c1756tlr_closed
theorem c1756trll_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756trll.values = true := by
  decide +kernel
theorem c1756trlr_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756trlr.values = true := by
  decide +kernel
theorem c1756trl_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1182287730222) c1756trll c1756trlr (by decide +kernel) c1756trll_closed c1756trlr_closed
theorem c1756trrl_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756trrl.values = true := by
  decide +kernel
theorem c1756trrr_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756trrr.values = true := by
  decide +kernel
theorem c1756trr_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2648250049630) c1756trrl c1756trrr (by decide +kernel) c1756trrl_closed c1756trrr_closed
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2648298402886) c1756trl c1756trr (by decide +kernel) c1756trl_closed c1756trr_closed
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22550509005) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 7948789217
noncomputable def c1757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb032cccb0f23cc00f100c0c300cc00fd
noncomputable def c1757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf3f0f00f3c38cc30f0f30f
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1757t⟩
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tl.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tr.values = true := by
  decide +kernel
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 7948797217
noncomputable def c1758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f203f7032ccc8f3000c0c300cc00f1
noncomputable def c1758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f30f033cfc33c38cc30f0f00f
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1758t⟩
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tl.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tr.values = true := by
  decide +kernel
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 9228693217
noncomputable def c1759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f2f3cbc32cccbf3203c430d00c0c313cc7032
noncomputable def c1759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3f30fc33cccf330cfc3ffc8c0e3c3b00f
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1759t⟩
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tl.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tr.values = true := by
  decide +kernel
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 9228773217
noncomputable def c1760tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf40f3d0fcc400f100fc4c3310ccc4c031000c00cf00c0c4cf31
noncomputable def c1760tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc8f3f2cf3c8fcf2c0fcb30f23c3c8f032300cb3032c03cb0cf2
noncomputable def c1760tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1760tll c1760tlr
noncomputable def c1760trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f0ccfc30f338c0c30c30cc30e33c38c00ecffc8fff20c03830ce
noncomputable def c1760trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfcf0ff3cc3cf0cf3f0fcf0c33f0ccf3003f00cf3033f03cf
noncomputable def c1760tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196623) c1760trl c1760trr
noncomputable def c1760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c1760tl c1760tr
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1760t⟩
theorem c1760tll_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tll.values = true := by
  decide +kernel
theorem c1760tlr_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tlr.values = true := by
  decide +kernel
theorem c1760tl_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1760tll c1760tlr (by decide +kernel) c1760tll_closed c1760tlr_closed
theorem c1760trl_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760trl.values = true := by
  decide +kernel
theorem c1760trr_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760trr.values = true := by
  decide +kernel
theorem c1760tr_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196623) c1760trl c1760trr (by decide +kernel) c1760trl_closed c1760trr_closed
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c1760tl c1760tr (by decide +kernel) c1760tl_closed c1760tr_closed
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 14348717217
noncomputable def c1761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccc300fc0c3cc0cf03c30cc0ec337032c3c403030c00f10334303
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1761t⟩
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761t.values = true := by
  decide +kernel
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 14348773217
noncomputable def c1762tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a1801deb20a860077ac8621801deb200005eab18000000000600b278000180649e00006000028077ac8
noncomputable def c1762tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1500000e080590003bbd4324000eef50c40ef58b10001558ca040000ef559501503bd62c51140ef58b1
noncomputable def c1762tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1762tll c1762tlr
noncomputable def c1762trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x622201dd158a8600774562a2201dd158002deab40e000a0001039886000040e8a1800010380540ef562e
noncomputable def c1762trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a18001e48ca8600079236218001e48d0c9000079f4310000d979114000365e01640001e7c0028007923
noncomputable def c1762tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2373104137302) c1762trl c1762trr
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152124978050) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x771deb7aac0018000), (unpackWindows 13 3 5 0x21920165144588895118a18c430a862228431002a00028000), c1762t⟩
theorem c1762tll_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762tll.values = true := by
  decide +kernel
theorem c1762tlr_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762tlr.values = true := by
  decide +kernel
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1762tll c1762tlr (by decide +kernel) c1762tll_closed c1762tlr_closed
theorem c1762trl_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762trl.values = true := by
  decide +kernel
theorem c1762trr_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762trr.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2373104137302) c1762trl c1762trr (by decide +kernel) c1762trl_closed c1762trr_closed
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152124978050) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 14348781217
noncomputable def c1763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd00c8ff1ffc40fdc3c43f100c0c3003c73f1
noncomputable def c1763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccc3f30c03ff3380c3c038c0e333b0c3
noncomputable def c1763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1763tl c1763tr
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1763t⟩
theorem c1763tl_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tl.values = true := by
  decide +kernel
theorem c1763tr_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tr.values = true := by
  decide +kernel
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1763tl c1763tr (by decide +kernel) c1763tl_closed c1763tr_closed
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 20748661217
noncomputable def c1764tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3103c73f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1764tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f370cd0f373cdffc400d0fc73f13fc40cd
noncomputable def c1764tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1764tll c1764tlr
noncomputable def c1764trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce0f380cec338cce003b00e00cb03230c8c0e
noncomputable def c1764trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ffc30ccc33f3bfce030fcc3
noncomputable def c1764tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1764trl c1764trr
noncomputable def c1764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1764tl c1764tr
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1764t⟩
theorem c1764tll_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tll.values = true := by
  decide +kernel
theorem c1764tlr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tlr.values = true := by
  decide +kernel
theorem c1764tl_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1764tll c1764tlr (by decide +kernel) c1764tll_closed c1764tlr_closed
theorem c1764trl_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764trl.values = true := by
  decide +kernel
theorem c1764trr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764trr.values = true := by
  decide +kernel
theorem c1764tr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1764trl c1764trr (by decide +kernel) c1764trl_closed c1764trr_closed
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1764tl c1764tr (by decide +kernel) c1764tl_closed c1764tr_closed
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 20748693217
noncomputable def c1765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f20f37032ccc8ff000c033033c00f1
noncomputable def c1765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3fcfc33038f0e330f03f
noncomputable def c1765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1765tl c1765tr
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1765t⟩
theorem c1765tl_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tl.values = true := by
  decide +kernel
theorem c1765tr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tr.values = true := by
  decide +kernel
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1765tl c1765tr (by decide +kernel) c1765tl_closed c1765tr_closed
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1766M : Machine 4 := unpackMachine4 20748701217
noncomputable def c1766tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4f2a281ad50004f36000000032810000f68ca075040013cd80000000060000065ed180000a004f3621540013cd8
noncomputable def c1766tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000103a08d0000382aa340000e0ab5a8279aa146a009e6a8750a8279aa1856a09e6a840540000382
noncomputable def c1766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2594069) c1766tll c1766tlr
noncomputable def c1766trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x215a8013466ad5000035391a80013466d42a004d19b5040000d4e000a09e5ea80544f2fd362a3409e60fa1540000d4e
noncomputable def c1766trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad50001edaf5040007b6b8550001edaea8b000099f00013cbda5c05b000099f822c000267c0028007b23
noncomputable def c1766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979230987366) c1766trl c1766trr
noncomputable def c1766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 777966606) c1766tl c1766tr
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x27900273cbf2f68000), (unpackWindows 11 3 5 0x546ab5ac2b5d42a8d42b5442a8d41002a00028000), c1766t⟩
theorem c1766tll_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tll.values = true := by
  decide +kernel
theorem c1766tlr_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tlr.values = true := by
  decide +kernel
theorem c1766tl_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2594069) c1766tll c1766tlr (by decide +kernel) c1766tll_closed c1766tlr_closed
theorem c1766trl_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766trl.values = true := by
  decide +kernel
theorem c1766trr_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766trr.values = true := by
  decide +kernel
theorem c1766tr_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979230987366) c1766trl c1766trr (by decide +kernel) c1766trl_closed c1766trr_closed
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 777966606) c1766tl c1766tr (by decide +kernel) c1766tl_closed c1766tr_closed
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 20748709217
noncomputable def c1767tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8dd85405982379a901551bc6f4000000032810000c8dca067350011bd0c4d40046f400028011bd0000000006000005d91ba02cd40046f415850011bd0
noncomputable def c1767tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800050e2ab008ddeca6ac0000382c2b00000e0800046ec3829ab008de6a4002de379a99ce608de6a713982379a9562608de6a40550000382
noncomputable def c1767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771351607721) c1767tll c1767tlr
noncomputable def c1767trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2dd9155e01671bc557b139801155e5626004557a6ac001155e2cd408df118b39801155ec4d400031195850000c4601551bb311a739801155e
noncomputable def c1767trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15850007a6301551bbe98cb350007a639cd4001e98f1350007a6300111bb227c0028007a2b0168000227e6aa000089fc2a8000227caaa02378bf
noncomputable def c1767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98071555) c1767trl c1767trr
noncomputable def c1767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2694286675014) c1767tl c1767tr
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x11bc6f1bb2200463760000), (unpackWindows 13 3 5 0x4d58562789ce73996730166ac2b1354e6a2cd402a80028000), c1767t⟩
theorem c1767tll_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tll.values = true := by
  decide +kernel
theorem c1767tlr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tlr.values = true := by
  decide +kernel
theorem c1767tl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771351607721) c1767tll c1767tlr (by decide +kernel) c1767tll_closed c1767tlr_closed
theorem c1767trl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trl.values = true := by
  decide +kernel
theorem c1767trr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trr.values = true := by
  decide +kernel
theorem c1767tr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98071555) c1767trl c1767trr (by decide +kernel) c1767trl_closed c1767trr_closed
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2694286675014) c1767tl c1767tr (by decide +kernel) c1767tl_closed c1767tr_closed
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 20748717217
noncomputable def c1768tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f00c3c330f000fc0c0f0000c000f0c03c3c0f0
noncomputable def c1768tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc4c3f1f0fc403f1f0fc000f1c03c703f1
noncomputable def c1768tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c1768tlll c1768tllr
noncomputable def c1768tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc7cff10ffc70ff13cfc7f3f103fc4cff1
noncomputable def c1768tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c80032c00c8c3cdfffc403cdc0f37c3cd
noncomputable def c1768tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c1768tlrl c1768tlrr
noncomputable def c1768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1768tll c1768tlr
noncomputable def c1768trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ce0c33b30ce3c338c0ce3003bc00e0c03bc0ce
noncomputable def c1768trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0ccf03f3c0c0f03ccf38f3cefcf3b0f03
noncomputable def c1768trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1768trll c1768trlr
noncomputable def c1768trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30fc0c30c30f00c33fc0fff030030cc0c3
noncomputable def c1768trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03fcc03f003fc003fc0f0cc3c3f0f0f003f
noncomputable def c1768trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 963) c1768trrl c1768trrr
noncomputable def c1768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212739) c1768trl c1768trr
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1768t⟩
theorem c1768tlll_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768tlll.values = true := by
  decide +kernel
theorem c1768tllr_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768tllr.values = true := by
  decide +kernel
theorem c1768tll_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c1768tlll c1768tllr (by decide +kernel) c1768tlll_closed c1768tllr_closed
theorem c1768tlrl_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768tlrl.values = true := by
  decide +kernel
theorem c1768tlrr_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768tlrr.values = true := by
  decide +kernel
theorem c1768tlr_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c1768tlrl c1768tlrr (by decide +kernel) c1768tlrl_closed c1768tlrr_closed
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1768tll c1768tlr (by decide +kernel) c1768tll_closed c1768tlr_closed
theorem c1768trll_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768trll.values = true := by
  decide +kernel
theorem c1768trlr_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768trlr.values = true := by
  decide +kernel
theorem c1768trl_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1768trll c1768trlr (by decide +kernel) c1768trll_closed c1768trlr_closed
theorem c1768trrl_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768trrl.values = true := by
  decide +kernel
theorem c1768trrr_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768trrr.values = true := by
  decide +kernel
theorem c1768trr_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 963) c1768trrl c1768trrr (by decide +kernel) c1768trrl_closed c1768trrr_closed
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212739) c1768trl c1768trr (by decide +kernel) c1768trl_closed c1768trr_closed
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 20748773217
noncomputable def c1769tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8a2c0000e080540000382622c0000e0991881f58a12a1807d62850c881f58a18c6207d628400055632818c50003eb2000000032814310003eb2000000001800000faac600002800fac86450003eb2000001f5595
noncomputable def c1769tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8c50001e56d0c4000795b6450001e56e289000079f01640001e7d889000079f000a001e48d918800f4562a18003d1590c8800f45664500002cf8002beab40e015007d58b90c40000b3e8c500002cfa318800f456
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ea003df558000), (unpackWindows 10 3 5 0x2318b231432254323143228431002a00028000), c1769t⟩
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769tl.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769tr.values = true := by
  decide +kernel
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 20748789217
noncomputable def c1770tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2376959cd40046f4000000032810000d8dca070e50011bd0000000006000005db1ba0000a0046f41d350011bd0
noncomputable def c1770tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000143a6ac000038200011bb4e080550000382c3a608de6a5d3982379a99ce608de6a5cac0000382
noncomputable def c1770tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1479350122921) c1770tll c1770tlr
noncomputable def c1770trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ddb155ec3a60045579d39801155e9ce6004557805546edc46c3940003119d350000c469cd40003119587001155e
noncomputable def c1770trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9cd4001e98f0e50007a6374d4001e98c00446ed89f0168000227dcaa000089f9aa8000227c0028007a2b
noncomputable def c1770tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98202627) c1770trl c1770trr
noncomputable def c1770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733367990070) c1770tl c1770tr
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x237bb6200463768000), (unpackWindows 11 3 5 0x5562739ba73c3a6ac3a7353a6ac39402a80028000), c1770t⟩
theorem c1770tll_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770tll.values = true := by
  decide +kernel
theorem c1770tlr_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770tlr.values = true := by
  decide +kernel
theorem c1770tl_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1479350122921) c1770tll c1770tlr (by decide +kernel) c1770tll_closed c1770tlr_closed
theorem c1770trl_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770trl.values = true := by
  decide +kernel
theorem c1770trr_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770trr.values = true := by
  decide +kernel
theorem c1770tr_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98202627) c1770trl c1770trr (by decide +kernel) c1770trl_closed c1770trr_closed
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733367990070) c1770tl c1770tr (by decide +kernel) c1770tl_closed c1770tr_closed
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 20748797217
noncomputable def c1771tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x177dca055850011bd00000000ca067350011bd00000000060000046efba0000a0046f431350011bd0
noncomputable def c1771tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000143a6ac0000382c2b00000e08aac02379a99ce608de6a713982379a9562608de6a40550000382
noncomputable def c1771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2324117) c1771tll c1771tlr
noncomputable def c1771trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ab0004557b139801155e56260045578002c6ef55e9cd4000311b1350000c465614000311a739801155e
noncomputable def c1771trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5614001e98e7350007a63c4d4001e98c0028007a2b0168000227e6aa000089fc2a8000227c00402377b7
noncomputable def c1771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74372099) c1771trl c1771trr
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22819339326) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x46e00463778000), (unpackWindows 10 3 5 0xaac2b13c4e739cd585626a9cd402a80028000), c1771t⟩
theorem c1771tll_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771tll.values = true := by
  decide +kernel
theorem c1771tlr_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771tlr.values = true := by
  decide +kernel
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2324117) c1771tll c1771tlr (by decide +kernel) c1771tll_closed c1771tlr_closed
theorem c1771trl_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771trl.values = true := by
  decide +kernel
theorem c1771trr_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771trr.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74372099) c1771trl c1771trr (by decide +kernel) c1771trl_closed c1771trr_closed
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22819339326) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 396661237
noncomputable def c1772t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30c30c338c0c33003b0032300c8300e00c3400f100fc400f0000c0333000c300ccd
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1772t⟩
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 2) c1772t.values = true := by
  decide +kernel
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 396709237
noncomputable def c1773tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x6b554000fabd0001aad5e7abd003554000fabd0535aa000fabd06b5aa000fabd053554000fabd06a9aa000fabd00000d000faba8001aa000fabd000000000fa714000000000018000000bc0e81800000081ffa714035aa000fabd0
noncomputable def c1773tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xd01ffa7640354d01ffa764535aa01ffa7646a9aa01ffa764035aa01ffa7646b5aa01ffa7645355401ffabd06b55401ffabd06b5aad5e7abd0035aad5e7abd0535aad5e7abd00355401ffabd0001aa01ffa764
noncomputable def c1773tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1875401058528208) c1773tllll c1773tlllr
noncomputable def c1773tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x6a9adbcffa764035adbcffa7646b54dbcffa7640354dbcffa7645354dbcffa764001adbcffa764535ad01ffa7646b5ad01ffa7646a9ad01ffa7646b54d01ffa764001ad01ffa764035ad01ffa7640000dbcffa764
noncomputable def c1773tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x6a9ae000ffee8035ae000ffee86b54e000ffee80354e000ffee85354e000ffee8001ae000ffee8535aa3fffa7646b5aa3fffa7646a9aa3fffa7646b5adbcffa764001aa3fffa764035aa3fffa7640000e00007ee8
noncomputable def c1773tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1466395200038756) c1773tllrl c1773tllrr
noncomputable def c1773tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1465979745838948) c1773tlll c1773tllr
noncomputable def c1773tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x81d032810000d01f57ca96b54e01fffee80354e01fffee85354e01fffee80000000003281035aed5e7fee8535aed5e7fee8001aed5e7fee86b5ae000ffee80000ebc0ffee86a9aed5e7fee86b5aed5e7fee8
noncomputable def c1773tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x1adbcf57ca96a9adbcf57ca95354dbcf57ca90000dbcf57ca90354dbcf57ca96b54dbcf57ca9035ad01f57ca9535ad01f57ca9001ad01f57ca95354d01f57ca96b54d01f57ca96a9ad01f57ca96b5ad01f57ca9
noncomputable def c1773tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 58604861619369) c1773tlrll c1773tlrlr
noncomputable def c1773tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x5354d01ffd6b96b54d01ffd6b90000d01ffd6b9535aa01ffd6b96b5aa01ffd6b90354d01ffd6b9001aa01ffd6b96a9aa01ffd6b90000001f57835535adbcf57ca96b5adbcf57ca900000000fd6b9035aa01ffd6b9
noncomputable def c1773tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x35adbcffd6b9535adbcffd6b9001adbcffd6b95354dbcffd6b96b54dbcffd6b96a9adbcffd6b90000081ffd6b90000dbcffd6b9535ad01ffd6b96a9ad01ffd6b9035ad01ffd6b96b5ad01ffd6b90354dbcffd6b9
noncomputable def c1773tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1842574513849) c1773tlrrl c1773tlrrr
noncomputable def c1773tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 59020315819177) c1773tlrl c1773tlrr
noncomputable def c1773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1466396325183208) c1773tll c1773tlr
noncomputable def c1773trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x35aa3ff57cd1535aa3ff57cd1001aa3ff57cd1535aa01f57cd16b5aa01f57cd16a9aa3ff57cd16a9aa01f57cd16b5aa3fffd6b9001aa01f57cd1035aa3fffd6b9001aa3fffd6b96a9aa3fffd6b9535aa3fffd6b9035aa01f57cd1
noncomputable def c1773trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x35543eaf0a1e000aad5e07fa26b55400000a1e001aa00000a1e5355400000a1e6aa9400000a1e000003eaf0382000050000050e6aa9400000382000aa000003820355400000382552940000038200005bc0e850e
noncomputable def c1773trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1888592682384593) c1773trlll c1773trllr
noncomputable def c1773trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x6a9b9d5e7a55e035b9d5e7a55e6b5b9000fa55e035b9000fa55e535b9000fa55e001b9d5e7a55e6b559000fa55e001b9000fa55e03559000fa55e6b55401f57a4e6aa94000fa55e53559000fa55e6a9b9000fa55e
noncomputable def c1773trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x6b72a3eaf3fea6ab2a000fffea0372a3eaf3fea5372a00007fea6b72a00007fea5372a3eaf3fea5528a00007fea6ab2a00007fea5355901ffa55e6b5b9d5e7a55e0355901ffa55e6b55901ffa55e0372a00007fea
noncomputable def c1773trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1466447157503326) c1773trlrl c1773trlrr
noncomputable def c1773trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1876402525010370) c1773trll c1773trlr
noncomputable def c1773trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x35add5e7f576535add5e7f576001add5e7f5766b5ad000ff5760000dbc0ff5766a9add5e7f5766a9ad000ff576035ad000ff5766b54d000ff5760354d000ff5765354d000ff576001ad000ff576535ad000ff576
noncomputable def c1773trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x6b5aa3eaf3a7e6a9aa000ffa7e035aa3eaf3a7e5355400007a7e001aad5e07a7e535aa3eaf3a7e035aa00007a7e535aa00007a7e6b54d01fff5760354d01fff5765354d01fff5766a9aa00007a7e6b5aa00007a7e
noncomputable def c1773trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1888608082982262) c1773trrll c1773trrlr
noncomputable def c1773trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x1b9d5e7fd2b6a9b9d5e7fd2b6b5b9000ffd2b035b9000ffd2b535b9000ffd2b00005bc0ffd2b6b559000ffd2b001b9000ffd2b03559000ffd2b0000500007d2b6aa94000ffd2b53559000ffd2b6a9b9000ffd2b
noncomputable def c1773trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x535543eaf3d536b5543eaf3d536aa9400007d535355400007d536b55400007d53035543eaf3d536b55901fffd2b001aa00007d530355901fffd2b535b9d5e7fd2b6b5b9d5e7fd2b5355901fffd2b0355400007d53
noncomputable def c1773trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 59072273972523) c1773trrrl c1773trrrr
noncomputable def c1773trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3588256771) c1773trrl c1773trrr
noncomputable def c1773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 55834604918) c1773trl c1773trr
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1888607665116857) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0x1fffd5e7fbc0ff000ff01ffad5e7a000fa01f573eaf33eaf0bc0e8d5e070000700000), (unpackWindows 28 4 5 0x6b5b9535b9035b96a9b9001b96b55953559035596aa946b55453554035546b5ad535ad035ad6a9ad001ad6b54d5354d0354d0000d6b5aa535aa035aa6a9aa001aa0000500000), c1773t⟩
theorem c1773tllll_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tllll.values = true := by
  decide +kernel
theorem c1773tlllr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tlllr.values = true := by
  decide +kernel
theorem c1773tlll_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1875401058528208) c1773tllll c1773tlllr (by decide +kernel) c1773tllll_closed c1773tlllr_closed
theorem c1773tllrl_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tllrl.values = true := by
  decide +kernel
theorem c1773tllrr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tllrr.values = true := by
  decide +kernel
theorem c1773tllr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1466395200038756) c1773tllrl c1773tllrr (by decide +kernel) c1773tllrl_closed c1773tllrr_closed
theorem c1773tll_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1465979745838948) c1773tlll c1773tllr (by decide +kernel) c1773tlll_closed c1773tllr_closed
theorem c1773tlrll_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tlrll.values = true := by
  decide +kernel
theorem c1773tlrlr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tlrlr.values = true := by
  decide +kernel
theorem c1773tlrl_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 58604861619369) c1773tlrll c1773tlrlr (by decide +kernel) c1773tlrll_closed c1773tlrlr_closed
theorem c1773tlrrl_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tlrrl.values = true := by
  decide +kernel
theorem c1773tlrrr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tlrrr.values = true := by
  decide +kernel
theorem c1773tlrr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1842574513849) c1773tlrrl c1773tlrrr (by decide +kernel) c1773tlrrl_closed c1773tlrrr_closed
theorem c1773tlr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 59020315819177) c1773tlrl c1773tlrr (by decide +kernel) c1773tlrl_closed c1773tlrr_closed
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1466396325183208) c1773tll c1773tlr (by decide +kernel) c1773tll_closed c1773tlr_closed
theorem c1773trlll_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trlll.values = true := by
  decide +kernel
theorem c1773trllr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trllr.values = true := by
  decide +kernel
theorem c1773trll_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1888592682384593) c1773trlll c1773trllr (by decide +kernel) c1773trlll_closed c1773trllr_closed
theorem c1773trlrl_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trlrl.values = true := by
  decide +kernel
theorem c1773trlrr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trlrr.values = true := by
  decide +kernel
theorem c1773trlr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1466447157503326) c1773trlrl c1773trlrr (by decide +kernel) c1773trlrl_closed c1773trlrr_closed
theorem c1773trl_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1876402525010370) c1773trll c1773trlr (by decide +kernel) c1773trll_closed c1773trlr_closed
theorem c1773trrll_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trrll.values = true := by
  decide +kernel
theorem c1773trrlr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trrlr.values = true := by
  decide +kernel
theorem c1773trrl_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1888608082982262) c1773trrll c1773trrlr (by decide +kernel) c1773trrll_closed c1773trrlr_closed
theorem c1773trrrl_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trrrl.values = true := by
  decide +kernel
theorem c1773trrrr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trrrr.values = true := by
  decide +kernel
theorem c1773trrr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 59072273972523) c1773trrrl c1773trrrr (by decide +kernel) c1773trrrl_closed c1773trrrr_closed
theorem c1773trr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3588256771) c1773trrl c1773trrr (by decide +kernel) c1773trrl_closed c1773trrr_closed
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 55834604918) c1773trl c1773trr (by decide +kernel) c1773trl_closed c1773trr_closed
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1888607665116857) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 396717237
noncomputable def c1774tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f1033c0030c003c43f30000c00c300ccc000f0
noncomputable def c1774tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc8c332c3cc8cc32c00c8c032c30cb0332
noncomputable def c1774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1774tll c1774tlr
noncomputable def c1774trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0e330383c0e30c38c00ec33cb03f2c3fc8300e
noncomputable def c1774trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f0c3cc330f0c30c30f33803033030cccc3
noncomputable def c1774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1774trl c1774trr
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1774t⟩
theorem c1774tll_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tll.values = true := by
  decide +kernel
theorem c1774tlr_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tlr.values = true := by
  decide +kernel
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1774tll c1774tlr (by decide +kernel) c1774tll_closed c1774tlr_closed
theorem c1774trl_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774trl.values = true := by
  decide +kernel
theorem c1774trr_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774trr.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1774trl c1774trr (by decide +kernel) c1774trl_closed c1774trr_closed
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 396741237
noncomputable def c1775tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc33c0f000c30330cfccc000f0000c033303ccc0c0f0
noncomputable def c1775tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33d3cfc7f3f10ccf403f1003c4f0f1fc3c433f1
noncomputable def c1775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c1775tll c1775tlr
noncomputable def c1775trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00e300cbc0323003bfcfd033f43cfd3f3f70032
noncomputable def c1775trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c3f030c30c33c30ff0cefc03830ce3c338c0c3
noncomputable def c1775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1775trl c1775trr
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c1775t⟩
theorem c1775tll_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tll.values = true := by
  decide +kernel
theorem c1775tlr_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tlr.values = true := by
  decide +kernel
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c1775tll c1775tlr (by decide +kernel) c1775tll_closed c1775tlr_closed
theorem c1775trl_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775trl.values = true := by
  decide +kernel
theorem c1775trr_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775trr.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1775trl c1775trr (by decide +kernel) c1775trl_closed c1775trr_closed
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1776M : Machine 4 := unpackMachine4 396789237
noncomputable def c1776tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x535aa000fabd06b5aa000fabd0001aa000fabd06a9aa000fabd0035aa000fabd00000089ffa7140000d000faba8000000000018000000bc4e818000000000fa7146aa9401ffabc8
noncomputable def c1776tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x6b5aa01ffa764a35aa01ffa7646a9aa01ffa764035aa01ffa764535aa01ffa7646b554000fabd0a3554000fabd0551aa000fabd003554000fabd053554000fabd0001aa01ffa764
noncomputable def c1776tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2873754028846032) c1776tllll c1776tlllr
noncomputable def c1776tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x6b5ad01ffa764a35ad01ffa7646a9ad01ffa764035ad01ffa764535ad01ffa7646b54d01ffa764a354d01ffa7640000d01ffa7640354d01ffa7645354d01ffa764001ad01ffa764
noncomputable def c1776tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xa354e000ffee80354e000ffee85354e000ffee86b54e000ffee86b5543fffa764a35543fffa7646aa8d01ffa764035543fffa764535543fffa7640000e00007ee8
noncomputable def c1776tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1497178388277092) c1776tllrl c1776tllrr
noncomputable def c1776tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1497165503375204) c1776tlll c1776tllr
noncomputable def c1776tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x89d032810000d01f57ca90000ebc4ffee86aa8e01fffee800000000032816b5ae000ffee8a35ae000ffee86a9ae000ffee8035ae000ffee8535ae000ffee8551ae000ffee8
noncomputable def c1776tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x551ad01f57ca96aa8d01f57ca9535ad01f57ca96b5ad01f57ca9a35ad01f57ca9001ad01f57ca96a9ad01f57ca95354d01f57ca96b54d01f57ca9a354d01f57ca9035ad01f57ca9
noncomputable def c1776tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 58604861619369) c1776tlrll c1776tlrlr
noncomputable def c1776tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x354d01ffd6b95354d01ffd6b9a35aa01ffd6b9551aa01ffd6b90000d01ffd6b9035aa01ffd6b9535aa01ffd6b900000000fd6b9001aa01ffd6b96a9aa01ffd6b96b5aa01ffd6b9
noncomputable def c1776tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x89ffd6b9a35ad01ffd6b9551ad01ffd6b96aa8d01ffd6b9035ad01ffd6b9535ad01ffd6b9a354d01ffd6b9001ad01ffd6b96a9ad01ffd6b96b5ad01ffd6b9
noncomputable def c1776tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1888192210917049) c1776tlrrl c1776tlrrr
noncomputable def c1776tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32864437) c1776tlrl c1776tlrr
noncomputable def c1776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1846836985576) c1776tll c1776tlr
noncomputable def c1776trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x551aa01f57cd1035543ff57cd1535aa01f57cd16b5aa01f57cd1a35aa01f57cd1001aa01f57cd16a9aa01f57cd1535543fffd6b96b5543fffd6b9a35543fffd6b9035aa01f57cd1
noncomputable def c1776trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x1aa00000a1e5355400000a1e000003eaf1382000050000050e00005bc4e850e03554000003826aa94000003826b5543ff57cd1a35543ff57cd1000aa000003825529400000382
noncomputable def c1776trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1466010850131153) c1776trlll c1776trllr
noncomputable def c1776trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x1b9000fa55e6a9b9000fa55e53559000fa55e6b559000fa55ea3559000fa55e6aa9401f5794655292000fa55e6aa9400000a1e035543eaf1a1e000aad5e27fa203559000fa55e
noncomputable def c1776trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x6b72a00007fea6ab2a00007fea0372a00007fea5372a00007fea551b9000fa55e6aa9901ffa55e535b9000fa55e6b5b9000fa55ea35b9000fa55ea524a00007fea
noncomputable def c1776trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 59068686247262) c1776trlrl c1776trlrr
noncomputable def c1776trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1888222242146846) c1776trll c1776trlr
noncomputable def c1776trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x535ad000ff5766b5ad000ff576001ad000ff5766a9ad000ff576035ad000ff5765354d000ff5766b54d000ff5765532a000fffea0000d000075760354d000ff576a354d000ff576
noncomputable def c1776trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1aad5e27a7e6b5aa00007a7ea35aa00007a7ea355400007a7e6a9aa00007a7e035aa00007a7e551ad000ff5760000dbc4ff5766aa8d01fff576535aa00007a7e
noncomputable def c1776trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2873766913766774) c1776trrll c1776trrlr
noncomputable def c1776trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x35b9000ffd2b535b9000ffd2ba3559000ffd2b001b9000ffd2b6a9b9000ffd2b03559000ffd2b53559000ffd2b00000d5e274030000500007d2b55292000ffd2b6b559000ffd2b
noncomputable def c1776trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x6aa9400007d535355400007d536b55400007d53a355400007d536aa9901fffd2b001aa00007d53a35b9000ffd2b551b9000ffd2b00005bc4ffd2b0355400007d53
noncomputable def c1776trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1888656034889003) c1776trrrl c1776trrrr
noncomputable def c1776trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1497165470890622) c1776trrl c1776trrr
noncomputable def c1776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2875403295293418) c1776trl c1776trr
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 58635967256249) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 5 0x1fffbc4ff000ff01ffa000fa01f573eaf1bc4e8d5e270000700000), (unpackWindows 40 4 5 0x6aa99551b9a35b96b5b9535b9035b96a9b9001b9a35596b55953559035596aa94a35546b5545355403554552926aa8d551ada35ad6b5ad535ad035ad6a9ad001ada354d6b54d5354d0354d0000d551aaa35aa6b5aa535aa035aa6a9aa001aa0000500000), c1776t⟩
theorem c1776tllll_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776tllll.values = true := by
  decide +kernel
theorem c1776tlllr_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776tlllr.values = true := by
  decide +kernel
theorem c1776tlll_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2873754028846032) c1776tllll c1776tlllr (by decide +kernel) c1776tllll_closed c1776tlllr_closed
theorem c1776tllrl_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776tllrl.values = true := by
  decide +kernel
theorem c1776tllrr_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776tllrr.values = true := by
  decide +kernel
theorem c1776tllr_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1497178388277092) c1776tllrl c1776tllrr (by decide +kernel) c1776tllrl_closed c1776tllrr_closed
theorem c1776tll_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1497165503375204) c1776tlll c1776tllr (by decide +kernel) c1776tlll_closed c1776tllr_closed
theorem c1776tlrll_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776tlrll.values = true := by
  decide +kernel
theorem c1776tlrlr_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776tlrlr.values = true := by
  decide +kernel
theorem c1776tlrl_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 58604861619369) c1776tlrll c1776tlrlr (by decide +kernel) c1776tlrll_closed c1776tlrlr_closed
theorem c1776tlrrl_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776tlrrl.values = true := by
  decide +kernel
theorem c1776tlrrr_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776tlrrr.values = true := by
  decide +kernel
theorem c1776tlrr_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1888192210917049) c1776tlrrl c1776tlrrr (by decide +kernel) c1776tlrrl_closed c1776tlrrr_closed
theorem c1776tlr_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32864437) c1776tlrl c1776tlrr (by decide +kernel) c1776tlrl_closed c1776tlrr_closed
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1846836985576) c1776tll c1776tlr (by decide +kernel) c1776tll_closed c1776tlr_closed
theorem c1776trlll_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776trlll.values = true := by
  decide +kernel
theorem c1776trllr_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776trllr.values = true := by
  decide +kernel
theorem c1776trll_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1466010850131153) c1776trlll c1776trllr (by decide +kernel) c1776trlll_closed c1776trllr_closed
theorem c1776trlrl_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776trlrl.values = true := by
  decide +kernel
theorem c1776trlrr_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776trlrr.values = true := by
  decide +kernel
theorem c1776trlr_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 59068686247262) c1776trlrl c1776trlrr (by decide +kernel) c1776trlrl_closed c1776trlrr_closed
theorem c1776trl_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1888222242146846) c1776trll c1776trlr (by decide +kernel) c1776trll_closed c1776trlr_closed
theorem c1776trrll_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776trrll.values = true := by
  decide +kernel
theorem c1776trrlr_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776trrlr.values = true := by
  decide +kernel
theorem c1776trrl_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2873766913766774) c1776trrll c1776trrlr (by decide +kernel) c1776trrll_closed c1776trrlr_closed
theorem c1776trrrl_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776trrrl.values = true := by
  decide +kernel
theorem c1776trrrr_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776trrrr.values = true := by
  decide +kernel
theorem c1776trrr_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1888656034889003) c1776trrrl c1776trrrr (by decide +kernel) c1776trrrl_closed c1776trrrr_closed
theorem c1776trr_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1497165470890622) c1776trrl c1776trrr (by decide +kernel) c1776trrl_closed c1776trrr_closed
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2875403295293418) c1776trl c1776trr (by decide +kernel) c1776trl_closed c1776trr_closed
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 3) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 58635967256249) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1777M : Machine 4 := unpackMachine4 396797237
noncomputable def c1777tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x6a9aa000fabd05355401ffabc86b55401ffabc8001aa000fabd000000bc7fa7140000d000faba8000000000018000000d5e2818000000000fa7140355401ffabc8
noncomputable def c1777tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x535aa01ffa764001aa01ffa7646a9aa01ffa764035aa01ffa76453554000fabd0535aa000fabd06b5aa000fabd003554000fabd06b554000fabd0
noncomputable def c1777tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 59004261739472) c1777tllll c1777tlllr
noncomputable def c1777tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x6b5ad01ffa7646a9ad01ffa764035ad01ffa764535ad01ffa7646b54d01ffa7640000d01ffa7640354d01ffa7645354d01ffa764001ad01ffa764
noncomputable def c1777tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1ae000ffee80354e000ffee85354e000ffee86b54e000ffee86b5aa3fffa7646a9aa3fffa764035aa3fffa764535aa3fffa7640000e00007ee8
noncomputable def c1777tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1830729787236) c1777tllrl c1777tllrr
noncomputable def c1777tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1888591642863460) c1777tlll c1777tllr
noncomputable def c1777tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xbc5032815354e01fffee86b54e01fffee800000000032810000ed5e3fee8035ae000ffee8535ae000ffee86b5ae000ffee80354e01fffee8
noncomputable def c1777tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1f578b5035ad01f57ca9535ad01f57ca96b5ad01f57ca9001ad01f57ca90354d01f57ca95354d01f57ca96b54d01f57ca96a9ad01f57ca9
noncomputable def c1777tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 55867440297) c1777tlrll c1777tlrlr
noncomputable def c1777tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x6b54d01ffd6b90000d01ffd6b90354d01ffd6b95354d01ffd6b9535aa01ffd6b9001aa01ffd6b96a9aa01ffd6b9035aa01ffd6b96b5aa01ffd6b9
noncomputable def c1777tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x535aa3fffd6b9001aa3fffd6b96a9aa3fffd6b9035aa3fffd6b96b5ad01ffd6b96a9ad01ffd6b9035ad01ffd6b9535ad01ffd6b900000bc7fd6b9
noncomputable def c1777tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1842574513849) c1777tlrrl c1777tlrrr
noncomputable def c1777tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1038009) c1777tlrl c1777tlrr
noncomputable def c1777tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1875414650715880) c1777tll c1777tlr
noncomputable def c1777trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x6b5aa3ff57cd16a9aa3ff57cd1035aa3ff57cd1535aa3ff57cd1535aa01f57cd16b5aa01f57cd1001aa01f57cd16a9aa01f57cd1035aa01f57cd1001aa3ff57cd1
noncomputable def c1777trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x6aa9400000a1e001aa00000a1e5355400000a1e6b55400000a1e000050000050e03554000003826aa9400000382552940000038200005d5e2850e
noncomputable def c1777trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 730144441218) c1777trlll c1777trllr
noncomputable def c1777trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x535b9000fa55e001b9000fa55e6a9b9000fa55e035b9000fa55e53559000fa55e0355401f579466aa92000fa55e03559000fa55e6b559000fa55e
noncomputable def c1777trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x6ab2a000fffea0372a00007fea5372a00007fea6b72a00007fea5524a00007fea0355901ffa55e5355901ffa55e6b55901ffa55e6ab2a00007fea
noncomputable def c1777trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1888656034866526) c1777trlrl c1777trlrr
noncomputable def c1777trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 731196104610) c1777trll c1777trlr
noncomputable def c1777trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xdd5e3f576035ad000ff576535ad000ff5766b5ad000ff576001ad000ff5760354d000ff5765354d000ff5766b54d000ff5766a9ad000ff576
noncomputable def c1777trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x6a9aa000ffa7e6b5aa00007a7e5355400007a7e001aa3eaf1a7e035aa00007a7e5354d01fff5766b54d01fff5766a9aa00007a7e535aa00007a7e
noncomputable def c1777trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 58604862305654) c1777trrll c1777trrlr
noncomputable def c1777trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x535b9000ffd2b001b9000ffd2b6a9b9000ffd2b035b9000ffd2b53559000ffd2b0000500007d2b6aa92000ffd2b03559000ffd2b6b559000ffd2b
noncomputable def c1777trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x6aa9400007d530355400007d535355400007d536b55400007d536b55901fffd2b00005d5e3fd2b0355901fffd2b5355901fffd2b001aa00007d53
noncomputable def c1777trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1888656034889003) c1777trrrl c1777trrrr
noncomputable def c1777trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1051661315) c1777trrl c1777trrr
noncomputable def c1777tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 55834604918) c1777trl c1777trr
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1888592683062969) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x1fffd5e3f000ff01ffa000fa01f573eaf1d5e280000700000), (unpackWindows 29 4 5 0x6b5b9535b9035b96a9b9001b96b55953559035596aa946b55453554035546aa926b5ad535ad035ad6a9ad001ad6b54d5354d0354d0000d6b5aa535aa035aa6a9aa001aa0000500000), c1777t⟩
theorem c1777tllll_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777tllll.values = true := by
  decide +kernel
theorem c1777tlllr_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777tlllr.values = true := by
  decide +kernel
theorem c1777tlll_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 59004261739472) c1777tllll c1777tlllr (by decide +kernel) c1777tllll_closed c1777tlllr_closed
theorem c1777tllrl_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777tllrl.values = true := by
  decide +kernel
theorem c1777tllrr_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777tllrr.values = true := by
  decide +kernel
theorem c1777tllr_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1830729787236) c1777tllrl c1777tllrr (by decide +kernel) c1777tllrl_closed c1777tllrr_closed
theorem c1777tll_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1888591642863460) c1777tlll c1777tllr (by decide +kernel) c1777tlll_closed c1777tllr_closed
theorem c1777tlrll_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777tlrll.values = true := by
  decide +kernel
theorem c1777tlrlr_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777tlrlr.values = true := by
  decide +kernel
theorem c1777tlrl_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 55867440297) c1777tlrll c1777tlrlr (by decide +kernel) c1777tlrll_closed c1777tlrlr_closed
theorem c1777tlrrl_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777tlrrl.values = true := by
  decide +kernel
theorem c1777tlrrr_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777tlrrr.values = true := by
  decide +kernel
theorem c1777tlrr_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1842574513849) c1777tlrrl c1777tlrrr (by decide +kernel) c1777tlrrl_closed c1777tlrrr_closed
theorem c1777tlr_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1038009) c1777tlrl c1777tlrr (by decide +kernel) c1777tlrl_closed c1777tlrr_closed
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1875414650715880) c1777tll c1777tlr (by decide +kernel) c1777tll_closed c1777tlr_closed
theorem c1777trlll_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777trlll.values = true := by
  decide +kernel
theorem c1777trllr_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777trllr.values = true := by
  decide +kernel
theorem c1777trll_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 730144441218) c1777trlll c1777trllr (by decide +kernel) c1777trlll_closed c1777trllr_closed
theorem c1777trlrl_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777trlrl.values = true := by
  decide +kernel
theorem c1777trlrr_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777trlrr.values = true := by
  decide +kernel
theorem c1777trlr_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1888656034866526) c1777trlrl c1777trlrr (by decide +kernel) c1777trlrl_closed c1777trlrr_closed
theorem c1777trl_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 731196104610) c1777trll c1777trlr (by decide +kernel) c1777trll_closed c1777trlr_closed
theorem c1777trrll_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777trrll.values = true := by
  decide +kernel
theorem c1777trrlr_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777trrlr.values = true := by
  decide +kernel
theorem c1777trrl_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 58604862305654) c1777trrll c1777trrlr (by decide +kernel) c1777trrll_closed c1777trrlr_closed
theorem c1777trrrl_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777trrrl.values = true := by
  decide +kernel
theorem c1777trrrr_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777trrrr.values = true := by
  decide +kernel
theorem c1777trrr_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1888656034889003) c1777trrrl c1777trrrr (by decide +kernel) c1777trrrl_closed c1777trrrr_closed
theorem c1777trr_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1051661315) c1777trrl c1777trrr (by decide +kernel) c1777trrl_closed c1777trrr_closed
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 55834604918) c1777trl c1777trr (by decide +kernel) c1777trl_closed c1777trr_closed
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 3) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1888592683062969) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 396645257
noncomputable def c1778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3038cc303c40300c33032
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1778t⟩
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  decide +kernel
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 396645277
noncomputable def c1779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc3330c3c330383f2cfc8f0e03cb032ccc830c00c033003c70f2
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1779t⟩
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  decide +kernel
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 396645297
noncomputable def c1780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3030cc0e3c38cc3c3cb032ccc830c00c033003c73f2
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1780t⟩
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  decide +kernel
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 396645337
noncomputable def c1781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f3f23038f0ec0cb33200c030c03c70f2
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1781t⟩
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  decide +kernel
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 1676645357
noncomputable def c1782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc33f0cc0ec3cb3f23c3b332c0c8c3200c4030003030c03c4f32
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1782t⟩
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  decide +kernel
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 4236645357
noncomputable def c1783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc80f230c8332ccc80f100c830c00c033000c7032
noncomputable def c1783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3033c0c3330c3c3303830e0fcb3f20038f0e
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1783t⟩
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tl.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tr.values = true := by
  decide +kernel
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 5516645357
noncomputable def c1784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f2cfc8c32ccc8f3200c40f100c03300c33032
noncomputable def c1784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfc3003c30f030ccc33c380030c0c3c3
noncomputable def c1784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1784tl c1784tr
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1784t⟩
theorem c1784tl_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tl.values = true := by
  decide +kernel
theorem c1784tr_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tr.values = true := by
  decide +kernel
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1784tl c1784tr (by decide +kernel) c1784tl_closed c1784tr_closed
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 8076645357
noncomputable def c1785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc33f0cc0ec3cb3f23c3b332c0c8c3200c40300cc030c03c4f32
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1785t⟩
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  decide +kernel
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 9356645357
noncomputable def c1786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32c0c8c32ccc833100c030c00c40f1
noncomputable def c1786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3033cc0e33cb3f23fc8f0e
noncomputable def c1786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1786tl c1786tr
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1786t⟩
theorem c1786tl_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tl.values = true := by
  decide +kernel
theorem c1786tr_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tr.values = true := by
  decide +kernel
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1786tl c1786tr (by decide +kernel) c1786tl_closed c1786tr_closed
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 10636645357
noncomputable def c1787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332c0c8c320cc803100c03300c300f1
noncomputable def c1787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0cf0ec3cb3f230380c3
noncomputable def c1787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1787tl c1787tr
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1787t⟩
theorem c1787tl_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tl.values = true := by
  decide +kernel
theorem c1787tr_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tr.values = true := by
  decide +kernel
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1787tl c1787tr (by decide +kernel) c1787tl_closed c1787tr_closed
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 11916645357
noncomputable def c1788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc33f0cf0ecfc8c0e0c0cf3230cb33203c40300c30031c0cb0f2
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1788t⟩
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  decide +kernel
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 17036645357
noncomputable def c1789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff330cfc3303b0f2cfc8f0ecccb03230c803100c030c03c4f32
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1789t⟩
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  decide +kernel
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 23436645357
noncomputable def c1790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32c0c8c32ccc803100c03300c300f1
noncomputable def c1790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c33f0cf0e0fcb3f23038cc3
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1790t⟩
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tl.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tr.values = true := by
  decide +kernel
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 24716645357
noncomputable def c1791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb03230c803100c03300c300f1
noncomputable def c1791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c33f0cf0ec3cb3f23038cc3
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1791t⟩
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tl.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tr.values = true := by
  decide +kernel
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 396645377
noncomputable def c1792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc33c3b3f230380c3ccc8032c0c830c00c033003c70f2
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1792t⟩
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  decide +kernel
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 396645397
noncomputable def c1793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc33038f0e000f332c3c80f100c030cc0cb3f2
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1793t⟩
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793t.values = true := by
  decide +kernel
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 396709437
noncomputable def c1794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80f10f34ff000c033033c033c
noncomputable def c1794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c0c3330cc0ecccb0f2cfc8f0e
noncomputable def c1794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1794tl c1794tr
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1794t⟩
theorem c1794tl_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tl.values = true := by
  decide +kernel
theorem c1794tr_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tr.values = true := by
  decide +kernel
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1794tl c1794tr (by decide +kernel) c1794tl_closed c1794tr_closed
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 396717437
noncomputable def c1795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30c0ccc3303b0f2cfc8f0ec0c80f10f34ff000c0cf00cf3332
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1795t⟩
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795t.values = true := by
  decide +kernel
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 396789437
noncomputable def c1796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80f10ff4ff000c033033c033c
noncomputable def c1796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0cc0ec3c83f2cfc8f0e
noncomputable def c1796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1796tl c1796tr
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1796t⟩
theorem c1796tl_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tl.values = true := by
  decide +kernel
theorem c1796tr_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tr.values = true := by
  decide +kernel
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1796tl c1796tr (by decide +kernel) c1796tl_closed c1796tr_closed
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 396797437
noncomputable def c1797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0ccc30f0cc0ec3cb3f23c3b03203c43fd3fc00300cc0cf00cf3332
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1797t⟩
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  decide +kernel
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 396645457
noncomputable def c1798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3c0c8c0ef0380f133c4f3c00c033cfcf3cf1
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1798t⟩
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798t.values = true := by
  decide +kernel
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 1676645477
noncomputable def c1799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33c8c0e330c0f100c033c03f3032
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1799t⟩
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  decide +kernel
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 4236645477
noncomputable def c1800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c83f2ccc80f2c3c8032c0c833c00c033003c4332
noncomputable def c1800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0c3cf030ccc30f0cf0e0338c0e3fc800e0c383ce
noncomputable def c1800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1800tl c1800tr
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1800t⟩
theorem c1800tl_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tl.values = true := by
  decide +kernel
theorem c1800tr_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tr.values = true := by
  decide +kernel
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1800tl c1800tr (by decide +kernel) c1800tl_closed c1800tr_closed
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 5516645477
noncomputable def c1801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c003330c00fc0c8cf200c033c03c4c0e
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1801t⟩
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801t.values = true := by
  decide +kernel
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 8076645477
noncomputable def c1802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cfc3303b3f23fc8f0ec3cb032ccc833c00c033003c4cf2
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1802t⟩
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  decide +kernel
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 9356645477
noncomputable def c1803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff23038cc303c703200c033c0cc4cf2
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1803t⟩
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803t.values = true := by
  decide +kernel
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 10636645477
noncomputable def c1804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c8332ccc80f100c03300cf3032
noncomputable def c1804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc33f0cf0ecfc8ff230380c3
noncomputable def c1804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1804tl c1804tr
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1804t⟩
theorem c1804tl_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tl.values = true := by
  decide +kernel
theorem c1804tr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tr.values = true := by
  decide +kernel
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1804tl c1804tr (by decide +kernel) c1804tl_closed c1804tr_closed
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 11916645477
noncomputable def c1805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cfc33c38ff2303830333cb332c3c80f100c033cc0cb3f2
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1805t⟩
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  decide +kernel
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 14476645477
noncomputable def c1806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cbcfc03c7f3c00c033c3cf0cfc
noncomputable def c1806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccc3f3c8c0ef03bcc3
noncomputable def c1806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1806tl c1806tr
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1806t⟩
theorem c1806tl_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tl.values = true := by
  decide +kernel
theorem c1806tr_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tr.values = true := by
  decide +kernel
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1806tl c1806tr (by decide +kernel) c1806tl_closed c1806tr_closed
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 18316645477
noncomputable def c1807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f1c0cbc320cf0f3c00c0c3cf0f3f3c
noncomputable def c1807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff30fc3f303bc03330ccff
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1807t⟩
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tl.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tr.values = true := by
  decide +kernel
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 23436645477
noncomputable def c1808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cb332c3c80f100c03300cf3032
noncomputable def c1808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c33f0cf0ecfc8ff23038cc3
noncomputable def c1808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1808tl c1808tr
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1808t⟩
theorem c1808tl_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tl.values = true := by
  decide +kernel
theorem c1808tr_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tr.values = true := by
  decide +kernel
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1808tl c1808tr (by decide +kernel) c1808tl_closed c1808tr_closed
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 24716645477
noncomputable def c1809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c33f0cf0e3fc8c0e330ccf2cccb0f203c40300cc033cc0cb3f2
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1809t⟩
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  decide +kernel
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 396645497
noncomputable def c1810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3038cc303c40300cf3032
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1810t⟩
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  decide +kernel
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 396661537
noncomputable def c1811tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x441003e9fd00000003281822a7feb2a208e80facd8041003e9fd20881f4f9a0000a7feb2a000000fa794000000006000001f4f18000207d3e68000a9ffaca8
noncomputable def c1811tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20881ffa4654410001fba51047f59855822003e91940081ffa4654411a7ceb040007f598550001fd6605400069f3ac10411a7ceb041047f59855
noncomputable def c1811tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 111030913) c1811tll c1811tlr
noncomputable def c1811trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15403e98f815500fa63e000a7d3d4391db0000b1e823a0002c7bb6b0000382476c0000e091041f59875441003ffba41041f5987501540000e08002800050e
noncomputable def c1811trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x11db0007d5b823a001f56c05500ffd33055403ff4cd15500ffd33aa98001ffaa08e8007b7e002a7d3d53a08a9f4f54e2a98001ffa80028007d2b
noncomputable def c1811tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1191049143870) c1811trl c1811trr
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69794266857) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7f9ffa01f47d3c0038000), (unpackWindows 13 3 5 0x411d476d045400ac11000208aa815500aa441008200028000), c1811t⟩
theorem c1811tll_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tll.values = true := by
  decide +kernel
theorem c1811tlr_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tlr.values = true := by
  decide +kernel
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 111030913) c1811tll c1811tlr (by decide +kernel) c1811tll_closed c1811tlr_closed
theorem c1811trl_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811trl.values = true := by
  decide +kernel
theorem c1811trr_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811trr.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1191049143870) c1811trl c1811trr (by decide +kernel) c1811trl_closed c1811trr_closed
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69794266857) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 396709537
noncomputable def c1812tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf100cf00f3c003c43f30000c003300ccc00cf0
noncomputable def c1812tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c8c0f2c33c80332033370032300cb00f2
noncomputable def c1812tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1812tll c1812tlr
noncomputable def c1812trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0e30c38330e33c38c00e30fcb0ff233fc8300e
noncomputable def c1812trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c33c333f0c0cc30f338c0c30c30cc3c3
noncomputable def c1812tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1812trl c1812trr
noncomputable def c1812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1812tl c1812tr
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1812t⟩
theorem c1812tll_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tll.values = true := by
  decide +kernel
theorem c1812tlr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tlr.values = true := by
  decide +kernel
theorem c1812tl_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1812tll c1812tlr (by decide +kernel) c1812tll_closed c1812tlr_closed
theorem c1812trl_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812trl.values = true := by
  decide +kernel
theorem c1812trr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812trr.values = true := by
  decide +kernel
theorem c1812tr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1812trl c1812trr (by decide +kernel) c1812trl_closed c1812trr_closed
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1812tl c1812tr (by decide +kernel) c1812tl_closed c1812tr_closed
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 396717537
noncomputable def c1813tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd00cf000f100fc43f30000c00c300ccc00cf0
noncomputable def c1813tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cb0f3233ccb0332300cb0c32330c8c332
noncomputable def c1813tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1813tll c1813tlr
noncomputable def c1813trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c383c0e30c38300ec0fcb0ff230038cc0e
noncomputable def c1813trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f0c3cc330f0c30c30f33803033030cccc3
noncomputable def c1813tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1813trl c1813trr
noncomputable def c1813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199922) c1813tl c1813tr
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1813t⟩
theorem c1813tll_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tll.values = true := by
  decide +kernel
theorem c1813tlr_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tlr.values = true := by
  decide +kernel
theorem c1813tl_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1813tll c1813tlr (by decide +kernel) c1813tll_closed c1813tlr_closed
theorem c1813trl_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813trl.values = true := by
  decide +kernel
theorem c1813trr_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813trr.values = true := by
  decide +kernel
theorem c1813tr_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1813trl c1813trr (by decide +kernel) c1813trl_closed c1813trr_closed
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199922) c1813tl c1813tr (by decide +kernel) c1813tl_closed c1813tr_closed
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1815M : Machine 4 := unpackMachine4 396789537
noncomputable def c1815tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf100cf00f3c003c43f30000c0333003cc00cf0
noncomputable def c1815tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcb0cf2333cb00f2033f70032300c8c0f2
noncomputable def c1815tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1815tll c1815tlr
noncomputable def c1815trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0e30c38330e33c38c00e30fcb0ff233fc8300e
noncomputable def c1815trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c0fc333f0cc3c30f338c0c30c30c33c3
noncomputable def c1815tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1815trl c1815trr
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1815t⟩
theorem c1815tll_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tll.values = true := by
  decide +kernel
theorem c1815tlr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tlr.values = true := by
  decide +kernel
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1815tll c1815tlr (by decide +kernel) c1815tll_closed c1815tlr_closed
theorem c1815trl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trl.values = true := by
  decide +kernel
theorem c1815trr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trr.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1815trl c1815trr (by decide +kernel) c1815trl_closed c1815trr_closed
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 396797537
noncomputable def c1816tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf100cf00f3c003c43f30000c0333003cc00cf0
noncomputable def c1816tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fcb0cf2333cb00f2033f70032300c8c0f2
noncomputable def c1816tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1816tll c1816tlr
noncomputable def c1816trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc38330e33c38300ec3fc8cff230038c30e
noncomputable def c1816trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c33c333f0c03c30f338c0c30c30cc3c3
noncomputable def c1816tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1816trl c1816trr
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1816t⟩
theorem c1816tll_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tll.values = true := by
  decide +kernel
theorem c1816tlr_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tlr.values = true := by
  decide +kernel
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1816tll c1816tlr (by decide +kernel) c1816tll_closed c1816tlr_closed
theorem c1816trl_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816trl.values = true := by
  decide +kernel
theorem c1816trr_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816trr.values = true := by
  decide +kernel
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1816trl c1816trr (by decide +kernel) c1816trl_closed c1816trr_closed
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 396645557
noncomputable def c1817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f3f23038f0ec0cb33200c033c03c70f2
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1817t⟩
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  decide +kernel
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 396645577
noncomputable def c1818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc33c3b3f23038cc303cb032ccc833c00c033003c70f2
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1818t⟩
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  decide +kernel
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 396645597
noncomputable def c1819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0cf0ecfc8c0e030f032ccc833c00c033003c70f2
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1819t⟩
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  decide +kernel
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 460661217
noncomputable def c1820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3038cc30c3403003c7032
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1820t⟩
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  decide +kernel
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 8140669217
noncomputable def c1821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2c0cb33203c80f100c03300cc430d
noncomputable def c1821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330c3c33f0cc0e0fcb3f23fc8f0e
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1821t⟩
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tl.values = true := by
  decide +kernel
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tr.values = true := by
  decide +kernel
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 20940669217
noncomputable def c1822tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad507cb67a0b541f2d9e845507cb67a2a8d1f2d9c000000000600000672d1802a347cb67000541f2d9e8
noncomputable def c1822tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d6b96cea84a8ae5b3aa1aa2b96cea84002e5b3aa10001968ca040001f2e281000003d945405ae5b3aa1
noncomputable def c1822tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1822tlll c1822tllr
noncomputable def c1822tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad5196ceba4b5465b3ae9455196ceba6a8d00f6ac1ad6b96cea851a800f6ac12a3403dab0405465b3ae9
noncomputable def c1822tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15003e74db508000081e46a000020780029f2d40e84200000e0b5080000382000a0001038002e72d40e
noncomputable def c1822tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579202) c1822tlrl c1822tlrr
noncomputable def c1822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192631155361) c1822tll c1822tlr
noncomputable def c1822trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16a7cb513ab541f39d36000a03e72e8b541f39d36455003e74dab5400f9d3601507ce74d91541f39d36
noncomputable def c1822trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d6b9cb5138a8ae72d44eaa2b9cb513ab5a9f2d44eaa2a7cb5138b5a9f2d44e456a7cb513805ae72d44e
noncomputable def c1822trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724405769294) c1822trll c1822trlr
noncomputable def c1822trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a3403e6198a8d0007866aa34001e1991aa8007cdaad6b9cb51380050007cdad42a001f3691a80007866
noncomputable def c1822trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaa3403e5b5d1a800f96d72a3403e5b5f5080007b4300007ce5a5c0028007b23000003e5cad1a80007b43
noncomputable def c1822trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2924068444262) c1822trrl c1822trrr
noncomputable def c1822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192632702030) c1822trl c1822trr
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778463845686) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xf9c80f9ce5a7cb40038000), (unpackWindows 16 3 5 0xaa34546ab5aa2b52d6b5454a8a80b546a1a842b5422a82d5002a00028000), c1822t⟩
theorem c1822tlll_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tlll.values = true := by
  decide +kernel
theorem c1822tllr_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tllr.values = true := by
  decide +kernel
theorem c1822tll_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1822tlll c1822tllr (by decide +kernel) c1822tlll_closed c1822tllr_closed
theorem c1822tlrl_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tlrl.values = true := by
  decide +kernel
theorem c1822tlrr_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tlrr.values = true := by
  decide +kernel
theorem c1822tlr_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579202) c1822tlrl c1822tlrr (by decide +kernel) c1822tlrl_closed c1822tlrr_closed
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192631155361) c1822tll c1822tlr (by decide +kernel) c1822tll_closed c1822tlr_closed
theorem c1822trll_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822trll.values = true := by
  decide +kernel
theorem c1822trlr_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822trlr.values = true := by
  decide +kernel
theorem c1822trl_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724405769294) c1822trll c1822trlr (by decide +kernel) c1822trll_closed c1822trlr_closed
theorem c1822trrl_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822trrl.values = true := by
  decide +kernel
theorem c1822trrr_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822trrr.values = true := by
  decide +kernel
theorem c1822trr_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2924068444262) c1822trrl c1822trrr (by decide +kernel) c1822trrl_closed c1822trrr_closed
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192632702030) c1822trl c1822trr (by decide +kernel) c1822trl_closed c1822trr_closed
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778463845686) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 8140677217
noncomputable def c1823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c0cb332c3c80f100c03300cc430d
noncomputable def c1823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c33f0c0c33fc8c0e3c38cc3
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1823t⟩
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tl.values = true := by
  decide +kernel
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tr.values = true := by
  decide +kernel
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 20940677217
noncomputable def c1824tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff00ffc33ff03ffc0cff0000c00ff0c3fc3cff0
noncomputable def c1824tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc40ff1c3fc400f1c0cc4c331f0cc700f1
noncomputable def c1824tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1824tlll c1824tllr
noncomputable def c1824tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcdc0c34c30df0c37fff10ffc73ff13ffc4030d
noncomputable def c1824tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cbffcd000cb3fcd33f37cfcd0ff34ffcd
noncomputable def c1824tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c1824tlrl c1824tlrr
noncomputable def c1824tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c1824tll c1824tlr
noncomputable def c1824trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cec0338c0cef0338300ecc3c8000ec003800ce
noncomputable def c1824trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f3bf3ce03f3b33ce30f3bc3ce0cf38f3ce
noncomputable def c1824trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197582) c1824trll c1824trlr
noncomputable def c1824trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30c00c3c030cffcef3f383fcecff3bffce
noncomputable def c1824trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fff0fff33fffc3ff00fff03ff30ffc0fff
noncomputable def c1824trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209091) c1824trrl c1824trrr
noncomputable def c1824tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c1824trl c1824trr
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1824t⟩
theorem c1824tlll_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tlll.values = true := by
  decide +kernel
theorem c1824tllr_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tllr.values = true := by
  decide +kernel
theorem c1824tll_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1824tlll c1824tllr (by decide +kernel) c1824tlll_closed c1824tllr_closed
theorem c1824tlrl_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tlrl.values = true := by
  decide +kernel
theorem c1824tlrr_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tlrr.values = true := by
  decide +kernel
theorem c1824tlr_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c1824tlrl c1824tlrr (by decide +kernel) c1824tlrl_closed c1824tlrr_closed
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c1824tll c1824tlr (by decide +kernel) c1824tll_closed c1824tlr_closed
theorem c1824trll_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824trll.values = true := by
  decide +kernel
theorem c1824trlr_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824trlr.values = true := by
  decide +kernel
theorem c1824trl_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197582) c1824trll c1824trlr (by decide +kernel) c1824trll_closed c1824trlr_closed
theorem c1824trrl_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824trrl.values = true := by
  decide +kernel
theorem c1824trrr_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824trrr.values = true := by
  decide +kernel
theorem c1824trr_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209091) c1824trrl c1824trrr (by decide +kernel) c1824trrl_closed c1824trrr_closed
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c1824trl c1824trr (by decide +kernel) c1824trl_closed c1824trr_closed
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 460693217
noncomputable def c1825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f3f23038f0ec0cb33200c00f10c370f2
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1825t⟩
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  decide +kernel
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 8140701217
noncomputable def c1826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc33f0cc0ec3cb3f23c3b332c0c8c3203c40300cc00310c34f32
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1826t⟩
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  decide +kernel
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 20940701217
noncomputable def c1827tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x4551a01f2d9c0d411a01f2d9c02d51a01f2d9c0000053e72d9a00000000000180000006cded180000003d9ed1800151a01f2d9c0
noncomputable def c1827tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xd42a801f2d9e8822a801f2d9e8aa2a801f2d9e8016a801f2d9e8ad51a01f2d9c0000a801f2d9e846a0801f2d9e82a2a801f2d9e8
noncomputable def c1827tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2345370003888576) c1827tllll c1827tlllr
noncomputable def c1827tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1eca28100000b3da328100000cb66a2810000000003281456a801f2d9e8856a801f2d9e8ad6a801f2d9e8000009bda3281
noncomputable def c1827tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xd41153e5b3aa1000b53e5b3aa1015153e5b3aa1823503e5b3aa100000000f6515000053e5b3aa12a3503e5b3aa1aa3503e5b3aa1
noncomputable def c1827tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3462083861) c1827tllrl c1827tllrr
noncomputable def c1827tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 798967028963816) c1827tlll c1827tllr
noncomputable def c1827tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xaa2b53e5b3aa12a2b53e5b3aa1822b53e5b3aa146a153e5b3aa1455153e5b3aa1855153e5b3aa1ad5153e5b3aa1016b53e5b3aa1
noncomputable def c1827tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x151a000f6ac182350000f6ac1aa350000f6ac1ad6b53e5b3aa12d6b53e5b3aa1456b53e5b3aa1856b53e5b3aa12a350000f6ac1
noncomputable def c1827tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3732520899918497) c1827tlrll c1827tlrlr
noncomputable def c1827tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2a2a83e5b3ae946a083e5b3ae9016a83e5b3ae9ad51a000f6ac12d51a000f6ac14551a000f6ac18551a000f6ac1000a83e5b3ae9
noncomputable def c1827tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xa800000382ad6a83e5b3ae9000a801f36ae9456a83e5b3ae9aa2a83e5b3ae9d42a83e5b3ae92d6a83e5b3ae9856a83e5b3ae9
noncomputable def c1827tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2289905809701609) c1827tlrrl c1827tlrrr
noncomputable def c1827tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3730754623204033) c1827tlrl c1827tlrr
noncomputable def c1827tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 797237170616993) c1827tll c1827tlr
noncomputable def c1827trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x5000f67aaaa3500000081e00005ce5b37aa000053d9ed40e46a1000000382000050000040e000056cded40e46a100000081e
noncomputable def c1827trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x456a8000f9d36d42a8000f9d362d6a8000f9d36822a8000f9d36000a801ecfd36016a8000f9d362a2a8000f9d36aa2a8000f9d36
noncomputable def c1827trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 724967030070) c1827trlll c1827trllr
noncomputable def c1827trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2d51501f2d44e0151501f2d44ed411501f2d44e0151a000f683ead6a8000f9d3646a0801f39d360151ace5b383e000b501f2d44e
noncomputable def c1827trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xd42b501f2d44e822b501f2d44eaa2b501f2d44e016b501f2d44e8551501f2d44ead51501f2d44e46a1501f2d44e2a2b501f2d44e
noncomputable def c1827trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1219448622208078) c1827trlrl c1827trlrr
noncomputable def c1827trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2347079369202998) c1827trll c1827trlr
noncomputable def c1827trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8235500007cda46a1500007cda2a35500007cda2a3503e72d44e456b501f2d44e856b501f2d44ead6b501f2d44e2a35000007cda
noncomputable def c1827trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xcb66f697ad51a00007866d411a000f98664551a0000786601515000f9cda82350000078662d51a000078668551a00007866
noncomputable def c1827trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2994335234686170) c1827trrll c1827trrlr
noncomputable def c1827trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xa801f396d78551a000f96d7ad51a000f96d72d51a000f96d70151a000f96d7d411a000f96d74551a000f96d782350000f96d70151a000f9b432a350000f96d78235000007b430000500007b2346a1000007b432a35000007b43aa35000007b43aa350000f96d7
noncomputable def c1827trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32306839) c1827trrl c1827trrr
noncomputable def c1827tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 799022863537230) c1827trl c1827trr
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3731811184149378) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0x1f39000f9000f6ce5b301ecfcb66f3e72d01f2d3d9ed6cded0000700000), (unpackWindows 40 4 5 0xad51a8551a4551a2d51ad411a0151aad6b5856b5456b52d6b5d42b5aa2b5822b52a2b5016b546a15ad51585515455152d515d411501515000b5aa350823502a35046a10ad6a8856a8456a82d6a8d42a8aa2a8822a82a2a8016a846a08000a80000500000), c1827t⟩
theorem c1827tllll_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tllll.values = true := by
  decide +kernel
theorem c1827tlllr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tlllr.values = true := by
  decide +kernel
theorem c1827tlll_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2345370003888576) c1827tllll c1827tlllr (by decide +kernel) c1827tllll_closed c1827tlllr_closed
theorem c1827tllrl_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tllrl.values = true := by
  decide +kernel
theorem c1827tllrr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tllrr.values = true := by
  decide +kernel
theorem c1827tllr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3462083861) c1827tllrl c1827tllrr (by decide +kernel) c1827tllrl_closed c1827tllrr_closed
theorem c1827tll_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 798967028963816) c1827tlll c1827tllr (by decide +kernel) c1827tlll_closed c1827tllr_closed
theorem c1827tlrll_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tlrll.values = true := by
  decide +kernel
theorem c1827tlrlr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tlrlr.values = true := by
  decide +kernel
theorem c1827tlrl_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3732520899918497) c1827tlrll c1827tlrlr (by decide +kernel) c1827tlrll_closed c1827tlrlr_closed
theorem c1827tlrrl_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tlrrl.values = true := by
  decide +kernel
theorem c1827tlrrr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tlrrr.values = true := by
  decide +kernel
theorem c1827tlrr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2289905809701609) c1827tlrrl c1827tlrrr (by decide +kernel) c1827tlrrl_closed c1827tlrrr_closed
theorem c1827tlr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3730754623204033) c1827tlrl c1827tlrr (by decide +kernel) c1827tlrl_closed c1827tlrr_closed
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 797237170616993) c1827tll c1827tlr (by decide +kernel) c1827tll_closed c1827tlr_closed
theorem c1827trlll_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827trlll.values = true := by
  decide +kernel
theorem c1827trllr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827trllr.values = true := by
  decide +kernel
theorem c1827trll_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 724967030070) c1827trlll c1827trllr (by decide +kernel) c1827trlll_closed c1827trllr_closed
theorem c1827trlrl_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827trlrl.values = true := by
  decide +kernel
theorem c1827trlrr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827trlrr.values = true := by
  decide +kernel
theorem c1827trlr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1219448622208078) c1827trlrl c1827trlrr (by decide +kernel) c1827trlrl_closed c1827trlrr_closed
theorem c1827trl_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2347079369202998) c1827trll c1827trlr (by decide +kernel) c1827trll_closed c1827trlr_closed
theorem c1827trrll_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827trrll.values = true := by
  decide +kernel
theorem c1827trrlr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827trrlr.values = true := by
  decide +kernel
theorem c1827trrl_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2994335234686170) c1827trrll c1827trrlr (by decide +kernel) c1827trrll_closed c1827trrlr_closed
theorem c1827trrr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827trrr.values = true := by
  decide +kernel
theorem c1827trr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32306839) c1827trrl c1827trrr (by decide +kernel) c1827trrl_closed c1827trrr_closed
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 799022863537230) c1827trl c1827trr (by decide +kernel) c1827trl_closed c1827trr_closed
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3731811184149378) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 8140709217
noncomputable def c1828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f200cb032ccc80f100c03300cc430d
noncomputable def c1828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc33f0cf0ecfc8ff230380c3
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1828t⟩
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tl.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tr.values = true := by
  decide +kernel
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 20940709217
noncomputable def c1829tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x556f6faf055d51dbebc2f75476faf001551dbebc15751f6faf0bdd47dbebc0b75476faf001547dbebc0aae476fac8bab91dbeb20aae1f6fac8000000006000001f6f180bab87dbeb20b751f6faf0
noncomputable def c1829tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaae00f8bc9bdefb7d6ea55c900f8bc92defb7d6ea4aabedf5ba9baafb7d6ea557bedf5ba9000bb7d6ea400030e8281000003e1854000000328155d5bdbebc2f756f6faf00001b78ca0405bedf5ba9
noncomputable def c1829tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787438041840) c1829tlll c1829tllr
noncomputable def c1829tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29f6f50e00007c30e08002800050e94a40000e0af756df5bf101540000e0b92900003822dd5b7d6fc6eae1f78bc90155b7d6fc6eae6238bc9572588e2f24aae6238bc92ab87de2f255756df5bf1
noncomputable def c1829tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x157530fbe3e0154c3ef8f8b7530fbe3e55d403ef8f805500fbe3e2dd403ef8faf7500fbe3e94a403e22c95c91f0c91e000b861f6895c9000091e000bbdbd43b929000091ee4a47c3247b92900f88b2
noncomputable def c1829tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745993486) c1829tlrl c1829tlrr
noncomputable def c1829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207804718025) c1829tll c1829tlr
noncomputable def c1829trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f7b9f6f5562dee7dbd55957b9f6f5562aae7dbd5595c900f8946016e7dbd55aeab9f6f55655d47def8f80551f7be3e2dd47def8f9575623be3e015588ef8f8b75623be3ebdd588ef8faf751f7be3e
noncomputable def c1829trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x392b9f11de2e4ae001f7895cb8007de2bdefbdbd558b7bef6f55655efbdbd55b9290007de22aafbdbd55af7bc76f556016fbdbd558b7bc76f5562aaf1dbd55aeabc76f55655ef1dbd55aeabef6f556
noncomputable def c1829trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24636749142) c1829trll c1829trlr
noncomputable def c1829trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x61874032ab8c3ee5baeae30fb96e2ab803ee5b8aae1f1196ebab87c465baeae00fb96e2ab9861e5baeae000796e5725861e5b95c9000796e572e03ef7895cbb0fbde22ab8001e5baeae618796e
noncomputable def c1829trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ab87dedf7eeae1f7b7df2ab988edf7eeae00fb7df572588edf7eeae623b7df572403edf7d5c91f11c4b572403ef12d5c90007c4b000a001f0af9290007c4be4a47c4712caae00fb7df
noncomputable def c1829trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 51361687) c1829trrl c1829trrr
noncomputable def c1829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1497768205794) c1829trl c1829trr
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3261273718334) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x1f7bc476c3ec07d80f83e23bdbe3b79f6f3e19861c0038000), (unpackWindows 16 3 5 0xbab85572f7baaf72def755caab80b75725c94af752aea2dd402a80028000), c1829t⟩
theorem c1829tlll_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tlll.values = true := by
  decide +kernel
theorem c1829tllr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tllr.values = true := by
  decide +kernel
theorem c1829tll_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787438041840) c1829tlll c1829tllr (by decide +kernel) c1829tlll_closed c1829tllr_closed
theorem c1829tlrl_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tlrl.values = true := by
  decide +kernel
theorem c1829tlrr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tlrr.values = true := by
  decide +kernel
theorem c1829tlr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745993486) c1829tlrl c1829tlrr (by decide +kernel) c1829tlrl_closed c1829tlrr_closed
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207804718025) c1829tll c1829tlr (by decide +kernel) c1829tll_closed c1829tlr_closed
theorem c1829trll_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trll.values = true := by
  decide +kernel
theorem c1829trlr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trlr.values = true := by
  decide +kernel
theorem c1829trl_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24636749142) c1829trll c1829trlr (by decide +kernel) c1829trll_closed c1829trlr_closed
theorem c1829trrl_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trrl.values = true := by
  decide +kernel
theorem c1829trrr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trrr.values = true := by
  decide +kernel
theorem c1829trr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 51361687) c1829trrl c1829trrr (by decide +kernel) c1829trrl_closed c1829trrr_closed
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1497768205794) c1829trl c1829trr (by decide +kernel) c1829trl_closed c1829trr_closed
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3261273718334) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 8140717217
noncomputable def c1830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb03230c80f100c033000c430d
noncomputable def c1830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0cf0ec3cb3f23038003
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1830t⟩
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tl.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tr.values = true := by
  decide +kernel
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 20940717217
noncomputable def c1831tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x3e18828100000000032810000066de3281000007d58828100005ac76faa8000000000018000000ab36f18000000c336f18000005c476faa8
noncomputable def c1831tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x5dbeacda200005ab36f50e00005c336f50e000aa0000038200000000f8615000aa7d638bf1000aa3e238bf1000050000050e
noncomputable def c1831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2397001237) c1831tll c1831tlr
noncomputable def c1831trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x155c01f0c96e0155701f11de20155cdbeac96e000aa3e19be3e2ab928edf58b22ab92000f88b2000aa7d59be3e01557dbeb1de2
noncomputable def c1831trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xaa3e23b7df0155c01f11c4b000aa7d63b7df0000500007c2b0000001f0c403000007d59b797000003e19b7970155cdbeb1c4b
noncomputable def c1831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3689595907) c1831trl c1831trr
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21507394978) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 4 5 0x3e23b7d63b3e19b7d59b000f88edf501f11dbeb1c476fac76fc336fab36f01f0cdbeac0000700000), (unpackWindows 4 4 5 0x155c000aa0000500000), c1831t⟩
theorem c1831tll_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831tll.values = true := by
  decide +kernel
theorem c1831tlr_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831tlr.values = true := by
  decide +kernel
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2397001237) c1831tll c1831tlr (by decide +kernel) c1831tll_closed c1831tlr_closed
theorem c1831trl_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831trl.values = true := by
  decide +kernel
theorem c1831trr_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831trr.values = true := by
  decide +kernel
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3689595907) c1831trl c1831trr (by decide +kernel) c1831trl_closed c1831trr_closed
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21507394978) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 460733237
noncomputable def c1832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e330f3fdccf43fdc0c80f1c3c700c00c0cf0333033d
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1832t⟩
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  decide +kernel
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 460733337
noncomputable def c1833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4fcc03c430c00c0cf03fc0ccc
noncomputable def c1833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0cf0e330f3f2c0cb332c3c8c0e
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1833t⟩
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tl.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tr.values = true := by
  decide +kernel
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 460733357
noncomputable def c1834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30ff703230380f100c0cf0333033d
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1834t⟩
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834t.values = true := by
  decide +kernel
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 460733437
noncomputable def c1835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf7cfc03c433df3c3c3c00c3c3033c0cfc
noncomputable def c1835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3c0c8c0e330cffd33f7cfd0ff7ffd
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1835t⟩
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tl.values = true := by
  decide +kernel
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tr.values = true := by
  decide +kernel
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 460733477
noncomputable def c1836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf40f10cf4cfc00c0cf0f3c3cfc
noncomputable def c1836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc0e330f0320ff4ffdfff4c0e
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1836t⟩
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tl.values = true := by
  decide +kernel
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tr.values = true := by
  decide +kernel
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 460733557
noncomputable def c1837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30ff703230380f100c0cf033f033d
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1837t⟩
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  decide +kernel
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1838M : Machine 4 := unpackMachine4 460741217
noncomputable def c1838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3c0c8c0ef03833d3cf4cf100c00f1f3c7f3d
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1838t⟩
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  decide +kernel
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 8140749217
noncomputable def c1839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cfc3303b3f23fc8f0ec3cb032ccc80f100c03300cf4cf2
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1839t⟩
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  decide +kernel
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 20940749217
noncomputable def c1840tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc03ff0cffc0cff0000c00ff0c3fc3cff0
noncomputable def c1840tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc700f103fc7c33100cc7033130cc400f1
noncomputable def c1840tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1840tlll c1840tllr
noncomputable def c1840tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf4033dc0cf4fff1f3fc43ff1cffc7fff1
noncomputable def c1840tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffff73ffd3fff7cffd03ff70ffd33ff43ffd
noncomputable def c1840tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246589) c1840tlrl c1840tlrr
noncomputable def c1840tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c1840tll c1840tlr
noncomputable def c1840trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0338300e00338000e300c830f2cc3cb000e
noncomputable def c1840trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3833ceccf38c3cef033803cec0f3bc3ce
noncomputable def c1840trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1840trll c1840trlr
noncomputable def c1840trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fff03ff30fff30c3c030c30c300fffffcecff38ffcef3f380fcec3f38cfce0ff3800c3
noncomputable def c1840tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c1840trl c1840trr
noncomputable def c1840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1840tl c1840tr
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1840t⟩
theorem c1840tlll_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tlll.values = true := by
  decide +kernel
theorem c1840tllr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tllr.values = true := by
  decide +kernel
theorem c1840tll_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1840tlll c1840tllr (by decide +kernel) c1840tlll_closed c1840tllr_closed
theorem c1840tlrl_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tlrl.values = true := by
  decide +kernel
theorem c1840tlrr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tlrr.values = true := by
  decide +kernel
theorem c1840tlr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246589) c1840tlrl c1840tlrr (by decide +kernel) c1840tlrl_closed c1840tlrr_closed
theorem c1840tl_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c1840tll c1840tlr (by decide +kernel) c1840tll_closed c1840tlr_closed
theorem c1840trll_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840trll.values = true := by
  decide +kernel
theorem c1840trlr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840trlr.values = true := by
  decide +kernel
theorem c1840trl_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1840trll c1840trlr (by decide +kernel) c1840trll_closed c1840trlr_closed
theorem c1840trr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840trr.values = true := by
  decide +kernel
theorem c1840tr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c1840trl c1840trr (by decide +kernel) c1840trl_closed c1840trr_closed
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1840tl c1840tr (by decide +kernel) c1840tl_closed c1840tr_closed
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 460757217
noncomputable def c1841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3038cc30cf403003c7032
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1841t⟩
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841t.values = true := by
  decide +kernel
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 3020773217
noncomputable def c1842tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x721c03c76c2a8700f1db0755003c76c2b5400f1db02a1c03c76c10e400f1db02d5003c76c0000476b180000000006000001ecb180015003c76c115400f1db0
noncomputable def c1842tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16a78eea84a8a9e3baa12a1c78eea85c871e3baa1aa1c78eea84000663b595000a7cdaa840006d632810000000ca040005963281000003d96540029e3baa1
noncomputable def c1842tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703798704) c1842tlll c1842tllr
noncomputable def c1842tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x755003daae6b5400f6ab9439003daae4b5400f6ab9455003daae5d5a9e3baa1ad6a78eea84b5a9e3baa1aa2a78eea850ea9e3baa1456a78eea8405400f6ab9
noncomputable def c1842tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1c8600078e5aa18001e395c8700f6ac9aa1c03dab24a8600078e5755078eeae6b541e3bab9439078eeae4b541e3bab9455078eeae4a8700f6ac9
noncomputable def c1842tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22580279993) c1842tlrl c1842tlrr
noncomputable def c1842tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1961355360929) c1842tll c1842tlr
noncomputable def c1842trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15198edcb8b540007746aa1c00024790e9000091e015003d9cb8002800040e000a7b2d0390e90000382015803e6394054000038274a40000e08002c76b40e
noncomputable def c1842trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1c870007966016a03c51baa8a8007cda43aa001f36805a80f9cda2a1c001f368a8a8007cda7550001dd1ab540007746439003e5d19c8a8007cda
noncomputable def c1842trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1190779713350) c1842trll c1842trlr
noncomputable def c1842trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a1c001ed2dc870007b4b2a1c7cc51b80028007b23015003e6ced15a80f146e756a03c51b90ea80f146e722a03c51baa8a80f146e2d6a03c51bab5a80f146e
noncomputable def c1842trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2a8700f9657000a7ce595eb5400f96572a1c03e595dc8700f96572d5003e595d15400f965743a4001ed2c05400f9657439003e595dd5400f9657
noncomputable def c1842trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2922456841035) c1842trrl c1842trrr
noncomputable def c1842tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724374066286) c1842trl c1842trr
noncomputable def c1842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1161251813605) c1842tl c1842tr
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x663b01f203d8f9880f18ed67b2c0038000), (unpackWindows 21 3 5 0x56b5756a8ad4b5aa1d5aa2ae454a8a80b543a55439c87150ead50eaa115416a8439002a00028000), c1842t⟩
theorem c1842tlll_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tlll.values = true := by
  decide +kernel
theorem c1842tllr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tllr.values = true := by
  decide +kernel
theorem c1842tll_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703798704) c1842tlll c1842tllr (by decide +kernel) c1842tlll_closed c1842tllr_closed
theorem c1842tlrl_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tlrl.values = true := by
  decide +kernel
theorem c1842tlrr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tlrr.values = true := by
  decide +kernel
theorem c1842tlr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22580279993) c1842tlrl c1842tlrr (by decide +kernel) c1842tlrl_closed c1842tlrr_closed
theorem c1842tl_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1961355360929) c1842tll c1842tlr (by decide +kernel) c1842tll_closed c1842tlr_closed
theorem c1842trll_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842trll.values = true := by
  decide +kernel
theorem c1842trlr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842trlr.values = true := by
  decide +kernel
theorem c1842trl_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1190779713350) c1842trll c1842trlr (by decide +kernel) c1842trll_closed c1842trlr_closed
theorem c1842trrl_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842trrl.values = true := by
  decide +kernel
theorem c1842trrr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842trrr.values = true := by
  decide +kernel
theorem c1842trr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2922456841035) c1842trrl c1842trrr (by decide +kernel) c1842trrl_closed c1842trrr_closed
theorem c1842tr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724374066286) c1842trl c1842trr (by decide +kernel) c1842trl_closed c1842trr_closed
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1161251813605) c1842tl c1842tr (by decide +kernel) c1842tl_closed c1842tr_closed
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 4300773217
noncomputable def c1843tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x641803d2704ac800f49c12b1803d27058c600f49c1831803d270400000f4595000a7bd26840000003281000000006000001e8b1800001458ca0405600f49c1
noncomputable def c1843tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a1c001ef48ac98007bd283200002079908000081e015003d1cb8002800040e000a7a2d0399080000382832003d2704054000038284200000e098c8000081e
noncomputable def c1843tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702955534785) c1843tll c1843tlr
noncomputable def c1843trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15003de8ecac80007a432b20001e17805600f785e000a001e88d8c6000785e8318001e17805980f7bd28326001ef499098007bd22b18001e179906000785e
noncomputable def c1843trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20c800f764f000a7bdd93d90600f764f2b2003dd93d8c800f764f2b1803dd93d8c600f764f8320001e90d9080007a43015803dd93e0c600f764f
noncomputable def c1843tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702954564163) c1843trl c1843trr
noncomputable def c1843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1703357217746) c1843tl c1843tr
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf701e87a2c0038000), (unpackWindows 12 3 5 0x642106418c81590641906318c6158c015802a00028000), c1843t⟩
theorem c1843tll_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843tll.values = true := by
  decide +kernel
theorem c1843tlr_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843tlr.values = true := by
  decide +kernel
theorem c1843tl_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702955534785) c1843tll c1843tlr (by decide +kernel) c1843tll_closed c1843tlr_closed
theorem c1843trl_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843trl.values = true := by
  decide +kernel
theorem c1843trr_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843trr.values = true := by
  decide +kernel
theorem c1843tr_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702954564163) c1843trl c1843trr (by decide +kernel) c1843trl_closed c1843trr_closed
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1703357217746) c1843tl c1843tr (by decide +kernel) c1843tl_closed c1843tr_closed
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 5580773217
noncomputable def c1844tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x939c00237240029f36aa9739c002372400059a3281000000006000001ecd1800000000ca0400000f6695
noncomputable def c1844tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15403da0da4ed8000ca294b600032880029ecd50e74a400237240550000382000a0001439ced8000ca2
noncomputable def c1844tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553089658313) c1844tll c1844tlr
noncomputable def c1844trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa7ce5d5c0028007b2b015403e6d0e5290000403016a03e7369ce9000040393a4000100dd29000091f
noncomputable def c1844trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x74a40065dbe4e7001976f949c0065dbc05700f9967939c000259e52700009672ba4001e59dce7001976f
noncomputable def c1844tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986153941351) c1844trl c1844trr
noncomputable def c1844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732291955930) c1844tl c1844tr
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf901ec7b340038000), (unpackWindows 9 3 5 0x3a522ba5293a4e739ce015c02a80028000), c1844t⟩
theorem c1844tll_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844tll.values = true := by
  decide +kernel
theorem c1844tlr_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844tlr.values = true := by
  decide +kernel
theorem c1844tl_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553089658313) c1844tll c1844tlr (by decide +kernel) c1844tll_closed c1844tlr_closed
theorem c1844trl_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844trl.values = true := by
  decide +kernel
theorem c1844trr_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844trr.values = true := by
  decide +kernel
theorem c1844tr_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986153941351) c1844trl c1844trr (by decide +kernel) c1844trl_closed c1844trr_closed
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732291955930) c1844tl c1844tr (by decide +kernel) c1844tl_closed c1844tr_closed
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 9420773217
noncomputable def c1845tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303f2c33c8fcf2c03cb0032300c8f0f200cf400f100fc43331000c00cf00fcc40f3d
noncomputable def c1845tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf30f0cc0c30c30ccfc30c338c30e33c38c00ec3fc8fff20c0383cce
noncomputable def c1845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1845tl c1845tr
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1845t⟩
theorem c1845tl_closed : every (GhostNGram.checkLocal c1845M c1845S 2) c1845tl.values = true := by
  decide +kernel
theorem c1845tr_closed : every (GhostNGram.checkLocal c1845M c1845S 2) c1845tr.values = true := by
  decide +kernel
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 2) c1845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1845tl c1845tr (by decide +kernel) c1845tl_closed c1845tr_closed
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 10700773217
noncomputable def c1846tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c800f100fc4033d0ccc40f31000c00cf000cc43f31
noncomputable def c1846tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc8fcf200fcb03f23c3cb0cf203ccb00f20c3c83cf2
noncomputable def c1846tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1846tll c1846tlr
noncomputable def c1846trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc338c30e03c38cf0e3ffc8c00e03fcb0ff20ffc8300e
noncomputable def c1846trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c03cf0cf3c0fcf30f0c0fc33030c30c30330ccfc3
noncomputable def c1846tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c1846trl c1846trr
noncomputable def c1846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1846tl c1846tr
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1846t⟩
theorem c1846tll_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tll.values = true := by
  decide +kernel
theorem c1846tlr_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tlr.values = true := by
  decide +kernel
theorem c1846tl_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1846tll c1846tlr (by decide +kernel) c1846tll_closed c1846tlr_closed
theorem c1846trl_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846trl.values = true := by
  decide +kernel
theorem c1846trr_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846trr.values = true := by
  decide +kernel
theorem c1846tr_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c1846trl c1846trr (by decide +kernel) c1846trl_closed c1846trr_closed
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1846tl c1846tr (by decide +kernel) c1846tl_closed c1846tr_closed
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 11980773217
noncomputable def c1847tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c8303200fc4033dc00c833310fcc40031000c00cf0030c400f1
noncomputable def c1847tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c8fcf20fccb00f23c3c83332c3ccb0332330c83c3230cc8cf32
noncomputable def c1847tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199730) c1847tll c1847tlr
noncomputable def c1847trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3380c0330c38cf0e0c338300e33038fff23cfcb0ff2300383c0e
noncomputable def c1847trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c0f0f0033c0ccf0f30cc3c33030c30c33330ccfc3
noncomputable def c1847tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 771) c1847trl c1847trr
noncomputable def c1847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1847tl c1847tr
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1847t⟩
theorem c1847tll_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tll.values = true := by
  decide +kernel
theorem c1847tlr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tlr.values = true := by
  decide +kernel
theorem c1847tl_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199730) c1847tll c1847tlr (by decide +kernel) c1847tll_closed c1847tlr_closed
theorem c1847trl_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847trl.values = true := by
  decide +kernel
theorem c1847trr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847trr.values = true := by
  decide +kernel
theorem c1847tr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 771) c1847trl c1847trr (by decide +kernel) c1847trl_closed c1847trr_closed
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1847tl c1847tr (by decide +kernel) c1847tl_closed c1847tr_closed
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 17100773217
noncomputable def c1848tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6c1a03d2704ad800f49c12b5a03d2705ad680f49c1835a03d270400000f4595000a7bd26840000003281000000006000001e8b1800001458ca0405680f49c1
noncomputable def c1848tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a1c001ef48ad98007bd283600002079b08000081e015003d1cb8002800040e000a7a2d039b080000382836003d2704054000038284200000e09ad8000081e
noncomputable def c1848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844689455553) c1848tll c1848tlr
noncomputable def c1848trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15003de8ecad80007a432b60001e17805680f785e000a001e88dad6800785e835a001e17805980f7bd28366001ef49b098007bd22b5a001e179b06800785e
noncomputable def c1848trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20d800f76cf000a7bddb3db0680f76cf2b6003ddb3dad800f76cf2b5a03ddb3dad680f76cf8360001e90db080007a43015a03ddb3e0d680f76cf
noncomputable def c1848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844688484931) c1848trl c1848trr
noncomputable def c1848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1845091138514) c1848tl c1848tr
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf701e87a2c0038000), (unpackWindows 12 3 5 0x6c2106c1ad815b06c1b06b5ad695ad015a02a00028000), c1848t⟩
theorem c1848tll_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tll.values = true := by
  decide +kernel
theorem c1848tlr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tlr.values = true := by
  decide +kernel
theorem c1848tl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844689455553) c1848tll c1848tlr (by decide +kernel) c1848tll_closed c1848tlr_closed
theorem c1848trl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trl.values = true := by
  decide +kernel
theorem c1848trr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trr.values = true := by
  decide +kernel
theorem c1848tr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844688484931) c1848trl c1848trr (by decide +kernel) c1848trl_closed c1848trr_closed
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1845091138514) c1848tl c1848tr (by decide +kernel) c1848tl_closed c1848tr_closed
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 22220773217
noncomputable def c1849tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x43b003d2705d8800f49c19e2003d270673c1eed9c143b07bb6705d3c1eed9c1c4f07bb670400000f45950001458ca040005eed5950000000ca040000000180000176ac6000001e8b1800000d58ca040029ef49a1
noncomputable def c1849tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29e8b40e000a0001038002ddab40e84200000e0a7899eed9e101500000e0b1080000382c4e67bb6785d399eed9e19ce67bb6784a871eed9e19cf003d270713c00f49c143a67bb6785d899eed9e1
noncomputable def c1849tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2008971954625) c1849tll c1849tlr
noncomputable def c1849trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7620001e17a7898007bd2016603def4b1098007bd22a1c7bdf0d8a870007bd27626001ef49d8980f7c369ce603df0db13980f7c3643a603df0da788000081e01517bb5cb805400f472e74e603df0da78980f7c36
noncomputable def c1849trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29ef76cf9cf003ddb3f13c00f76cf43b003ddb3dd8800f76cf9e2003ddb3dd3c00f76cf7620001e90c05400f7a3bc420001e90d0ec00f785e9cf0001e17b13c000785e000a001e88e7880007a43
noncomputable def c1849tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2008970983518) c1849trl c1849trr
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3369401845790) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x3dee03dc07a5eed3d1776ac0038000), (unpackWindows 17 3 5 0x62789cf0e9e10ec4f13762789ce739ba7343a73c41d8862102a1c02a00028000), c1849t⟩
theorem c1849tll_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tll.values = true := by
  decide +kernel
theorem c1849tlr_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tlr.values = true := by
  decide +kernel
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2008971954625) c1849tll c1849tlr (by decide +kernel) c1849tll_closed c1849tlr_closed
theorem c1849trl_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849trl.values = true := by
  decide +kernel
theorem c1849trr_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849trr.values = true := by
  decide +kernel
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2008970983518) c1849trl c1849trr (by decide +kernel) c1849trl_closed c1849trr_closed
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3369401845790) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 23500773217
noncomputable def c1850tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x32c00c800f100fc4033d0ccc40f31000c00cf000cc43f31
noncomputable def c1850tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f203fc83cf23f3c833f23c3c80cf2003cb00f20c3cb0cf2
noncomputable def c1850tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1850tll c1850tlr
noncomputable def c1850trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cce00f3800ce0c3380cce0c038030e3ffc8000e30038c30e
noncomputable def c1850trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc03ff0cffc0fff00f0cc3c30030cc0c30c30c0fc3
noncomputable def c1850tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c1850trl c1850trr
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1850t⟩
theorem c1850tll_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tll.values = true := by
  decide +kernel
theorem c1850tlr_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tlr.values = true := by
  decide +kernel
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1850tll c1850tlr (by decide +kernel) c1850tll_closed c1850tlr_closed
theorem c1850trl_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850trl.values = true := by
  decide +kernel
theorem c1850trr_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850trr.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c1850trl c1850trr (by decide +kernel) c1850trl_closed c1850trr_closed
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 2) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 24780773217
noncomputable def c1851tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f2c33c8fcf2c03cb0032300c8f0f200fc43f31003c43331000c00cf003cc4033d
noncomputable def c1851tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc3fff03f0c30c330f0c33ff0f338c30e0c338c00e0ffc8fff20c038c0c3
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1851t⟩
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tl.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tr.values = true := by
  decide +kernel
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 460781217
noncomputable def c1852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f3f23038f0ec0cb33200c00f10cf70f2
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1852t⟩
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  decide +kernel
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 8140789217
noncomputable def c1853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2c0cb33203c80f100c03300cc433d
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c33f0cf0ecfc8ff23038cc3
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1853t⟩
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tl.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 20940789217
noncomputable def c1854tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x94a5bdbeb20aae1f6fac8bab87dbeb239291f6fac8000000006000001f6f18094a47dbeb215c91f6fac8
noncomputable def c1854tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbdd47dbebc15751f6faf095d47dbebc00551f6faf05725bdbeb20aae6f6fac8bab9bdbeb20b751f6faf0
noncomputable def c1854tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3928132877000) c1854tllll c1854tlllr
noncomputable def c1854tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbaafb7d6ea405bedf5ba92aafb7d6ea400000f86950000000ca040006de32810000d3a0a04002edf5ba9
noncomputable def c1854tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x94a5b7d6f2797bedf5ba9572fb7d6ea657bedf5ba9e4afb7d6ea4b7bedf5ba955efb7d6ea6f7bedf5ba9
noncomputable def c1854tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2554412882857) c1854tllrl c1854tllrr
noncomputable def c1854tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3948450085616) c1854tlll c1854tllr
noncomputable def c1854tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbab803e2f255c900f8bc92ab803e2f2652900f8bc95725b7d6f24aae6df5bc9bab9b7d6f2792900f8bc9
noncomputable def c1854tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe5d5b7d6fc65756df5bf1bdd5b7d6fc4b756df5bf1e4a47de2f255c91f78bc90155b7d6fc55756df5bf1
noncomputable def c1854tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553659493321) c1854tlrll c1854tlrlr
noncomputable def c1854tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x55d403ef8f805500fbe3e2dd403ef8fa52900f883657247c36478002e1a7da2e4a403e20d95c9000091e000bbdbd43b929000091e000a000143a5290000382e4a40000e080001f0d382000a7dbd43b9291f0d91e
noncomputable def c1854tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1854tlrl c1854tlrr
noncomputable def c1854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3928131328969) c1854tll c1854tlr
noncomputable def c1854trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe5d4d3ef8fa57534fbe3ebdd4d3ef8f8b7534fbe3ebdd403ef8fb97500fbe3e0154d3ef8f957534fbe3e
noncomputable def c1854trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbaae7dbd55805b9f6f5562aae7dbd55af751f7be3e2dd47def8f95751f7be3e95d47def8fb9751f7be3e
noncomputable def c1854trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22850027070) c1854trlll c1854trllr
noncomputable def c1854trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16fbdbd55b97b9f6f556572e7dbd55a57b9f6f556e4ae7dbd558b7b9f6f55655ee7dbd55af7b9f6f556
noncomputable def c1854trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe5efbdbd55a57bef6f556bdefbdbd558b7bef6f556baafbdbd55a52bef6f556e4afbdbd55957bef6f556
noncomputable def c1854trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733348296022) c1854trlrl c1854trlrr
noncomputable def c1854trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2554330543446) c1854trll c1854trlr
noncomputable def c1854trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe4aed3ef78b92b80fbde294aed3ef7895cb8007de294a0001f78a52b8007de2e4ae001f78a52b80fbde2
noncomputable def c1854trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ab8d3ee5b8aae00fb96ebab803ee5b8aae61a796e2ab8001e5baeae000796e5725869e5baeae61a796e
noncomputable def c1854trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1497064569198) c1854trrll c1854trrlr
noncomputable def c1854trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x57247dedf7e5291f7b7dfe4a47dedf7caae00fb7dfe4a403edf7d5c900fb7dfbab803edf7d5c90007c4b94a4001f12f9290007c4b94a403ef10c00061a74030000d3ede5c0028007c2be4a403ef10e52900fb7df
noncomputable def c1854trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207859255662) c1854trrl c1854trrr
noncomputable def c1854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1497852474710) c1854trl c1854trr
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2574028619326) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xfbdb4fb01f603e37b79f6f3e1b869c0038000), (unpackWindows 24 3 5 0xbab855715cbf2f7bdef2bdd57b96f7e4af295eeab9557016eae4b9294a52e5d57baa5752aea2dd402a80028000), c1854t⟩
theorem c1854tllll_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tllll.values = true := by
  decide +kernel
theorem c1854tlllr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlllr.values = true := by
  decide +kernel
theorem c1854tlll_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3928132877000) c1854tllll c1854tlllr (by decide +kernel) c1854tllll_closed c1854tlllr_closed
theorem c1854tllrl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tllrl.values = true := by
  decide +kernel
theorem c1854tllrr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tllrr.values = true := by
  decide +kernel
theorem c1854tllr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2554412882857) c1854tllrl c1854tllrr (by decide +kernel) c1854tllrl_closed c1854tllrr_closed
theorem c1854tll_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3948450085616) c1854tlll c1854tllr (by decide +kernel) c1854tlll_closed c1854tllr_closed
theorem c1854tlrll_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlrll.values = true := by
  decide +kernel
theorem c1854tlrlr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlrlr.values = true := by
  decide +kernel
theorem c1854tlrl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553659493321) c1854tlrll c1854tlrlr (by decide +kernel) c1854tlrll_closed c1854tlrlr_closed
theorem c1854tlrr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlrr.values = true := by
  decide +kernel
theorem c1854tlr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1854tlrl c1854tlrr (by decide +kernel) c1854tlrl_closed c1854tlrr_closed
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3928131328969) c1854tll c1854tlr (by decide +kernel) c1854tll_closed c1854tlr_closed
theorem c1854trlll_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trlll.values = true := by
  decide +kernel
theorem c1854trllr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trllr.values = true := by
  decide +kernel
theorem c1854trll_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22850027070) c1854trlll c1854trllr (by decide +kernel) c1854trlll_closed c1854trllr_closed
theorem c1854trlrl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trlrl.values = true := by
  decide +kernel
theorem c1854trlrr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trlrr.values = true := by
  decide +kernel
theorem c1854trlr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733348296022) c1854trlrl c1854trlrr (by decide +kernel) c1854trlrl_closed c1854trlrr_closed
theorem c1854trl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2554330543446) c1854trll c1854trlr (by decide +kernel) c1854trll_closed c1854trlr_closed
theorem c1854trrll_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trrll.values = true := by
  decide +kernel
theorem c1854trrlr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trrlr.values = true := by
  decide +kernel
theorem c1854trrl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1497064569198) c1854trrll c1854trrlr (by decide +kernel) c1854trrll_closed c1854trrlr_closed
theorem c1854trrr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trrr.values = true := by
  decide +kernel
theorem c1854trr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207859255662) c1854trrl c1854trrr (by decide +kernel) c1854trrl_closed c1854trrr_closed
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1497852474710) c1854trl c1854trr (by decide +kernel) c1854trl_closed c1854trr_closed
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2574028619326) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 8140797217
noncomputable def c1855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cb032ccc80f100c03300cc433d
noncomputable def c1855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc33f0cf0ecfc8ff230380c3
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1855t⟩
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tl.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tr.values = true := by
  decide +kernel
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 20940797217
noncomputable def c1856tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb756f6faf055d5bdbebc15751f6faf0bdd47dbebc00556f6faf0bab87dbeb200551f6faf000000000600000376f1802ab87dbeb20b751f6faf0
noncomputable def c1856tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x157bedf5ba9bdefb7d6ea4aabedf5ba9baafb7d6ea4b7bedf5ba9000003e1a54002edf5ba90000000ca040006de3281000186a0a0405bedf5ba9
noncomputable def c1856tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3261339204336) c1856tlll c1856tllr
noncomputable def c1856tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x25290000382e4a40000e095756df5bf1bdd5b7d6fc40550000382bab87de2f240556df5bf12ab803e2f26eae00f8bc92ab87de2f24b756df5bf1
noncomputable def c1856tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x157500fbe3ebdd403ef8f95c900f8836015403ef8f8b7500fbe3ee4a400024795c9000091e000a7dbd438002b76f50e000bbdbd4380029f0dda2
noncomputable def c1856tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1856tlrl c1856tlrr
noncomputable def c1856tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1497065556937) c1856tll c1856tlr
noncomputable def c1856trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2eab9f6f5562dee7dbd55af751f7be3e016e7dbd558aab9f6f55601547def8f8b751f7be3e2dd586ef8f957561bbe3ebdd586ef8f95751f7be3e
noncomputable def c1856trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2eabef6f5562defbdbd55af7bb76f556016fbdbd558aabef6f556baaeddbd558b7bb76f556bdee7dbd55805bb76f5562aaeddbd55957bb76f556
noncomputable def c1856trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1476293752150) c1856trll c1856trlr
noncomputable def c1856trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2eae1f0d96e2ab803ee5b8aae000796ebab8001e5b8aae1f0d96e572e001f7895cb80fbde2bdefbdbd55b9280007de2e4ae001f7895c9000796e
noncomputable def c1856trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaae1f7b7dfbab87dedf7d5c900fb7df2ab803edf7eeae00fb7df572403ef10f9290007c4b00007c3500c00061bb797000a001f0ad5c90007c4b
noncomputable def c1856trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207804729710) c1856trrl c1856trrr
noncomputable def c1856tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1476377638230) c1856trl c1856trr
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22919495230) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xfbde1bb01f603e37b7b76f3ede7c340038000), (unpackWindows 16 3 5 0xbab85572f7baaf72def755caab80b75725c94af752aea2dd402a80028000), c1856t⟩
theorem c1856tlll_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tlll.values = true := by
  decide +kernel
theorem c1856tllr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tllr.values = true := by
  decide +kernel
theorem c1856tll_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3261339204336) c1856tlll c1856tllr (by decide +kernel) c1856tlll_closed c1856tllr_closed
theorem c1856tlrl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tlrl.values = true := by
  decide +kernel
theorem c1856tlrr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tlrr.values = true := by
  decide +kernel
theorem c1856tlr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1856tlrl c1856tlrr (by decide +kernel) c1856tlrl_closed c1856tlrr_closed
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1497065556937) c1856tll c1856tlr (by decide +kernel) c1856tll_closed c1856tlr_closed
theorem c1856trll_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856trll.values = true := by
  decide +kernel
theorem c1856trlr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856trlr.values = true := by
  decide +kernel
theorem c1856trl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1476293752150) c1856trll c1856trlr (by decide +kernel) c1856trll_closed c1856trlr_closed
theorem c1856trrl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856trrl.values = true := by
  decide +kernel
theorem c1856trrr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856trrr.values = true := by
  decide +kernel
theorem c1856trr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207804729710) c1856trrl c1856trrr (by decide +kernel) c1856trrl_closed c1856trrr_closed
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1476377638230) c1856trl c1856trr (by decide +kernel) c1856trl_closed c1856trr_closed
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22919495230) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 524645217
noncomputable def c1857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0ccc30f0cf0e303830e030c3f203cb0f20cc803003c7032cccb3f2
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1857t⟩
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857t.values = true := by
  decide +kernel
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 3148645217
noncomputable def c1858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x330c30fc0c803003c4c0e
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1858t⟩
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  decide +kernel
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 8268645217
noncomputable def c1859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc30c3cc0e3c38cc3cccb0f200c00f1c0cb3f2
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1859t⟩
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  decide +kernel
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 9548645217
noncomputable def c1860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f230cb3323cc80f100c00310cc7032
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0c30f033cf0ecfc8ff23038cc3
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1860t⟩
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tl.values = true := by
  decide +kernel
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 14668693217
noncomputable def c1861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f330cfc3303b0f2cfc8f0ec0c80f10f34cf000c03303fc3332
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1861t⟩
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  decide +kernel
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 14668709217
noncomputable def c1862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2c0c8332ccc80f100c0cf03fc03cd
noncomputable def c1862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc33f0c3033038f0e000c0c3
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1862t⟩
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tl.values = true := by
  decide +kernel
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tr.values = true := by
  decide +kernel
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
