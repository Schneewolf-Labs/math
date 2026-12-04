import SchneewolfMath.BusyBeaver.BB4Partition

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
