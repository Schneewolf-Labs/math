import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c346M : Machine 4 := unpackMachine4 120771477
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x45b799d000156de674003e2adbb80000000c8040005e6320101dc000163007736f358c0000000060167400001800000dbcc600003de2dbb8
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38003713000f798dc4cee5c5b78ce3b9756de339cb3800040300000190e080004c6438201dcdbc5ab40770f156ad3b960000e08ee58078a9e
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1972329528353) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1e2adbc5b71e2adbcdb78e2adbc5b798c0018000), (unpackWindows 5 3 5 0xee3b96e59c0038000), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 2) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1972329528353) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 120795477
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7c0ed56c50000000c805cb38003b2101dc3b4dab407c0ed38b400000000601674000018001dc000163007c0ed58b4
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf6ab718c0038003713000f69b70ecf888076ad600000190e08ee5807699e3e2201dab39cb38000403
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023678612354) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x761daa3b4c0018000), (unpackWindows 6 3 5 0x7c00ee3b96e59c0038000), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 2) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023678612354) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 15429443497
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33230f07c3c1cc30400c10c30403c1f03f0c03c303f000f0000c0c030c03c0f001
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3303f3cf0ff3c30c30fc30ecc00c33c300c38300ecc038ff320fccb3f32ffcc8c30e
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 2) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 2) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 2) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 72643497
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33323307cc10cc80c100c3030c0f30c1
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cc03330cf0efcc830ecc3bf0e
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 2635843497
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f304c32f0c80c1c30703c00c3030c004cc1
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cc0f300fc03330f30e3c3b0f2fcc80f20c3bf0e
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 15435843497
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f32f3070320cc80c1c30703c00c3030f004cc1
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cc3ffc38c03330c30ecc38c0e03cb0f2f038f0e
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 79043497
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8cc1f304332c0f00c100c303000f30c1
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3c30ccc33c3bf0efcc830ecc38c03
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 85451497
noncomputable def c353tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa3f4c5e482ec000dfa00783f4c5cc0000fd3274000a0f4c5e4000e3d33300003bf4ccc0000000006020b4000018001e000016300780f4c5cc
noncomputable def c353tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c16000f48400000032010001a64c8040006999a1da2ec37bdfa20bb3def7e882ec01bdfa28bb006f7e882ec37bdfa28bb3def7e8
noncomputable def c353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2798976514024) c353tll c353tlr
noncomputable def c353trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2837e98b8000326438201e001e98b80780dfa62e3c16f7bf564145bdefd59051601bf564f058defd59051637bf5640000064382
noncomputable def c353trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x516f7eacccf058dfab33051637eacccf05bdfab33000fa64e04cf05807ab330028f7e98b8f058000403000e000e04c145807ab33
noncomputable def c353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32277243438) c353trl c353trr
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032269004121) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf7e86fd007ad326f7bc6f7806f7e983d300018000), (unpackWindows 6 3 5 0xa00f00516782c0038000), c353t⟩
theorem c353tll_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tll.values = true := by
  decide +kernel
theorem c353tlr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tlr.values = true := by
  decide +kernel
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2798976514024) c353tll c353tlr (by decide +kernel) c353tll_closed c353tlr_closed
theorem c353trl_closed : every (GhostNGram.checkLocal c353M c353S 2) c353trl.values = true := by
  decide +kernel
theorem c353trr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353trr.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32277243438) c353trl c353trr (by decide +kernel) c353trl_closed c353trr_closed
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 2) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032269004121) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 85459497
noncomputable def c354tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x122de003451886174834514620000046269560617480003462185d2003451880001c388e852000074623a1480000000000c0122c8000003000074800002c3001d246268b54
noncomputable def c354tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x185c00d18924060c00389c3901830346270e4060c45189c390000226951004000088e8581d617491451462122de451451880000000031004748b0000e221
noncomputable def c354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 319812074230152) c354tll c354tlr
noncomputable def c354trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x60389c5cc80000695107020074800e238b801d245188e2e00060388e3214001846238c850185d14518924748b0d1462791d22d145189e4000000310702
noncomputable def c354trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x185d146249cc748b45189e6b0185c00e249cc06170d1892730001c0003484c000789a552130006034626978001845189a5e1d22c0000200c748b0d189e6b
noncomputable def c354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 104256182066) c354trl c354trr
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6696073454153) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x45188346200389189a89a5514510d14400d146238388e0000c0000), (unpackWindows 6 3 6 0x60061700748748b0001c0000), c354t⟩
theorem c354tll_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tll.values = true := by
  decide +kernel
theorem c354tlr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tlr.values = true := by
  decide +kernel
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 319812074230152) c354tll c354tlr (by decide +kernel) c354tll_closed c354tlr_closed
theorem c354trl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354trl.values = true := by
  decide +kernel
theorem c354trr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354trr.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 104256182066) c354trl c354trr (by decide +kernel) c354trl_closed c354trr_closed
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6696073454153) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 85467497
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x71dba1d3c16000f884000000320101e1c73173000071cc9d00000e64c8060bc72fcbb8000e3e3b700078000058c000000006020b4000018082f001f2ee0003df8edc0
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c163e3b0ccf05df8ec333c16000100c0038003813000ee64e04c07872fc72e00283e399b800032643823c177e5f984000006438201e001f1cb800a5f8e66e
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032284896865) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x397e007cbf2e3e5dcc9df8e1f1dc7300018000), (unpackWindows 4 3 5 0x1e0782c0038000), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 2) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032284896865) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 85491497
noncomputable def c356tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3c96edb3741745bb6cdd03c96cdb3740003bb6cdc8000e3e3b721745b36cdd001e4edd9630079000058c01e4cdd96300003376180000000006024b400001800000edd8600003b36cdc8
noncomputable def c356tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa2f118c63c00000003201a2f001c63c28ba478e5eca2f0000e3c28bc0e318f0a2e83e397b28ba3b6c5ec92e83e397b28ba336c5ec5d171e3b7424ba336c5ec92e8edb17b24ba478e5ec
noncomputable def c356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1040933514704) c356tll c356tlr
noncomputable def c356trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x190e0800058643825d1638c79868ba71db62d5d1601c7985745c631e6101e5c76d8b64ba6d9b62da2e9b66d8b4f258003e210001b66ec7400071dbb1d01e5b66d8b64ba71db62d
noncomputable def c356trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3c97b66e96cf25f1dba5b5d1638f30ed745f1dba335d1601f30ed745c63cc3b000fbb0e44cf258000403000e000e44e4ba463c72e92e838f1cba8ba0e3c72ea2e918f1cb9745ed9ba33
noncomputable def c356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32481199918) c356trl c356trr
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116142593) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x463c1c7801f38eded9b76eccdda3188e3100e31e387c73b6c66d9bb0c0018000), (unpackWindows 7 3 5 0x145d24ba00f25d16792c0038000), c356t⟩
theorem c356tll_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tll.values = true := by
  decide +kernel
theorem c356tlr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tlr.values = true := by
  decide +kernel
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1040933514704) c356tll c356tlr (by decide +kernel) c356tll_closed c356tlr_closed
theorem c356trl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356trl.values = true := by
  decide +kernel
theorem c356trr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356trr.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32481199918) c356trl c356trr (by decide +kernel) c356trl_closed c356trr_closed
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 2) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116142593) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 85499497
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x33742010001c66e874000000320101e1c66e7420bc33737f00001cb0c8040784f9658c000e3e337000004f96180000000006020b4000018001e00001630003bf8cdc0
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3b3748133c17b9f316c003800381301e137f18b8f058000403000fcb0e04c0006e843820001b9f2c780000064382000ecdcf904f05ee6fe6100016190e08078007c62e
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032268561953) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6e7c9bf801f38cdcf9666e8cdcf737bf8c1f19cb0c0018000), (unpackWindows 4 3 5 0x1e0782c0038000), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 2) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032268561953) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 85507497
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a666874f058003d2192ecf7bdfa24bb006f7e892ec37bdfa0000000320101e4fd31790003bf4ccc801e43d31790078000058c000000006020b40000180000e3d333024bb00037e8
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf25bdfab33000fa66654cf25807ab333c16000100c00380038133c9637eaccc078007a62e01e437e98b800000643823c9637bf564f25bdefd590000ccd0e080793dfa62e
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1040858938713) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf7e86fd007ad332f7bc6f7806f7e983d300018000), (unpackWindows 6 3 5 0x7900f03c96782c0038000), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1040858938713) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 85531497
noncomputable def c359tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20bb00037e8aaec000dfa000a8f4c5e4000efd333000003f4c9d4002afd317900780f4c58c01e0fd316300003f4c180000000006020b4000018001e000016300038f4ccc0
noncomputable def c359tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1a666a74f058003d2104ecf7bdfa000000032010001a60c80413b0def7e882ecf7bdfa20bb0def7e8aaec01bdfa013b006f7e8aaec37bdfa2abb3def7e8
noncomputable def c359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2249221142504) c359tll c359tlr
noncomputable def c359trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa8dfa62e01e0f7e98b8078007a62e00000190e08000306438201e037e98b8f05bdefd590556f7bf5641558defd59055601bf564f058defd59002637bf564009bdefd59
noncomputable def c359trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x556f7eaccc009bdfab33055637eaccc0098dfab333c16f7eacccf05807ab33055601eaccc00380038130000f7e9938f058000403000fa60e04cf058dfab33
noncomputable def c359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2883561006) c359trl c359trr
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032269004121) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf7e86fd007a7bde37bc037bf4c1e99a60c0018000), (unpackWindows 7 3 5 0x5400980f00556782c0038000), c359t⟩
theorem c359tll_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tll.values = true := by
  decide +kernel
theorem c359tlr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tlr.values = true := by
  decide +kernel
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2249221142504) c359tll c359tlr (by decide +kernel) c359tll_closed c359tlr_closed
theorem c359trl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359trl.values = true := by
  decide +kernel
theorem c359trr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359trr.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2883561006) c359trl c359trr (by decide +kernel) c359trl_closed c359trr_closed
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 2) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032269004121) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 85539497
noncomputable def c360tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x55c4518116801572046045a0055c003811680001d180e7d20000081a5956401570346045a001d20e038b0c00749180e2c300000460383000000000000c0122c8000003000074800002c3000070e039f48
noncomputable def c360tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x193400e068e4064d0d181a390000203831004000080e7d91d1d22c0003808522dc0e04518048b711811460122dc4514518048b7000d1460122dc0d14518048b720451460000000000c401
noncomputable def c360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 319803264913792) c360tll c360tlr
noncomputable def c360trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1d200380e2e00748346038b800000031070200064380e35f4001946038d7d00000e0c41c08748b8114607100054381181c4748b0d14607101936046068e4748b003460711d22d145181c4001546046071
noncomputable def c360trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x54381a716c001546069c5b1d22c346070ec748b45181c3b1d22e046070ec00070000d2130001e0383484c000081180e5600064381a58d80019460696361d22c0000200c748b00381c3b
noncomputable def c360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2002613964334) c360trl c360trr
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6928941455929) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 6 0x2046045180346000381181a0e06918110e046045145144345100345180e0e03a03830000c0000), (unpackWindows 6 3 6 0x64001500748748b0001c0000), c360t⟩
theorem c360tll_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tll.values = true := by
  decide +kernel
theorem c360tlr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tlr.values = true := by
  decide +kernel
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 319803264913792) c360tll c360tlr (by decide +kernel) c360tll_closed c360tlr_closed
theorem c360trl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trl.values = true := by
  decide +kernel
theorem c360trr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trr.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2002613964334) c360trl c360trr (by decide +kernel) c360trl_closed c360trr_closed
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 2) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6928941455929) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 85547497
noncomputable def c361tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe3f3bb20003c7ceec8057598fb2e015d0e3ecb8057518fb2e015d7b3ecb801e59f396300790fce58c01e51f3963000067ce180000000006024b4000018001e4000163015d007ecb8
noncomputable def c361tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x79ddb9d3c96000fc84000000320192f51f663e24bd67d98f80001e70c8064bd66318f892f5ecc63e24bd0e318f892f4000e3e24bd00718f892f518c63e24bd0fd98f8
noncomputable def c361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 127716060) c361tll c361tlr
noncomputable def c361trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e598f9cb80007b3e75601e438f9cb8000386438201e401f9cb8079463e72e002b9f67da400a8fd9f69002b1f67da4f25e631f693c9638c7da4f25c631f693c97ecc7da40000064382
noncomputable def c361trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf25e63ed3b3c97ecfb4ecf258e3ed3b002b9f3b4ccf25807ed3b3c9718fb4ec003f9c3913002a3f3b4ccf258000403002f1f399d800be7ce676000e000e44c00ac7ced33
noncomputable def c361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3103581814) c361trl c361trr
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1040858947433) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x1ecfb31f463e1c7c01fb3ecc7d91fb3ecc7318c6311c6201c73e747ce1f9de70c0018000), (unpackWindows 5 3 5 0x1501e4792c0038000), c361t⟩
theorem c361tll_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tll.values = true := by
  decide +kernel
theorem c361tlr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tlr.values = true := by
  decide +kernel
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 127716060) c361tll c361tlr (by decide +kernel) c361tll_closed c361tlr_closed
theorem c361trl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361trl.values = true := by
  decide +kernel
theorem c361trr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361trr.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3103581814) c361trl c361trr (by decide +kernel) c361trl_closed c361trr_closed
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1040858947433) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 88643497
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe3a328e4000329020100013a40804ee58003a2101dd465270007752749c000000000601cb4000018001dc00016300000003201
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf3a41c4cee58000403000e000dc4c003b29071300014652078000527481e000f3a4e8e4000006438200014810e08077007462e
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 992557625) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x293a519400e93a4d949ce9065203a300018000), (unpackWindows 4 3 5 0x1dc772c0038000), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 2) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 992557625) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 91843497
noncomputable def c363tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1ecf7bdf80fbb00037e001ec01bdf8007b0def7e001ec37e2b2007b3df8ac8000000006020b4000018001e0000163007b55f8ac8
noncomputable def c363tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3e2afc59000e37bf164003bdefc59000f57bf164f058003c2101ed8abdf8007b3f157e00000000c80407d806fc59
noncomputable def c363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33107671008) c363tll c363tlr
noncomputable def c363trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x78007862e0000f7e247800055f891e00018ae2478000571238200000190e0800062523820000fc48e080003f1291e
noncomputable def c363trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3e2b8b4b000e37e2d2c003bdf8b4b000f57e2d2c07d8078b33000e37e25b8f058000403000e000e04c003bf12b4b
noncomputable def c363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 955305410) c363trl c363trr
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1005673561) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x315c55f87bf037e003c3f157e258abeaf7bdef1bde01bc0018000), (unpackWindows 5 3 5 0xfb01e0782c0038000), c363t⟩
theorem c363tll_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tll.values = true := by
  decide +kernel
theorem c363tlr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tlr.values = true := by
  decide +kernel
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33107671008) c363tll c363tlr (by decide +kernel) c363tll_closed c363tlr_closed
theorem c363trl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363trl.values = true := by
  decide +kernel
theorem c363trr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363trr.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 955305410) c363trl c363trr (by decide +kernel) c363trl_closed c363trr_closed
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1005673561) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 95043497
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc10f30400c10c30730c130cc0c03c000c0c03000cc0c33c
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc3cf30f3c030c30f30c3cc00c0c0300cc8030e30c383c03
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 2) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 101459497
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cdc3343cd0034cc1f3040cd030703c0004cf000c3030f3c30c1
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3fcfb33e3cf8c03fccb3323ccb032ff340320cc833e
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 101467497
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f37fcd0f34cc1f3073cd030703c30f0cf000c3030f3c30c1
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30cc0303fb0fef00f33e3cfbf32ccc8f320cfbf3e
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 101499497
noncomputable def c367tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a37cdf800783ecf9d83c1a000df80078006f9d8000000006020b4000018001e000016300783e6f9d8
noncomputable def c367tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c16000f0840004df6201000167d880400ad9f67e0002b67cdf8000a8df67e0002b37d9f800000003201
noncomputable def c367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2900309984) c367tll c367tlr
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf67da04c0038df6813000f37da04cf0580004030000fb62a7807800786ae000e000e04c0003ec43820000fb3ed540000064382000e37db1040038df3c41000f37cf104003d9f3c410000f9bed540003e78a9e
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32212712245) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x167da6fb0df6b3e737cc6f9becf7cde01bc0018000), (unpackWindows 4 3 5 0x1e0782c0038000), c367t⟩
theorem c367tll_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tll.values = true := by
  decide +kernel
theorem c367tlr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tlr.values = true := by
  decide +kernel
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2900309984) c367tll c367tlr (by decide +kernel) c367tll_closed c367tlr_closed
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32212712245) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 101539497
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd33f7cfdf3070c13307c3df007cf0c0f3c3000c303033c00c1
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3300ccc33cf833eccfbf3e30f8f32fcc83323ff7ffdcccbc3e
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 101547497
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd0ff4cc1f3073fd030703cf0f0cf000c3030f3c30c1
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30cc0333fbcfef00f33e3cfbf32ccc8f320cfbf3e
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 104643497
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33323307cc10cc80c100c3030c0f30c1
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cc03330cf3efcc833eccfbf3e
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 2667843497
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f304c32f0c80c1c30703c00c3030c004cc1
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30fc0f300fc03330f33e3cfbcf2fcc8cf20cfbf3e
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 15467843497
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc8332f307c32ccc80c1c30703c00c3030f004cc1
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30fc3f300fc03330f33e3cfbc3ef3c8c3e0cfbf3e
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 111043497
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33323307cc10cc80c100c3030c0f30c1
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cc03330cf3efcc833eccfbf3e
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 117459497
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1966007cc3d0599c7eed56b258003e210001c7eec74f258003e21059801f30f40038f8fdc8b32a3e3f720079000058c000000006024b40000180656400016300000003201
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe000e44ecca8003943659801c2b88f258000403ac96000100c079007c7ae656401f1ebaccc0003871002c3e3d9b6ccb0f8f66d00000190e081660070ae2
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1745486854997) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf83e3c0018000), (unpackWindows 11 3 5 0x1665800b5995656403c996602ccac96792c0038000), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1745486854997) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 120643497
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc10c30730c103304c33c000c0c030300f000c1
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf30f30c30f30f300300cc8033e30cf830c3
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 2) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 2683843497
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cccbf3320cccb30c100ccb3332f030400c130304c03c000c0c030f00f030c1
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30ffc30c30c33c30c330ff0cf8033e30cf8fcf20f3cb3cf2ff3cb3003
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 127043497
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30400c10c304033c000c0c030300f0c33c
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf30c0cc30f30c30c300cf8c33ecc00f30c3
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 2) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 66251537
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30cc8cc30f073fc03043cdc3f303c03f03f000c0cf03fc03fc
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 95059537
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc10004301c3f303cccf33fccfc30f033c033000c3030ccc0ff0
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc3300c30e000cf0300c80cd0f3400d0f04fc10c34332
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 127059537
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc073fc000733cc0f033cc3f0ff033c33f003c0030c0c3330c3c003c
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc3030ccc3300c3320cf8f030f3430d0334fc133043c10034032
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 72667537
noncomputable def c381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300ccc30c380320cc80ce00340c13304cf000c3030c0f03cd
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  decide +kernel
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 88667537
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x10c070fcc0f333ccff0cf0cfc333000c3030c3c0ff0
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc30f38c033c0c3320c383cd3304fc100c80ce
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 95067537
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff303cc3f03f000c00f033c0ff0
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c303330c0ce0f043cd0cc83ce
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 104667537
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f37fcd0f37cc130373cdc30703c0304cf000c3030f3c0cc1
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30f0fefcf80fe300c33eccf8f320ccb332fcc8f3e
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 127067537
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc03f30fc0ff0ff000c0cf00fc303c
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0c0fe0f043cd0cc83fe
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 1346275537
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fc00f303c03f03f000c00f033c0ff0
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3033c3cdcff00c10f04332
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 2626275537
noncomputable def c387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c332000ccc3030400d00c0cf0c0f03cd
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  decide +kernel
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 5186275537
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c003330c00f03043cd00c0cf0c0f0332
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 7746275537
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3cd0cc8cc3c0f333c00c033033c00c1
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 10306275537
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c332330c0c100c0cf0c0f03cd
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 11586275537
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff303cc3f03f000c00f033c0ff0
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3033c3030f043cd0cc8cc3
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 14146275537
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff00fcc3f0cfc3fc303c00c0cf00fc0c3c
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff330cfc303fc3cd3ff00c10f04332
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 15426275537
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34c0d0f373cdc0f00c100c0cf0f3c30c1
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff330fcc303fff320ccb3323ccb003
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 20546275537
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f0c0ff0cc83c10f34cc3cff303cc3f03f000c0cf03fc00c1
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 21826275537
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff330c3cd0cc8fc303070fccff0ff000c0cf0c0f03c1
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 24386275537
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc03f30fc0ff0ff000c0cf00fc303c
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfc303fccc30f043cd0cc83c3
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 66291537
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0c3cdcff00c10ccb03cccf0cf000c03303fc30fc
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 95099537
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f33fc3fc303cccf30f033c033000c3030ccc33f0
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc3000cc033c0c0320cc8fc10304cc10f3430e
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 127099537
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f33fc0cf003cc0f333ccfc30f033c333000c303003c0ff0
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0cf030cf8c03030c3cd00c83c10304cc13f04332
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 66307537
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0c0c10f34332c0f30fc00c0cf03fc33fc
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 66315537
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30c0ccc30f340c10f04332c3f0ff0c0f0cf000c00f00fc33fc
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 66331537
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c332330c3c13ff00c10ff43fcc3f0cfc3fc003033c03f0c0f33fc
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 72747537
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd0ff7cc1c0f73fdc30703c0304cf000c3030f3c0cc1
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30fccefc38ccef00c30ecc38f320ccb332fcc8f0e
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 104747537
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4cc1f307c3df3c303c00c303033c00c1
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330ccfef3fbc030cf8f3efff7c320ccbf3e
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 1346355537
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c332330c0c100c0cf0c0f03fd
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 5186355537
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffdc0f00c100c0cf0f3c30c1
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff30f00f333c003ccc8f32fcc8cc3
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 7746355537
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f033cccf0ff000c00f033c303c
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cfc3333c33203043c10ff4cc3
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 9026355537
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff4332330c0c100c0cf0c0f033d
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 11586355537
noncomputable def c409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cccf0cc8003330f33c0304cf000c0330c0f03fd
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  decide +kernel
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 14146355537
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30fc33f3cfc3fc303c00c0cf00fc3c3c
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccc33f0ccff0f043fd3ff3ffc0304332
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 20546355537
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcfc333fc3320f043fd330f3fcc3f03fc3fc003033c03f0c0f00c1
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 21826355537
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc332330c0c100c0cf0c0f03fd
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 24386355537
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc03f30fc0ff0ff000c0cf00fc303c
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3f0ccff0ffccc30f043fd0cc83c3
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 66371537
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0c3fd03043c10ccb03cc3f03f000c0cf03fc33fc
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 66379537
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc30f043fd0ccb0fccff0ff000c0cf0c0f00c1
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 1346387537
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf330c3320fc8fc303070fccff0ff000c0cf0c0f03fd
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 5186387537
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3fcbc33203fcb0332f0ff4033230ccb03fdc030403fd300f000300c3c330f000304c3fd
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cff033f000f3033c33cf0c30ffff20000f3ff2f3fc83ff23ffcb30c3
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 7746387537
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc0cf333cc3f0ff000c00f033c303c
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cfc3333c3f20f043fd0cc8cc3
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 9026387537
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf73fc030403dc0f333c00c0cf03fc30fc
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccc30cc80f20fc8fc3
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 11586387537
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1ccf30fccff0ff000c033033c303c
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333ccc30cc83f2000cfc3
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 14146387537
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fccff30fc33f3cfc3fc303c00c0cf00fc3c3c
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccc33f0ccff0ff4332fff00c10f043f2
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 20546387537
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff30fc0ff0ff000c0cf00fc303c
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcfc333fc3f20f043fd0cc8cc3
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 21826387537
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff330c3320fc8fc303070fccff0ff000c0cf0c0f03fd
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 24386387537
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3070fc0ff33fc3fc303c00c0cf00fc00fc
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3f0ccff0ffccc30ff43320fc83c3
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 66395537
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0ccc30f0c3fd03043c10cc83fc03f30fc3fc003033c03f0c0f33fc
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 2635843557
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f304c32f0c80c1c30703c00c3030c004cc1
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3303ff0ef00ccc30c3b30efcc80f2c3c8f0e
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 7755843557
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20c38cc30304cc100c003cc0f0332
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 15435843557
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f32f3070320cc80c1c30703c00c3030f004cc1
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cc3ffc38c03330c30ecc38c0e03cb0f2f038f0e
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 20555843557
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1cff00c133070fc00c303c03f03fc
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3f0cc3f33fc30e0cc80f20fc8cc3
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 85443557
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c3320c380c100c303cccf0cc1
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 88643557
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x733cc3f33fcc3c33f000c3030ccc303c
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3300cf03330c3323304fc100c830e
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 95043557
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330c3320c38003ccf00c100c0330c0f0cc1
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 101515557
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1c0f30fccff03f000c00f033c0ff0
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c303330c3320f04fc10f3433e
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 101595557
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1c3f03fccff303c00c0cf03fc00fc
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0c3320f04fc10ff433e
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 2667843557
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323307cc130cb00100c3030c0f00c1
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03330cf3e33cbcf20cfbf3e
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 15467843557
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323307cc1f0cbc0100c3030c0f00c1
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffcfbc03330c33ef3c8c3ef0f8f3e
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 117443557
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc30cc83c13f0433e03070fccff303c00c00f0ccf0cc1
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 120643557
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c3320cf80c100c303cccf0cc1
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 7803843557
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f03c833e330c0c1330703c00c003cccf0332
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 20603843557
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33073fc03040fc00c303cccf30fc
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcfc330fc33e3f0433203c8cc3
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 127043557
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330ccc10cc833e0cf333c00c003cc0f00c1
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
