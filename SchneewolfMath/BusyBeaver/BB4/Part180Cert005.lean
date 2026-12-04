import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part180
noncomputable def c349M : Machine 4 := unpackMachine4 888237337
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330334cf230fbc0c00c000c30300f1
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 888237377
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33333c8c3e03c4030f0300cd
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 888237537
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccfe3ff8ff203343cd33c8c3e
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 888237577
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0cccc3e33c8ff233f80f10337cfc00c3c3cfff03cd
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 8568557217
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3fc3e3cfbf3e3334cf200c00f10334c3e
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 21368557217
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc83cd3f34cf20fc40cd00c00f003c4ccd
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3ffbffe0ccccfef0f8f3efcfbcfe
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 2230477257
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x1e3b0000048e000000252966d000050000048e000f10000966d000070012fde1000000252fde1000070012966d3c6d200000a2500000000032810000000009615000f8000097b0000000000018001e360000018001e360000992400018001297b0000f100003dd9
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x3c6cb000008d3000070012cc4701e36000145cb00007000098b3000f100000b27000f100129b2700007025298b3000004a52c3838d97100000383000000012c3835c4e7000003830001b001294be39ce70000038389ce700000383b2e2700000383000000252cc1f
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1078036829374) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0x2529001290000900000), (unpackWindows 10 4 5 0x1e368d971000f13c6cbb2e275c4e789ce739ce70000700000), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 3) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 3) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 3) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1078036829374) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 2230477277
noncomputable def c356tllll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xeb18c97f38cf2800972b84b4800978c487b000978c40e68009528000304b166a80000000060026400000600867800006008b2800972b8
noncomputable def c356tlllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x8b2abc9bb6087b0009b55c8b298c9bb60cf298c9bb6087324e183504bba4e183500eb30c97f3887304d783504bb84d783504b48009b55c
noncomputable def c356tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1010051940152) c356tllll c356tlllr
noncomputable def c356tllrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x30a014b4b0c9e58487b30c9e58400324e1e3a087b18c9e5844b4abc9e5848b2b0c9bb60cf2b0c9bb604b498c9e58487b2bc9e584
noncomputable def c356tllrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0xcf0c0034e790e4c0094065001c4a946698b0c0034e7900018c9385500018b32a3100030f12a310e4c003324100030c93855
noncomputable def c356tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 594965) c356tllrl c356tllrr
noncomputable def c356tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 14236403743584) c356tlll c356tllr
noncomputable def c356tlrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xcf0ebc9b0ed87164e1a8dd4b9e4e1a8dd8b0ebc9b0ed001e4e1d0d587144d7a8dd8b0c0095c9dcf0c0095c9d001e4bf6ab14b9c4d7a8dd
noncomputable def c356tlrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x8b0ebc177314b9c4b96f2987164dd6f294b9e4dd6f290e96bc99d1d0e970c99d1dcf0f0c9b0ed4b4800fbef187b000fbef187144b96f29
noncomputable def c356tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9556047016173) c356tlrll c356tlrlr
noncomputable def c356tlrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x87b2be5d58d4b498e5d58d87b18e5d58d4b4abe5d58d87b000fbf694b48017d57d8b0f0c17731cf0f0c177314b4800fbf6987b0017d57d
noncomputable def c356tlrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x87b30d1c7c94b4abd1c7c987b2bd1c7c94b4b0d1c7c94b498d1c7c987b30e5d58d0e96bc18fb90e970c18fb987b18d1c7c9
noncomputable def c356tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5174108476813) c356tlrrl c356tlrrr
noncomputable def c356tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 14228887009073) c356tlrl c356tlrr
noncomputable def c356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7594923149) c356tll c356tlr
noncomputable def c356trlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x544b192cea57c0002e3ed97c0002e3e0e8c00962a6d8f00001e26a5680001e262664000120e869c000120ea4f00001e26d9680001e26
noncomputable def c356trllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xd9c84b1a32686ee4e193064b1e4e19306a5c84b1a3260ed70c9c2fe86ec4d79306cedc009aee60ed58c9c2fe0ed6bc9c2fe4b1c4d79306
noncomputable def c356trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9542344224486) c356trlll c356trllr
noncomputable def c356trlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x8add8c9c376d98c4d7cb46a58e4e1cb46d98e4e1cb46a58c4b1cb46d98c4b1cb46d9c84d7a326a5ca4e1a326d9ca4e1a326a58c4d7cb46
noncomputable def c356trlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x30e8181f000048a0e03000249c0e0300018aa181fcedf0c9c3768adebc9c376cedebc9c3768adf0c9c37600564e193c6
noncomputable def c356trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 14215683883894) c356trlrl c356trlrr
noncomputable def c356trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 11392481993510) c356trll c356trlr
noncomputable def c356trrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x4b9c4ae950f001f0c94a73001e4ce589787144ae950fcf0c0003c5f001d8c94a73001c009262b001c4a0344f8b0c0003c5f001ebc94a73
noncomputable def c356trrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0xe94beacf4b0e944b1a5270e944d7a5270e964e1a5278b0f0d499174b9e4d8950f8b0ebd49917cf0ebd49917cf0f0d49917
noncomputable def c356trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9283116242191) c356trrll c356trrlr
noncomputable def c356trrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x4b9c01787ab0e96bd4dd9f0e970d4dd9f871401787abcf0c4d7d9978b0e4e1d9978b0c4b1d997cf0c4b1d9978b0c4d7d997cf0e4e1d997
noncomputable def c356trrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0xcf0f2ea8bb38b0cbea8bb3cf0cbea8bb38b0f2ea8bb387170e587ab4b9d8e587ab8716be587ab4b9ebe587ab4b9f0e587ab
noncomputable def c356trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9282915764139) c356trrrl c356trrrr
noncomputable def c356trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1002655371083) c356trrl c356trrr
noncomputable def c356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 982473777191) c356trl c356trr
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5368713742) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 7 0xc396be563964e1135f0c9af258c912c40170024000), (unpackWindows 10 2 7 0x87b12e74b4a1c5cf0e2c30e94393001c000), c356t⟩
theorem c356tllll_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tllll.values = true := by
  decide +kernel
theorem c356tlllr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tlllr.values = true := by
  decide +kernel
theorem c356tlll_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1010051940152) c356tllll c356tlllr (by decide +kernel) c356tllll_closed c356tlllr_closed
theorem c356tllrl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tllrl.values = true := by
  decide +kernel
theorem c356tllrr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tllrr.values = true := by
  decide +kernel
theorem c356tllr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 594965) c356tllrl c356tllrr (by decide +kernel) c356tllrl_closed c356tllrr_closed
theorem c356tll_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 14236403743584) c356tlll c356tllr (by decide +kernel) c356tlll_closed c356tllr_closed
theorem c356tlrll_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tlrll.values = true := by
  decide +kernel
theorem c356tlrlr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tlrlr.values = true := by
  decide +kernel
theorem c356tlrl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9556047016173) c356tlrll c356tlrlr (by decide +kernel) c356tlrll_closed c356tlrlr_closed
theorem c356tlrrl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tlrrl.values = true := by
  decide +kernel
theorem c356tlrrr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tlrrr.values = true := by
  decide +kernel
theorem c356tlrr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5174108476813) c356tlrrl c356tlrrr (by decide +kernel) c356tlrrl_closed c356tlrrr_closed
theorem c356tlr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 14228887009073) c356tlrl c356tlrr (by decide +kernel) c356tlrl_closed c356tlrr_closed
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7594923149) c356tll c356tlr (by decide +kernel) c356tll_closed c356tlr_closed
theorem c356trlll_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trlll.values = true := by
  decide +kernel
theorem c356trllr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trllr.values = true := by
  decide +kernel
theorem c356trll_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9542344224486) c356trlll c356trllr (by decide +kernel) c356trlll_closed c356trllr_closed
theorem c356trlrl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trlrl.values = true := by
  decide +kernel
theorem c356trlrr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trlrr.values = true := by
  decide +kernel
theorem c356trlr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 14215683883894) c356trlrl c356trlrr (by decide +kernel) c356trlrl_closed c356trlrr_closed
theorem c356trl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 11392481993510) c356trll c356trlr (by decide +kernel) c356trll_closed c356trlr_closed
theorem c356trrll_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trrll.values = true := by
  decide +kernel
theorem c356trrlr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trrlr.values = true := by
  decide +kernel
theorem c356trrl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9283116242191) c356trrll c356trrlr (by decide +kernel) c356trrll_closed c356trrlr_closed
theorem c356trrrl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trrrl.values = true := by
  decide +kernel
theorem c356trrrr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trrrr.values = true := by
  decide +kernel
theorem c356trrr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9282915764139) c356trrrl c356trrrr (by decide +kernel) c356trrrl_closed c356trrrr_closed
theorem c356trr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1002655371083) c356trrl c356trrr (by decide +kernel) c356trrl_closed c356trrr_closed
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 982473777191) c356trl c356trr (by decide +kernel) c356trl_closed c356trr_closed
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5368713742) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 2230477457
noncomputable def c357tllll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x9ad8009b2e0cad8009b2e000304b166a897100097ac44b500097ac489700002e38a9700002e380000000060026400000600969800006000e680095280
noncomputable def c357tlllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x9ada7c97f409ad98c97f40cad98c97f400eb27c97f4097100097b3c4b500097b3c4bb04cfdf0096ea4dfdf004bb24dfdf000eb18c97f40
noncomputable def c357tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10370279268096) c357tllll c357tlllr
noncomputable def c357tllrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x97118c9e37c4b518c9e37ca9804cfc74889824dfc748a9824dfc74889804b1c748a9804b1c7480eb2fc97f409adafc97f40cadafc97f4089804cfc748
noncomputable def c357tllrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x2fef2a3188f40001c25a8f40001c2500018b32a3100324dfdf9800000030a014b527c9e37c9712fc9e37c4b52fc9e37c00000091415
noncomputable def c357tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10381603496828) c357tllrl c357tllrr
noncomputable def c357tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 13939983875904) c357tlll c357tllr
noncomputable def c357tlrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xcb2c00970bd001e4dfccd5cb2c0035e99001e4bf6ab19b2c00970bd001c4a94669001c4b1548d00018c938550002fc938550e4c00940659b2c0035e99
noncomputable def c357tlrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x89c44b1a525cb2efefb6e90e967c9a11d0e96fc9a11d9b2e7efb6e9cb2e7efb6e94b964bfaed997344d9aed94b944d9aed99b2efefb6e9
noncomputable def c357tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10391216172761) c357tlrll c357tlrlr
noncomputable def c357tlrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xcb2e7c9a16d9b2efc9a16d97364df815d4b964df815d9b2e7c9a16da9c64dfa52597344cf815d89c44cfa525a9c44cfa52589c64dfa5254b944cf815d
noncomputable def c357tlrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x4b5001f85a59712fe3d3814b52fe3d381971001f85a54b518e3d38197127e3d3819710017d3714b50017d37197118e3d3814b527e3d381
noncomputable def c357tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 13962666680685) c357tlrrl c357tlrrr
noncomputable def c357tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 11666283668773) c357tlrl c357tlrr
noncomputable def c357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 982473978433) c357tll c357tlr
noncomputable def c357trlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x96bc000120e89a40003e5e0e96fef8fb10014000120e2664000120e9712feb85a54b52feb85a54b518eb85a597127eb85a54b527eb85a50e967ef8fb1
noncomputable def c357trllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x9b5efc9befe9b5e7c9befecb5e7c9befe0ed6fc9befe9b5d8c9befecb5d8c9befe0e8c00962a600544b192ce0ed58c9befe0ed67c9befe
noncomputable def c357trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 11657614999134) c357trlll c357trllr
noncomputable def c357trlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x976c4cf93be00564df93be89a64dfd78ea9a64dfd78e4b1c4cf93bea9a44b1d78e89a44cfd78e9b5c0099f66cb5c0099f6689a44b1d78ea9a44cfd78e
noncomputable def c357trlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x1e7c94a73001c009262b001c4a0344f001d8c94a7300018aa181f0002fe6181f976e4df93be000048a0e03000249c0e030e4c0002027
noncomputable def c357trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5162095580094) c357trlrl c357trlrr
noncomputable def c357trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 13975551590142) c357trll c357trlr
noncomputable def c357trrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x97367eb970b4b967eb970b4b9401f970b97358eb970b4b958eb970b971000eb8f74b5000eb8f79b2c0004c7fcb2c0004c7f001e4d05897973401f970b
noncomputable def c357trrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x4b944b86d2f0e944cfa9270e964dfa92797344b86d2f9b2f5c29b13cb2f5c29b134b96feb970b9b2cfc29b13cb2cfc29b130e944b1a927
noncomputable def c357trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10391403599627) c357trrll c357trrlr
noncomputable def c357trrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x9b2c4b189af0e975c2cb530e967c0d9970e96fc0d9979b2efc07537cb2efc075374b964d06d2f9b2e7c07537cb2e7c075370e94fc2cb53
noncomputable def c357trrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x4b52fd2c1c797127d2c1c74b527d2c1c79712fd2c1c7cb2e4df89af97118d2c1c79b2c4cf89afcb2c4cf89af9b2e4df89af4b518d2c1c7
noncomputable def c357trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 13961943681455) c357trrrl c357trrrr
noncomputable def c357trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10391217270063) c357trrl c357trrr
noncomputable def c357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8317913715) c357trl c357trr
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10381354042789) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 7 0xbfae7eb63ae4df133efc99f258c912c401f0024000), (unpackWindows 10 2 7 0x4b952d497372cb9b2e5c40e94393001c000), c357t⟩
theorem c357tllll_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tllll.values = true := by
  decide +kernel
theorem c357tlllr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tlllr.values = true := by
  decide +kernel
theorem c357tlll_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10370279268096) c357tllll c357tlllr (by decide +kernel) c357tllll_closed c357tlllr_closed
theorem c357tllrl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tllrl.values = true := by
  decide +kernel
theorem c357tllrr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tllrr.values = true := by
  decide +kernel
theorem c357tllr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10381603496828) c357tllrl c357tllrr (by decide +kernel) c357tllrl_closed c357tllrr_closed
theorem c357tll_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 13939983875904) c357tlll c357tllr (by decide +kernel) c357tlll_closed c357tllr_closed
theorem c357tlrll_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tlrll.values = true := by
  decide +kernel
theorem c357tlrlr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tlrlr.values = true := by
  decide +kernel
theorem c357tlrl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10391216172761) c357tlrll c357tlrlr (by decide +kernel) c357tlrll_closed c357tlrlr_closed
theorem c357tlrrl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tlrrl.values = true := by
  decide +kernel
theorem c357tlrrr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tlrrr.values = true := by
  decide +kernel
theorem c357tlrr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 13962666680685) c357tlrrl c357tlrrr (by decide +kernel) c357tlrrl_closed c357tlrrr_closed
theorem c357tlr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 11666283668773) c357tlrl c357tlrr (by decide +kernel) c357tlrl_closed c357tlrr_closed
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 982473978433) c357tll c357tlr (by decide +kernel) c357tll_closed c357tlr_closed
theorem c357trlll_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trlll.values = true := by
  decide +kernel
theorem c357trllr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trllr.values = true := by
  decide +kernel
theorem c357trll_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 11657614999134) c357trlll c357trllr (by decide +kernel) c357trlll_closed c357trllr_closed
theorem c357trlrl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trlrl.values = true := by
  decide +kernel
theorem c357trlrr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trlrr.values = true := by
  decide +kernel
theorem c357trlr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5162095580094) c357trlrl c357trlrr (by decide +kernel) c357trlrl_closed c357trlrr_closed
theorem c357trl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 13975551590142) c357trll c357trlr (by decide +kernel) c357trll_closed c357trlr_closed
theorem c357trrll_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trrll.values = true := by
  decide +kernel
theorem c357trrlr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trrlr.values = true := by
  decide +kernel
theorem c357trrl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10391403599627) c357trrll c357trrlr (by decide +kernel) c357trrll_closed c357trrlr_closed
theorem c357trrrl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trrrl.values = true := by
  decide +kernel
theorem c357trrrr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trrrr.values = true := by
  decide +kernel
theorem c357trrr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 13961943681455) c357trrrl c357trrrr (by decide +kernel) c357trrrl_closed c357trrrr_closed
theorem c357trr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10391217270063) c357trrl c357trrr (by decide +kernel) c357trrl_closed c357trrr_closed
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8317913715) c357trl c357trr (by decide +kernel) c357trl_closed c357trr_closed
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10381354042789) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 2230477477
noncomputable def c358tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0xc70aec1b2e8c709cc1b2e8d309cc1b2e84baa0ddaad84ba84b9aad8cf120ddaad8cf80009aee44b480097ac4d3080095e9800304b166a80e6800952800000000060026400000600ce580000600c7080095e98cf104b9aad8
noncomputable def c358tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0xc79c0033e5900018c938550002ec938550002eed2a310000009141500018b32a310e4c003324100320dddb904b4aec1df74cf82ec1df744b49cc1df740eb1cc17f380eb2ec17f38cf81cc1df7400000030a01
noncomputable def c358tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 14502741521128) c358tlll c358tllr
noncomputable def c358tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0xd39eed59b11d39dcd59b11c79eed59b11cfa60d99709cfa44af97094b8e0d99709c79dcd59b114b4800fb4f5001e0bf6ab1001e0ddc8d5d39c0094c7d0e4c0094065001c4a94669c79c0094c7d001c4b1548d4b8c4af9709
noncomputable def c358tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x4b4aed1bdbd4b49cd1bdbdcf81cd1bdbd0e95cd58fa9d39eec17535cf8000fb55d0e96ed58fa9d39dcc17535cfa60dd6d2dc79dcc17535cfa44b96d2d0e96ec19d1d4b8c4b96d2d4b8e0dd6d2dc79eec17535
noncomputable def c358tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1002283572509) c358tlrl c358tlrr
noncomputable def c358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 14541685735001) c358tll c358tlr
noncomputable def c358trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0x4b1c4b98356a5be0dda306c1be0dda306a5bc4b9a3060ed5cc1bafe0ed6ec1bafec1bc4b9a306d32c00972be0e8c00962a6c72c00972bea4f40001e260014000120e2664000120ece7c000120ec15c0001e2600544b192ce
noncomputable def c358trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0xd39c0002c3f001c009262bc79c0002c3f0002ee4181f000249c0e0300018aa181f0e4c000202700560dd93b6c72eec1bb66d32eec1bb66c72dcc1bb664b1e0dd8356cf360dd8356d32dcc1bb66000048a0e03
noncomputable def c358trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 14238969594710) c358trll c358trlr
noncomputable def c358trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0xcfa5cd1cf7bcfa400fcf6b4b8dcd1cf7b0e968dec74bd39e0ddc1470e947dac74b4b8c00fcf6bd39c4b9c1470e960dda527c79c4b9c147001e0ce5897001d8c94a73001eec94a730e944b1a527c79e0ddc147
noncomputable def c358trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0xd39eeb689a7d39dcb689a7c79eeb689a7cfa60ba859fcfa44a6859f4b8e0ba859fc79dcb689a70e96eb6d58fd39e8ded3830e95cb6d58fd39c7dad383cfa6ed1cf7bc79c7dad383c79e8ded3834b8c4a6859f
noncomputable def c358trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5192327221115) c358trrl c358trrr
noncomputable def c358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7593800783) c358trl c358trr
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 14260076920253) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 7 0x8376ed17346ec96326ec173044b912c400f0024000), (unpackWindows 10 2 7 0xcfa74e7c79d2e3cf812d20e94393001c000), c358t⟩
theorem c358tlll_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tlll.values = true := by
  decide +kernel
theorem c358tllr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tllr.values = true := by
  decide +kernel
theorem c358tll_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 14502741521128) c358tlll c358tllr (by decide +kernel) c358tlll_closed c358tllr_closed
theorem c358tlrl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tlrl.values = true := by
  decide +kernel
theorem c358tlrr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tlrr.values = true := by
  decide +kernel
theorem c358tlr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1002283572509) c358tlrl c358tlrr (by decide +kernel) c358tlrl_closed c358tlrr_closed
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 14541685735001) c358tll c358tlr (by decide +kernel) c358tll_closed c358tlr_closed
theorem c358trll_closed : every (GhostNGram.checkLocal c358M c358S 1) c358trll.values = true := by
  decide +kernel
theorem c358trlr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358trlr.values = true := by
  decide +kernel
theorem c358trl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 14238969594710) c358trll c358trlr (by decide +kernel) c358trll_closed c358trlr_closed
theorem c358trrl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358trrl.values = true := by
  decide +kernel
theorem c358trrr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358trrr.values = true := by
  decide +kernel
theorem c358trr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5192327221115) c358trrl c358trrr (by decide +kernel) c358trrl_closed c358trrr_closed
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7593800783) c358trl c358trr (by decide +kernel) c358trl_closed c358trr_closed
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 14260076920253) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 3510637217
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334c0203370cd33370f133c703100c303003c7cf1
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ff03c30fcc3ff3333cf333f0f83333ccfcf3
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 3512237217
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3230fb0cd3337ccd03c70f100c3c30c0c40cd
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0f33cfcf3ccccf33fccfc0f
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 4790637217
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfc0ffccf3333ccccf330fb0cdc00b0f100c00f10334333
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 4792237217
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cfcf33ccc333cccff33c0c80cdc3340f100c0c30c3c4c3e
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 8630477357
noncomputable def c363t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f33c03ff0330c0ccf03300ccc00cd0c0f800f1000c0300c000340033
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c363t⟩
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  decide +kernel
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 8630477377
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30f833333cc0cd00c0c0c03c403e
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 8630477577
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e03343cd30f80f100c0c3c3cf03f1
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccf333f8ffe0cccff3
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 9910637217
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc023334fcd3c34ff130340cd03c73f000c733000c3030c3c0cf1
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccff03cff3003c30f0ccfcfefff8f3e30fbc3efcf8cf3
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 9912237217
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3334fcd3034f0d0337ff000c7f3000c3c30f3c00f1
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03c30ffc3ccf33fccf3e3cc8c3e0ccc00f
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 11190477217
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0ccccf3033403003c4c3e
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 15030477257
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800068e39ce0000e0c0038075e6d0000003645407b8003e6500003ad79b400d8075af00000000ca04f77800345400000000600f7c800018001f6000ebc2ef4000050d
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe01f377c0038eb5bf301ee00032dc003800dbcb01ee01d5f5c0000ebcd9f3dde002a28c00001b23838dce0000e0df1b800038300015af0e0eef88000bab
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3192100225923) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xeb500ea00340018000), (unpackWindows 9 3 5 0x3e3701ef77c4f77c6e7b9ce739c0038000), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 2) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3192100225923) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 15030477277
noncomputable def c370tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf5fcef79c03d7f7bde700f5fde779c03d7e0bde700f5f8ef79c03d7e01de700f5f8e779c000000000600f5c80001803d7e005e700f5fce779c0
noncomputable def c370tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3d5a01dd130f56cef344c3d5b7bcd130f56801744c3d5b79cd130f5682f344c3d5a01cd130f568e7344c3d5b39cd130f568ef344c
noncomputable def c370tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054011831372) c370tllll c370tlllr
noncomputable def c370tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3739ce7c007d80039f0003601ce7c000d8e739f03d5a3bdd130f56cef744c3d5b39dd130f56de7744c3d5a0bdd130f56def744c
noncomputable def c370tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3d5b39ade84f56800b7a13d5a01ade84f568e6b7a101f77bce7c0000000328101f60bce7c007d8ef39f001f73bce7c0000000b815
noncomputable def c370tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3722918384) c370tllrl c370tllrr
noncomputable def c370tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054026986572) c370tlll c370tllr
noncomputable def c370tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3d5a0bdde84f568e777a13d5b39dde84f56de777a13d5b7bade84f5680177a13d5a0bade84f568eeb7a13d5b3bade84f5680777a1
noncomputable def c370tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3d5b3bde0f4f56de7783d3d5a0bde0f4f568ef783d3d5a01de0f4f568e7783d3d5b3bdde84f56def77a13d5a005e0f4f56ce7783d
noncomputable def c370tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054027511713) c370tlrll c370tlrlr
noncomputable def c370tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa000163807a8ef3e7d01eb3bcf9f407adef3e7d000139cf9b4003de73e6d01ea000f9940038073e6d000039cf9b407a82f3e7d
noncomputable def c370tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab5f7bceebaad782f3baeab5e3bceebaad7cef3baeab5e39ceebaad7ce73baeab5e0002ebaad78003baeab5e01ceebaad7de73bae
noncomputable def c370tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2943126341006) c370tlrrl c370tlrrr
noncomputable def c370tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054111397949) c370tlrl c370tlrr
noncomputable def c370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054110824353) c370tll c370tlr
noncomputable def c370trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab5001cd73aad7cef7baeab5f7bdeebaad400035ceab5f79deebaad782f7baeab5e01deebaad78e77baeab5f39deebaad78ef7bae
noncomputable def c370trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab5139dd73aad400175ceab5001dd73aad40e775ceab503bcd73aad44ef35ceab5139cd73aad45e735ceab500bcd73aad45ef35ce
noncomputable def c370trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2943141492174) c370trlll c370trllr
noncomputable def c370trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab5e01cef7aad40003bdeab5e000ef7aad40073bdeab517bdd73aad40000bdeab500bdd73aad40ef75ceab513bdd73aad78000bde
noncomputable def c370trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab513bcef7aad782f3bdeab503bcef7aad78ef3bdeab5179cef7aad7de73bdeab5e39cef7aad44e73bdeab5f39cef7aad402f3bde
noncomputable def c370trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2943141493726) c370trlrl c370trlrr
noncomputable def c370trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2943225394638) c370trll c370trlr
noncomputable def c370trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab5f39def7aad40e77bdeab5e39def7aad44e77bdeab5e005ef7aad40077bdeab517bcef7aad7def3bdeab50005ef7aad78077bde
noncomputable def c370trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5c0e0ead7cef7bdeab517bdef7aad7def7bdeab503bdef7aad78ef7bdeab5f79def7aad402f7bdeab5e0bdef7aad44ef7bde
noncomputable def c370trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2943225396190) c370trrll c370trrlr
noncomputable def c370trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1ea39cdb3c07adef0fb7000e002eb0c07a80736cf01ea0bc3edc07a8ef0fb7000039f367c0004e7cd9f01ea00032bc07acef0fb7
noncomputable def c370trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf79cebcc003de7cdd7000e39cebcc003ce73af301eb3bcdb3c07adef36cf01eb79cdb3c07a82f36cf01ea3bcdb3c003807cdd7
noncomputable def c370trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32965605071) c370trrrl c370trrrr
noncomputable def c370trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82297731) c370trrl c370trrr
noncomputable def c370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944148650974) c370trl c370trr
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944065960878) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xbdef3bdc77b82f7bcef39dc73b8077002f7bce7798ef305e779ce7398e7300e6002c0018000), (unpackWindows 4 3 5 0x1ea7ab40038000), c370t⟩
theorem c370tllll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tllll.values = true := by
  decide +kernel
theorem c370tlllr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlllr.values = true := by
  decide +kernel
theorem c370tlll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054011831372) c370tllll c370tlllr (by decide +kernel) c370tllll_closed c370tlllr_closed
theorem c370tllrl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tllrl.values = true := by
  decide +kernel
theorem c370tllrr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tllrr.values = true := by
  decide +kernel
theorem c370tllr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3722918384) c370tllrl c370tllrr (by decide +kernel) c370tllrl_closed c370tllrr_closed
theorem c370tll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054026986572) c370tlll c370tllr (by decide +kernel) c370tlll_closed c370tllr_closed
theorem c370tlrll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlrll.values = true := by
  decide +kernel
theorem c370tlrlr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlrlr.values = true := by
  decide +kernel
theorem c370tlrl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054027511713) c370tlrll c370tlrlr (by decide +kernel) c370tlrll_closed c370tlrlr_closed
theorem c370tlrrl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlrrl.values = true := by
  decide +kernel
theorem c370tlrrr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlrrr.values = true := by
  decide +kernel
theorem c370tlrr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2943126341006) c370tlrrl c370tlrrr (by decide +kernel) c370tlrrl_closed c370tlrrr_closed
theorem c370tlr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054111397949) c370tlrl c370tlrr (by decide +kernel) c370tlrl_closed c370tlrr_closed
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054110824353) c370tll c370tlr (by decide +kernel) c370tll_closed c370tlr_closed
theorem c370trlll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trlll.values = true := by
  decide +kernel
theorem c370trllr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trllr.values = true := by
  decide +kernel
theorem c370trll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2943141492174) c370trlll c370trllr (by decide +kernel) c370trlll_closed c370trllr_closed
theorem c370trlrl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trlrl.values = true := by
  decide +kernel
theorem c370trlrr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trlrr.values = true := by
  decide +kernel
theorem c370trlr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2943141493726) c370trlrl c370trlrr (by decide +kernel) c370trlrl_closed c370trlrr_closed
theorem c370trl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2943225394638) c370trll c370trlr (by decide +kernel) c370trll_closed c370trlr_closed
theorem c370trrll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trrll.values = true := by
  decide +kernel
theorem c370trrlr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trrlr.values = true := by
  decide +kernel
theorem c370trrl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2943225396190) c370trrll c370trrlr (by decide +kernel) c370trrll_closed c370trrlr_closed
theorem c370trrrl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trrrl.values = true := by
  decide +kernel
theorem c370trrrr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trrrr.values = true := by
  decide +kernel
theorem c370trrr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32965605071) c370trrrl c370trrrr (by decide +kernel) c370trrrl_closed c370trrrr_closed
theorem c370trr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82297731) c370trrl c370trrr (by decide +kernel) c370trrl_closed c370trrr_closed
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944148650974) c370trl c370trr (by decide +kernel) c370trl_closed c370trr_closed
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944065960878) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 15030477457
noncomputable def c371tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1eef000034d43ddf1056b5aa83ddf1ad6b5aa83ddf100015aa8000000000018001ef9000001803ddf100000aa83ddf1002b5aa8
noncomputable def c371tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1eff002b5af00001b00075af0000fb002b5af0000fb00003af001eef002b54d401eef056b54d401eefad6b54d401eff00015af0
noncomputable def c371tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34011846104276) c371tlll c371tllr
noncomputable def c371tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x3dde9056b55553dde9000155553dde9002b555501eefad6b5e4501eef002b5e4501eef056b5e453dde900000555000000000d91500000000032813dde90000050d000fbad6b5af0000fb056b5af001eff056b5af00001bad6b5af001effad6b5af001eef00015e45
noncomputable def c371tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 116055038704) c371tll c371tlr
noncomputable def c371trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xf7056b5e7d00007ad6b5e6d000f7002b5e7d00007056b5e6d000f700003e650000700075e6d0000000eb5e6d00000ad6b5e6d
noncomputable def c371trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1eef002aa8a700000ad6bcd9f01eef0000a8a700000ad6bc383000050000068e00000001b2383000001d6bc3830000000ebcd9f
noncomputable def c371trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1063766417021) c371trll c371trlr
noncomputable def c371trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x7ad6b5bf30000700eb5bf300007056b5bf300007056bcddf000f7ad6b57d7000070007cddf00007ad6bcddf000f7002b57d7000070000dbcb000f7000757d7000f7056bcfbf01eefad6aa8a7000f700000cb7000f7002bcfbf000f7ad6bcfbf000f7056b57d7
noncomputable def c371tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34011936893095) c371trl c371trr
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1088420636742997) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 5 0xad6b5056b500eb5002b500075000150000d0000300000), (unpackWindows 4 4 5 0xf701eef0000700000), c371t⟩
theorem c371tlll_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tlll.values = true := by
  decide +kernel
theorem c371tllr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tllr.values = true := by
  decide +kernel
theorem c371tll_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34011846104276) c371tlll c371tllr (by decide +kernel) c371tlll_closed c371tllr_closed
theorem c371tlr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tlr.values = true := by
  decide +kernel
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 116055038704) c371tll c371tlr (by decide +kernel) c371tll_closed c371tlr_closed
theorem c371trll_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trll.values = true := by
  decide +kernel
theorem c371trlr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trlr.values = true := by
  decide +kernel
theorem c371trl_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1063766417021) c371trll c371trlr (by decide +kernel) c371trll_closed c371trlr_closed
theorem c371trr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trr.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34011936893095) c371trl c371trr (by decide +kernel) c371trl_closed c371trr_closed
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 3) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1088420636742997) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part180
