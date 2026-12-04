import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c4992M : Machine 4 := unpackMachine4 6200643577
noncomputable def c4992tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xa759600139d2900000cbe33201b519600139d29ef7ac0272f8f4b53ac0272f8f4a77ac0272f8f40000000003201000070272f8f4a32ca00009cd8eb2ca00009cd8000007c66f89c0000000000180000000006f89c01d9600009ca865a8c0272f8f4
noncomputable def c4992tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x65a8c0273aedab53ac0273aedaef7bd4e5f1eb2b53bd4e5f1eb2a77bd4e5f1eb2000070273aeb23b2d44e5f1eb2000008cdf1382000004e5f199e000007c664382000ec00139d5900000000643820000000df138265a9d4e5f1eb2
noncomputable def c4992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4210674269134121) c4992tll c4992tlr
noncomputable def c4992trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xa77ac00139b3fef7ac00139b3f65a8c00139b3f000ec00003b3f000eccbe33b3fb53ac00139b3fa32ca00000b27000070000379300007cbe337936595600000483ef7ac0273aeda3b2ca0000048301d960000050feb2ca00000b27
noncomputable def c4992trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xa759d001397ebef59d001397eb000fd001397eba759600009567ef59600009567b519d001397eb01d964e5f1a4fa77bd0272f647ef7bd0272f64765a9d0272f647000077c66f6473b2d40272f647b53bd0272f647b519600009567
noncomputable def c4992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30065227335) c4992trl c4992trr
noncomputable def c4992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2946330426322650) c4992tl c4992tr
noncomputable def c4992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 5 0x139cbe334e5f10272f7c66f0006f000090000300000), (unpackWindows 18 4 5 0xef7bda77bdb53bd65a9def596a7596b519601d963b2d4ef7aca77acb53ac65a8c000eceb2caa32ca0000700000), c4992t⟩
theorem c4992tll_closed : every (GhostNGram.checkLocal c4992M c4992S 3) c4992tll.values = true := by
  decide +kernel
theorem c4992tlr_closed : every (GhostNGram.checkLocal c4992M c4992S 3) c4992tlr.values = true := by
  decide +kernel
theorem c4992tl_closed : every (GhostNGram.checkLocal c4992M c4992S 3) c4992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4210674269134121) c4992tll c4992tlr (by decide +kernel) c4992tll_closed c4992tlr_closed
theorem c4992trl_closed : every (GhostNGram.checkLocal c4992M c4992S 3) c4992trl.values = true := by
  decide +kernel
theorem c4992trr_closed : every (GhostNGram.checkLocal c4992M c4992S 3) c4992trr.values = true := by
  decide +kernel
theorem c4992tr_closed : every (GhostNGram.checkLocal c4992M c4992S 3) c4992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30065227335) c4992trl c4992trr (by decide +kernel) c4992trl_closed c4992trr_closed
theorem c4992t_closed : every (GhostNGram.checkLocal c4992M c4992S 3) c4992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2946330426322650) c4992tl c4992tr (by decide +kernel) c4992tl_closed c4992tr_closed
noncomputable def c4992 : VerifiedNonhalting4 := ⟨c4992M,
  GhostNGram.check_neverHalts c4992M c4992S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4992t_closed)⟩
noncomputable def c4993M : Machine 4 := unpackMachine4 6203843577
noncomputable def c4993tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ff3c3fc03ff30ffc00ff303fc000c000f0c03c0c3fc
noncomputable def c4993tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c1c030403c1c0f07fffc0fff33ffc3fff000c1
noncomputable def c4993tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249852) c4993tlll c4993tllr
noncomputable def c4993tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcc8cf32f3cc83f32f0cc80f3200ccb033230ccb0f32
noncomputable def c4993tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff20ffcb3ff23ffc8cff2ffcc80ff2c3fcbcff2
noncomputable def c4993tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c4993tlrl c4993tlrr
noncomputable def c4993tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246721) c4993tll c4993tlr
noncomputable def c4993trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cffffe000cc30f30fffb3ffec3ff8cffef3ff8fffe
noncomputable def c4993trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000f3ffcffff30003c3ff3ccfccf3f3fcfcf3ff3
noncomputable def c4993trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c4993trll c4993trlr
noncomputable def c4993trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cf30f3fc3cf0cf3c03cfc033cc0cff033f03cf
noncomputable def c4993trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf0ff3f3fcf3ff3ccfcffcf3c0fcfc3f3fcfcf
noncomputable def c4993trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62415) c4993trrl c4993trrr
noncomputable def c4993tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 207) c4993trl c4993trr
noncomputable def c4993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c4993tl c4993tr
noncomputable def c4993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4993t⟩
theorem c4993tlll_closed : every (GhostNGram.checkLocal c4993M c4993S 2) c4993tlll.values = true := by
  decide +kernel
theorem c4993tllr_closed : every (GhostNGram.checkLocal c4993M c4993S 2) c4993tllr.values = true := by
  decide +kernel
theorem c4993tll_closed : every (GhostNGram.checkLocal c4993M c4993S 2) c4993tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249852) c4993tlll c4993tllr (by decide +kernel) c4993tlll_closed c4993tllr_closed
theorem c4993tlrl_closed : every (GhostNGram.checkLocal c4993M c4993S 2) c4993tlrl.values = true := by
  decide +kernel
theorem c4993tlrr_closed : every (GhostNGram.checkLocal c4993M c4993S 2) c4993tlrr.values = true := by
  decide +kernel
theorem c4993tlr_closed : every (GhostNGram.checkLocal c4993M c4993S 2) c4993tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c4993tlrl c4993tlrr (by decide +kernel) c4993tlrl_closed c4993tlrr_closed
theorem c4993tl_closed : every (GhostNGram.checkLocal c4993M c4993S 2) c4993tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246721) c4993tll c4993tlr (by decide +kernel) c4993tll_closed c4993tlr_closed
theorem c4993trll_closed : every (GhostNGram.checkLocal c4993M c4993S 2) c4993trll.values = true := by
  decide +kernel
theorem c4993trlr_closed : every (GhostNGram.checkLocal c4993M c4993S 2) c4993trlr.values = true := by
  decide +kernel
theorem c4993trl_closed : every (GhostNGram.checkLocal c4993M c4993S 2) c4993trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c4993trll c4993trlr (by decide +kernel) c4993trll_closed c4993trlr_closed
theorem c4993trrl_closed : every (GhostNGram.checkLocal c4993M c4993S 2) c4993trrl.values = true := by
  decide +kernel
theorem c4993trrr_closed : every (GhostNGram.checkLocal c4993M c4993S 2) c4993trrr.values = true := by
  decide +kernel
theorem c4993trr_closed : every (GhostNGram.checkLocal c4993M c4993S 2) c4993trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62415) c4993trrl c4993trrr (by decide +kernel) c4993trrl_closed c4993trrr_closed
theorem c4993tr_closed : every (GhostNGram.checkLocal c4993M c4993S 2) c4993tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 207) c4993trl c4993trr (by decide +kernel) c4993trl_closed c4993trr_closed
theorem c4993t_closed : every (GhostNGram.checkLocal c4993M c4993S 2) c4993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c4993tl c4993tr (by decide +kernel) c4993tl_closed c4993tr_closed
noncomputable def c4993 : VerifiedNonhalting4 := ⟨c4993M,
  GhostNGram.check_neverHalts c4993M c4993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4993t_closed)⟩
noncomputable def c4994M : Machine 4 := unpackMachine4 6207043577
noncomputable def c4994tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xec0272f8f4a32ca00009cd8eb2ca00009cd8000070272f8f4000009a46f89c01d9600009ca80000000000180000007c669180000000006f89c3b2ca00009cd8
noncomputable def c4994tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x3f59600139d29000008cd2320101d9600139d29b519600139d29a77ac0272f8f4ef7ac0272f8f401fac0272f8f4b53ac0272f8f43f7ac0272f8f40000000003201
noncomputable def c4994tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1506932266563828) c4994tlll c4994tllr
noncomputable def c4994tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xfd4e5f1eb2000004e5f199e000074e5f1eb2b2ad44e5f1eb2000009a4643820000000df1382ef59600139d29000ec00139d5900000000643820000048df1382
noncomputable def c4994tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1fac0273aeda000070273aeb2000ec0273aeda55a8c0273aedaa77bd4e5f1eb201fbd4e5f1eb2b53bd4e5f1eb23f7bd4e5f1eb2ef7bd4e5f1eb2
noncomputable def c4994tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1507006554775218) c4994tlrl c4994tlrr
noncomputable def c4994tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2944036873936169) c4994tll c4994tlr
noncomputable def c4994trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x78cd2379301d960000050f01d967c66950f00007000037933b2ca0000048365956000004833f7ac0273aedaa77ac0273aedaef7ac0273aeda00000cbe33483
noncomputable def c4994trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xef7ac00139b3fb53ac00139b3f3f7ac00139b3fa77ac00139b3f000ec8cd23b3f55a8c00139b3feb2ca00000b273b2cacbe33b27000ec00003b3f01fac00139b3f
noncomputable def c4994trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2870592931892007) c4994trll c4994trlr
noncomputable def c4994trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x659564e5f1a4f3f7bd0272f647a77bd0272f647ef7bd0272f64755a9d0272f64701fbd0272f647000079a46f647b2ad40272f647000fd0272f647b53bd0272f647
noncomputable def c4994trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xef59d001397ebb519d001397eb3f59d001397eba759d001397eb000fd001397eb3f59600009567a759600009567ef5960000956701d9d001397eb
noncomputable def c4994trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3185929430799719) c4994trrl c4994trrr
noncomputable def c4994tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30065227335) c4994trl c4994trr
noncomputable def c4994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3188222984433370) c4994tl c4994tr
noncomputable def c4994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 5 0x139cbe334e5f10272f9a46f0006f7c669000098cd230000300000), (unpackWindows 26 4 5 0xef7bda77bd3f7bdb53bd01fbd55a9d000fdef596a75963f596b519601d9665956b2ad4ef7aca77ac3f7acb53ac01fac55a8c000eceb2caa32ca3b2ca0000700000), c4994t⟩
theorem c4994tlll_closed : every (GhostNGram.checkLocal c4994M c4994S 3) c4994tlll.values = true := by
  decide +kernel
theorem c4994tllr_closed : every (GhostNGram.checkLocal c4994M c4994S 3) c4994tllr.values = true := by
  decide +kernel
theorem c4994tll_closed : every (GhostNGram.checkLocal c4994M c4994S 3) c4994tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1506932266563828) c4994tlll c4994tllr (by decide +kernel) c4994tlll_closed c4994tllr_closed
theorem c4994tlrl_closed : every (GhostNGram.checkLocal c4994M c4994S 3) c4994tlrl.values = true := by
  decide +kernel
theorem c4994tlrr_closed : every (GhostNGram.checkLocal c4994M c4994S 3) c4994tlrr.values = true := by
  decide +kernel
theorem c4994tlr_closed : every (GhostNGram.checkLocal c4994M c4994S 3) c4994tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1507006554775218) c4994tlrl c4994tlrr (by decide +kernel) c4994tlrl_closed c4994tlrr_closed
theorem c4994tl_closed : every (GhostNGram.checkLocal c4994M c4994S 3) c4994tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2944036873936169) c4994tll c4994tlr (by decide +kernel) c4994tll_closed c4994tlr_closed
theorem c4994trll_closed : every (GhostNGram.checkLocal c4994M c4994S 3) c4994trll.values = true := by
  decide +kernel
theorem c4994trlr_closed : every (GhostNGram.checkLocal c4994M c4994S 3) c4994trlr.values = true := by
  decide +kernel
theorem c4994trl_closed : every (GhostNGram.checkLocal c4994M c4994S 3) c4994trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2870592931892007) c4994trll c4994trlr (by decide +kernel) c4994trll_closed c4994trlr_closed
theorem c4994trrl_closed : every (GhostNGram.checkLocal c4994M c4994S 3) c4994trrl.values = true := by
  decide +kernel
theorem c4994trrr_closed : every (GhostNGram.checkLocal c4994M c4994S 3) c4994trrr.values = true := by
  decide +kernel
theorem c4994trr_closed : every (GhostNGram.checkLocal c4994M c4994S 3) c4994trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3185929430799719) c4994trrl c4994trrr (by decide +kernel) c4994trrl_closed c4994trrr_closed
theorem c4994tr_closed : every (GhostNGram.checkLocal c4994M c4994S 3) c4994tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30065227335) c4994trl c4994trr (by decide +kernel) c4994trl_closed c4994trr_closed
theorem c4994t_closed : every (GhostNGram.checkLocal c4994M c4994S 3) c4994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3188222984433370) c4994tl c4994tr (by decide +kernel) c4994tl_closed c4994tr_closed
noncomputable def c4994 : VerifiedNonhalting4 := ⟨c4994M,
  GhostNGram.check_neverHalts c4994M c4994S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4994t_closed)⟩
noncomputable def c4995M : Machine 4 := unpackMachine4 15115843577
noncomputable def c4995tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc0ff33fc3ff30fc00c3c3c03f3cfc
noncomputable def c4995tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2fcc83f2cfcb332c3040320cc8f32
noncomputable def c4995tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c4995tll c4995tlr
noncomputable def c4995trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcef3383cecf3b0ce003b00e0338cce
noncomputable def c4995trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcff330cccf3f3cfff3
noncomputable def c4995tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c4995trl c4995trr
noncomputable def c4995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4995tl c4995tr
noncomputable def c4995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4995t⟩
theorem c4995tll_closed : every (GhostNGram.checkLocal c4995M c4995S 1) c4995tll.values = true := by
  decide +kernel
theorem c4995tlr_closed : every (GhostNGram.checkLocal c4995M c4995S 1) c4995tlr.values = true := by
  decide +kernel
theorem c4995tl_closed : every (GhostNGram.checkLocal c4995M c4995S 1) c4995tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c4995tll c4995tlr (by decide +kernel) c4995tll_closed c4995tlr_closed
theorem c4995trl_closed : every (GhostNGram.checkLocal c4995M c4995S 1) c4995trl.values = true := by
  decide +kernel
theorem c4995trr_closed : every (GhostNGram.checkLocal c4995M c4995S 1) c4995trr.values = true := by
  decide +kernel
theorem c4995tr_closed : every (GhostNGram.checkLocal c4995M c4995S 1) c4995tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c4995trl c4995trr (by decide +kernel) c4995trl_closed c4995trr_closed
theorem c4995t_closed : every (GhostNGram.checkLocal c4995M c4995S 1) c4995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4995tl c4995tr (by decide +kernel) c4995tl_closed c4995tr_closed
noncomputable def c4995 : VerifiedNonhalting4 := ⟨c4995M,
  GhostNGram.check_neverHalts c4995M c4995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4995t_closed)⟩
noncomputable def c4996M : Machine 4 := unpackMachine4 15131843577
noncomputable def c4996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbffc030403203f3cfc00c3c3cfcf03fc
noncomputable def c4996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33ccff333fcc330c38cce3f38f33
noncomputable def c4996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4996tl c4996tr
noncomputable def c4996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4996t⟩
theorem c4996tl_closed : every (GhostNGram.checkLocal c4996M c4996S 1) c4996tl.values = true := by
  decide +kernel
theorem c4996tr_closed : every (GhostNGram.checkLocal c4996M c4996S 1) c4996tr.values = true := by
  decide +kernel
theorem c4996t_closed : every (GhostNGram.checkLocal c4996M c4996S 1) c4996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4996tl c4996tr (by decide +kernel) c4996tl_closed c4996tr_closed
noncomputable def c4996 : VerifiedNonhalting4 := ⟨c4996M,
  GhostNGram.check_neverHalts c4996M c4996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4996t_closed)⟩
noncomputable def c4997M : Machine 4 := unpackMachine4 15141443577
noncomputable def c4997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff33cccfe3ff8ff30ccbffc0307cfc00c3c3c0ff03f2
noncomputable def c4997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4997t⟩
theorem c4997t_closed : every (GhostNGram.checkLocal c4997M c4997S 1) c4997t.values = true := by
  decide +kernel
noncomputable def c4997 : VerifiedNonhalting4 := ⟨c4997M,
  GhostNGram.check_neverHalts c4997M c4997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4997t_closed)⟩
noncomputable def c4998M : Machine 4 := unpackMachine4 15147843577
noncomputable def c4998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80c1f0c8332f3f03fc00c3c3c33f3ffc
noncomputable def c4998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccf33fcccff3ffbffe33fbcfe0ffbc33
noncomputable def c4998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4998tl c4998tr
noncomputable def c4998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4998t⟩
theorem c4998tl_closed : every (GhostNGram.checkLocal c4998M c4998S 1) c4998tl.values = true := by
  decide +kernel
theorem c4998tr_closed : every (GhostNGram.checkLocal c4998M c4998S 1) c4998tr.values = true := by
  decide +kernel
theorem c4998t_closed : every (GhostNGram.checkLocal c4998M c4998S 1) c4998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4998tl c4998tr (by decide +kernel) c4998tl_closed c4998tr_closed
noncomputable def c4998 : VerifiedNonhalting4 := ⟨c4998M,
  GhostNGram.check_neverHalts c4998M c4998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4998t_closed)⟩
noncomputable def c4999M : Machine 4 := unpackMachine4 15157443577
noncomputable def c4999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff33cccfe3ff8ff30ccbffc0307cfc00c3c3c0ff03f2
noncomputable def c4999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4999t⟩
theorem c4999t_closed : every (GhostNGram.checkLocal c4999M c4999S 1) c4999t.values = true := by
  decide +kernel
noncomputable def c4999 : VerifiedNonhalting4 := ⟨c4999M,
  GhostNGram.check_neverHalts c4999M c4999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4999t_closed)⟩
noncomputable def c5000M : Machine 4 := unpackMachine4 15163843577
noncomputable def c5000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff3fcccff3ff8cfe0ff8cf30ccbffc0307cfc00c3c3c0ff03f2
noncomputable def c5000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5000t⟩
theorem c5000t_closed : every (GhostNGram.checkLocal c5000M c5000S 1) c5000t.values = true := by
  decide +kernel
noncomputable def c5000 : VerifiedNonhalting4 := ⟨c5000M,
  GhostNGram.check_neverHalts c5000M c5000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5000t_closed)⟩
noncomputable def c5001M : Machine 4 := unpackMachine4 15167043577
noncomputable def c5001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04ffcfff00c133f3cfc00c03f0f0f03fc
noncomputable def c5001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcff333fc3ff3ff8cf30fc8cfe0ff83f3
noncomputable def c5001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5001tl c5001tr
noncomputable def c5001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5001t⟩
theorem c5001tl_closed : every (GhostNGram.checkLocal c5001M c5001S 1) c5001tl.values = true := by
  decide +kernel
theorem c5001tr_closed : every (GhostNGram.checkLocal c5001M c5001S 1) c5001tr.values = true := by
  decide +kernel
theorem c5001t_closed : every (GhostNGram.checkLocal c5001M c5001S 1) c5001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5001tl c5001tr (by decide +kernel) c5001tl_closed c5001tr_closed
noncomputable def c5001 : VerifiedNonhalting4 := ⟨c5001M,
  GhostNGram.check_neverHalts c5001M c5001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5001t_closed)⟩
noncomputable def c5002M : Machine 4 := unpackMachine4 16386299577
noncomputable def c5002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0d00040c100c00fc0ff000d
noncomputable def c5002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccf33fcccff0fc8c33ff340320cc8f33
noncomputable def c5002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5002tl c5002tr
noncomputable def c5002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5002t⟩
theorem c5002tl_closed : every (GhostNGram.checkLocal c5002M c5002S 1) c5002tl.values = true := by
  decide +kernel
theorem c5002tr_closed : every (GhostNGram.checkLocal c5002M c5002S 1) c5002tr.values = true := by
  decide +kernel
theorem c5002t_closed : every (GhostNGram.checkLocal c5002M c5002S 1) c5002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5002tl c5002tr (by decide +kernel) c5002tl_closed c5002tr_closed
noncomputable def c5002 : VerifiedNonhalting4 := ⟨c5002M,
  GhostNGram.check_neverHalts c5002M c5002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5002t_closed)⟩
noncomputable def c5003M : Machine 4 := unpackMachine4 16386379577
noncomputable def c5003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcff333fc3f2fff433233cc3fd33f7cfd0f040300ff00c1f0f4ffd
noncomputable def c5003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5003t⟩
theorem c5003t_closed : every (GhostNGram.checkLocal c5003M c5003S 1) c5003t.values = true := by
  decide +kernel
noncomputable def c5003 : VerifiedNonhalting4 := ⟨c5003M,
  GhostNGram.check_neverHalts c5003M c5003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5003t_closed)⟩
noncomputable def c5004M : Machine 4 := unpackMachine4 16386395577
noncomputable def c5004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0fc8cf33fcfcfdfff40c100c03fcf0f4332
noncomputable def c5004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5004t⟩
theorem c5004t_closed : every (GhostNGram.checkLocal c5004M c5004S 1) c5004t.values = true := by
  decide +kernel
noncomputable def c5004 : VerifiedNonhalting4 := ⟨c5004M,
  GhostNGram.check_neverHalts c5004M c5004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5004t_closed)⟩
noncomputable def c5005M : Machine 4 := unpackMachine4 17685443577
noncomputable def c5005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80c10cc8f3c00c033030f03fc
noncomputable def c5005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333fffcefc380cef338cf3
noncomputable def c5005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c5005tl c5005tr
noncomputable def c5005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5005t⟩
theorem c5005tl_closed : every (GhostNGram.checkLocal c5005M c5005S 1) c5005tl.values = true := by
  decide +kernel
theorem c5005tr_closed : every (GhostNGram.checkLocal c5005M c5005S 1) c5005tr.values = true := by
  decide +kernel
theorem c5005t_closed : every (GhostNGram.checkLocal c5005M c5005S 1) c5005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c5005tl c5005tr (by decide +kernel) c5005tl_closed c5005tr_closed
noncomputable def c5005 : VerifiedNonhalting4 := ⟨c5005M,
  GhostNGram.check_neverHalts c5005M c5005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5005t_closed)⟩
noncomputable def c5006M : Machine 4 := unpackMachine4 17695043577
noncomputable def c5006tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13ff3ffc0307cfc00c00f033f03fc
noncomputable def c5006tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0e3fcbff2f03bcf20ccbf3233c83f2
noncomputable def c5006tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5006tll c5006tlr
noncomputable def c5006trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fccccf3f3cfc330f38fceff38333
noncomputable def c5006trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3f30ffc3f0cfff3f
noncomputable def c5006tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c5006trl c5006trr
noncomputable def c5006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c5006tl c5006tr
noncomputable def c5006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5006t⟩
theorem c5006tll_closed : every (GhostNGram.checkLocal c5006M c5006S 1) c5006tll.values = true := by
  decide +kernel
theorem c5006tlr_closed : every (GhostNGram.checkLocal c5006M c5006S 1) c5006tlr.values = true := by
  decide +kernel
theorem c5006tl_closed : every (GhostNGram.checkLocal c5006M c5006S 1) c5006tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5006tll c5006tlr (by decide +kernel) c5006tll_closed c5006tlr_closed
theorem c5006trl_closed : every (GhostNGram.checkLocal c5006M c5006S 1) c5006trl.values = true := by
  decide +kernel
theorem c5006trr_closed : every (GhostNGram.checkLocal c5006M c5006S 1) c5006trr.values = true := by
  decide +kernel
theorem c5006tr_closed : every (GhostNGram.checkLocal c5006M c5006S 1) c5006tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c5006trl c5006trr (by decide +kernel) c5006trl_closed c5006trr_closed
theorem c5006t_closed : every (GhostNGram.checkLocal c5006M c5006S 1) c5006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c5006tl c5006tr (by decide +kernel) c5006tl_closed c5006tr_closed
noncomputable def c5006 : VerifiedNonhalting4 := ⟨c5006M,
  GhostNGram.check_neverHalts c5006M c5006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5006t_closed)⟩
noncomputable def c5007M : Machine 4 := unpackMachine4 17701443577
noncomputable def c5007t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff03fc8f0fe0c3cc00c1000c3f03c00ff00332
noncomputable def c5007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c5007t⟩
theorem c5007t_closed : every (GhostNGram.checkLocal c5007M c5007S 2) c5007t.values = true := by
  decide +kernel
noncomputable def c5007 : VerifiedNonhalting4 := ⟨c5007M,
  GhostNGram.check_neverHalts c5007M c5007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5007t_closed)⟩
noncomputable def c5008M : Machine 4 := unpackMachine4 17717443577
noncomputable def c5008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10f043fc00c03f033f0ffc
noncomputable def c5008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333ffffef0fbcfe0ff8cf3
noncomputable def c5008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5008tl c5008tr
noncomputable def c5008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5008t⟩
theorem c5008tl_closed : every (GhostNGram.checkLocal c5008M c5008S 1) c5008tl.values = true := by
  decide +kernel
theorem c5008tr_closed : every (GhostNGram.checkLocal c5008M c5008S 1) c5008tr.values = true := by
  decide +kernel
theorem c5008t_closed : every (GhostNGram.checkLocal c5008M c5008S 1) c5008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5008tl c5008tr (by decide +kernel) c5008tl_closed c5008tr_closed
noncomputable def c5008 : VerifiedNonhalting4 := ⟨c5008M,
  GhostNGram.check_neverHalts c5008M c5008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5008t_closed)⟩
noncomputable def c5009M : Machine 4 := unpackMachine4 17727043577
noncomputable def c5009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffff8cf33fcc3f2f0f80c100c03fc0ccbcfe
noncomputable def c5009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5009t⟩
theorem c5009t_closed : every (GhostNGram.checkLocal c5009M c5009S 1) c5009t.values = true := by
  decide +kernel
noncomputable def c5009 : VerifiedNonhalting4 := ⟨c5009M,
  GhostNGram.check_neverHalts c5009M c5009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5009t_closed)⟩
noncomputable def c5010M : Machine 4 := unpackMachine4 18965443577
noncomputable def c5010tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f0f3c00c03300cf3f3c
noncomputable def c5010tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3380ce33380f2fff00c10cc83f2
noncomputable def c5010tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c5010tll c5010tlr
noncomputable def c5010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fcf3f33ffff3f3ccff3fcccfceff3bc3333ccc3f
noncomputable def c5010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c5010tl c5010tr
noncomputable def c5010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5010t⟩
theorem c5010tll_closed : every (GhostNGram.checkLocal c5010M c5010S 1) c5010tll.values = true := by
  decide +kernel
theorem c5010tlr_closed : every (GhostNGram.checkLocal c5010M c5010S 1) c5010tlr.values = true := by
  decide +kernel
theorem c5010tl_closed : every (GhostNGram.checkLocal c5010M c5010S 1) c5010tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c5010tll c5010tlr (by decide +kernel) c5010tll_closed c5010tlr_closed
theorem c5010tr_closed : every (GhostNGram.checkLocal c5010M c5010S 1) c5010tr.values = true := by
  decide +kernel
theorem c5010t_closed : every (GhostNGram.checkLocal c5010M c5010S 1) c5010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c5010tl c5010tr (by decide +kernel) c5010tl_closed c5010tr_closed
noncomputable def c5010 : VerifiedNonhalting4 := ⟨c5010M,
  GhostNGram.check_neverHalts c5010M c5010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5010t_closed)⟩
noncomputable def c5011M : Machine 4 := unpackMachine4 18975043577
noncomputable def c5011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3bfce0fc83c10cc83cefff03fc3ff0cfc00c00f0f3f00c1
noncomputable def c5011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcf3ffcffcfff0fcff3ffcccf30ccff33f3cc33f
noncomputable def c5011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c5011tl c5011tr
noncomputable def c5011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5011t⟩
theorem c5011tl_closed : every (GhostNGram.checkLocal c5011M c5011S 1) c5011tl.values = true := by
  decide +kernel
theorem c5011tr_closed : every (GhostNGram.checkLocal c5011M c5011S 1) c5011tr.values = true := by
  decide +kernel
theorem c5011t_closed : every (GhostNGram.checkLocal c5011M c5011S 1) c5011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c5011tl c5011tr (by decide +kernel) c5011tl_closed c5011tr_closed
noncomputable def c5011 : VerifiedNonhalting4 := ⟨c5011M,
  GhostNGram.check_neverHalts c5011M c5011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5011t_closed)⟩
noncomputable def c5012M : Machine 4 := unpackMachine4 18997443577
noncomputable def c5012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3320fcbffc03043c1f3f03fc00c03f033f0ffc
noncomputable def c5012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff33ccff33ffbffef0cfc3f
noncomputable def c5012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c5012tl c5012tr
noncomputable def c5012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5012t⟩
theorem c5012tl_closed : every (GhostNGram.checkLocal c5012M c5012S 1) c5012tl.values = true := by
  decide +kernel
theorem c5012tr_closed : every (GhostNGram.checkLocal c5012M c5012S 1) c5012tr.values = true := by
  decide +kernel
theorem c5012t_closed : every (GhostNGram.checkLocal c5012M c5012S 1) c5012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c5012tl c5012tr (by decide +kernel) c5012tl_closed c5012tr_closed
noncomputable def c5012 : VerifiedNonhalting4 := ⟨c5012M,
  GhostNGram.check_neverHalts c5012M c5012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5012t_closed)⟩
noncomputable def c5013M : Machine 4 := unpackMachine4 19007043577
noncomputable def c5013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe3ff83c10cc83f2f3f03fc00c03f033f00c1
noncomputable def c5013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3fcfc3ff0cccf30fcccff
noncomputable def c5013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c5013tl c5013tr
noncomputable def c5013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5013t⟩
theorem c5013tl_closed : every (GhostNGram.checkLocal c5013M c5013S 1) c5013tl.values = true := by
  decide +kernel
theorem c5013tr_closed : every (GhostNGram.checkLocal c5013M c5013S 1) c5013tr.values = true := by
  decide +kernel
theorem c5013t_closed : every (GhostNGram.checkLocal c5013M c5013S 1) c5013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c5013tl c5013tr (by decide +kernel) c5013tl_closed c5013tr_closed
noncomputable def c5013 : VerifiedNonhalting4 := ⟨c5013M,
  GhostNGram.check_neverHalts c5013M c5013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5013t_closed)⟩
noncomputable def c5014M : Machine 4 := unpackMachine4 1093451277
noncomputable def c5014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc800e030403003303cd
noncomputable def c5014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5014t⟩
theorem c5014t_closed : every (GhostNGram.checkLocal c5014M c5014S 1) c5014t.values = true := by
  decide +kernel
noncomputable def c5014 : VerifiedNonhalting4 := ⟨c5014M,
  GhostNGram.check_neverHalts c5014M c5014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5014t_closed)⟩
noncomputable def c5015M : Machine 4 := unpackMachine4 1096651277
noncomputable def c5015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccf300c833200380c103340cc00c000c00043cd
noncomputable def c5015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5015t⟩
theorem c5015t_closed : every (GhostNGram.checkLocal c5015M c5015S 1) c5015t.values = true := by
  decide +kernel
noncomputable def c5015 : VerifiedNonhalting4 := ⟨c5015M,
  GhostNGram.check_neverHalts c5015M c5015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5015t_closed)⟩
noncomputable def c5016M : Machine 4 := unpackMachine4 1099851277
noncomputable def c5016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333cc0320cc800e03040cd00c000c03303cd
noncomputable def c5016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5016t⟩
theorem c5016t_closed : every (GhostNGram.checkLocal c5016M c5016S 1) c5016t.values = true := by
  decide +kernel
noncomputable def c5016 : VerifiedNonhalting4 := ⟨c5016M,
  GhostNGram.check_neverHalts c5016M c5016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5016t_closed)⟩
noncomputable def c5017M : Machine 4 := unpackMachine4 1103051277
noncomputable def c5017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc00e00cc3cd00c00cc0304332
noncomputable def c5017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5017t⟩
theorem c5017t_closed : every (GhostNGram.checkLocal c5017M c5017S 1) c5017t.values = true := by
  decide +kernel
noncomputable def c5017 : VerifiedNonhalting4 := ⟨c5017M,
  GhostNGram.check_neverHalts c5017M c5017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5017t_closed)⟩
noncomputable def c5018M : Machine 4 := unpackMachine4 1109451277
noncomputable def c5018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc800e030403003303cd
noncomputable def c5018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5018t⟩
theorem c5018t_closed : every (GhostNGram.checkLocal c5018M c5018S 1) c5018t.values = true := by
  decide +kernel
noncomputable def c5018 : VerifiedNonhalting4 := ⟨c5018M,
  GhostNGram.check_neverHalts c5018M c5018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5018t_closed)⟩
noncomputable def c5019M : Machine 4 := unpackMachine4 1112651277
noncomputable def c5019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccf300c833200380c103340cc00c000c00043cd
noncomputable def c5019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5019t⟩
theorem c5019t_closed : every (GhostNGram.checkLocal c5019M c5019S 1) c5019t.values = true := by
  decide +kernel
noncomputable def c5019 : VerifiedNonhalting4 := ⟨c5019M,
  GhostNGram.check_neverHalts c5019M c5019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5019t_closed)⟩
noncomputable def c5020M : Machine 4 := unpackMachine4 1115851277
noncomputable def c5020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333cc0320cc800e03040cd00c000c03303cd
noncomputable def c5020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5020t⟩
theorem c5020t_closed : every (GhostNGram.checkLocal c5020M c5020S 1) c5020t.values = true := by
  decide +kernel
noncomputable def c5020 : VerifiedNonhalting4 := ⟨c5020M,
  GhostNGram.check_neverHalts c5020M c5020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5020t_closed)⟩
noncomputable def c5021M : Machine 4 := unpackMachine4 1119051277
noncomputable def c5021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc00e00cc3cd00c00cc0304332
noncomputable def c5021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5021t⟩
theorem c5021t_closed : every (GhostNGram.checkLocal c5021M c5021S 1) c5021t.values = true := by
  decide +kernel
noncomputable def c5021 : VerifiedNonhalting4 := ⟨c5021M,
  GhostNGram.check_neverHalts c5021M c5021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5021t_closed)⟩
noncomputable def c5022M : Machine 4 := unpackMachine4 1125451277
noncomputable def c5022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccf300c833200f80c1033400c00c0c3003303cd
noncomputable def c5022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5022t⟩
theorem c5022t_closed : every (GhostNGram.checkLocal c5022M c5022S 1) c5022t.values = true := by
  decide +kernel
noncomputable def c5022 : VerifiedNonhalting4 := ⟨c5022M,
  GhostNGram.check_neverHalts c5022M c5022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5022t_closed)⟩
noncomputable def c5023M : Machine 4 := unpackMachine4 1128651277
noncomputable def c5023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc33200f80c100c00cc30043cd
noncomputable def c5023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5023t⟩
theorem c5023t_closed : every (GhostNGram.checkLocal c5023M c5023S 1) c5023t.values = true := by
  decide +kernel
noncomputable def c5023 : VerifiedNonhalting4 := ⟨c5023M,
  GhostNGram.check_neverHalts c5023M c5023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5023t_closed)⟩
noncomputable def c5024M : Machine 4 := unpackMachine4 1131851277
noncomputable def c5024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f370c103370cd03330cc00c000cc0300c1
noncomputable def c5024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cc03e30cfc330ccb3323f3403230c8f32
noncomputable def c5024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c5024tl c5024tr
noncomputable def c5024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5024t⟩
theorem c5024tl_closed : every (GhostNGram.checkLocal c5024M c5024S 1) c5024tl.values = true := by
  decide +kernel
theorem c5024tr_closed : every (GhostNGram.checkLocal c5024M c5024S 1) c5024tr.values = true := by
  decide +kernel
theorem c5024t_closed : every (GhostNGram.checkLocal c5024M c5024S 1) c5024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c5024tl c5024tr (by decide +kernel) c5024tl_closed c5024tr_closed
noncomputable def c5024 : VerifiedNonhalting4 := ⟨c5024M,
  GhostNGram.check_neverHalts c5024M c5024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5024t_closed)⟩
noncomputable def c5025M : Machine 4 := unpackMachine4 1135051277
noncomputable def c5025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333cc0320cc803e03040cd00c000c03303cd
noncomputable def c5025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5025t⟩
theorem c5025t_closed : every (GhostNGram.checkLocal c5025M c5025S 1) c5025t.values = true := by
  decide +kernel
noncomputable def c5025 : VerifiedNonhalting4 := ⟨c5025M,
  GhostNGram.check_neverHalts c5025M c5025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5025t_closed)⟩
noncomputable def c5026M : Machine 4 := unpackMachine4 1141451277
noncomputable def c5026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff303f833200f83fe0f043cc03043f000c00f003303cd
noncomputable def c5026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5026t⟩
theorem c5026t_closed : every (GhostNGram.checkLocal c5026M c5026S 1) c5026t.values = true := by
  decide +kernel
noncomputable def c5026 : VerifiedNonhalting4 := ⟨c5026M,
  GhostNGram.check_neverHalts c5026M c5026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5026t_closed)⟩
noncomputable def c5027M : Machine 4 := unpackMachine4 1144651277
noncomputable def c5027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc803e030403003303cd
noncomputable def c5027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5027t⟩
theorem c5027t_closed : every (GhostNGram.checkLocal c5027M c5027S 1) c5027t.values = true := by
  decide +kernel
noncomputable def c5027 : VerifiedNonhalting4 := ⟨c5027M,
  GhostNGram.check_neverHalts c5027M c5027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5027t_closed)⟩
noncomputable def c5028M : Machine 4 := unpackMachine4 1151051277
noncomputable def c5028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccff303cc0fe0ff8cf30cc83c10f343cc00c00cc030403e
noncomputable def c5028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5028t⟩
theorem c5028t_closed : every (GhostNGram.checkLocal c5028M c5028S 1) c5028t.values = true := by
  decide +kernel
noncomputable def c5028 : VerifiedNonhalting4 := ⟨c5028M,
  GhostNGram.check_neverHalts c5028M c5028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5028t_closed)⟩
noncomputable def c5029M : Machine 4 := unpackMachine4 4930251297
noncomputable def c5029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc00f0cc803330cc0cd0f340cc00c000c0304032
noncomputable def c5029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5029t⟩
theorem c5029t_closed : every (GhostNGram.checkLocal c5029M c5029S 1) c5029t.values = true := by
  decide +kernel
noncomputable def c5029 : VerifiedNonhalting4 := ⟨c5029M,
  GhostNGram.check_neverHalts c5029M c5029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5029t_closed)⟩
noncomputable def c5030M : Machine 4 := unpackMachine4 15170251297
noncomputable def c5030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf300fc3cd0cc803303300c100c0c3000300cd
noncomputable def c5030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5030t⟩
theorem c5030t_closed : every (GhostNGram.checkLocal c5030M c5030S 1) c5030t.values = true := by
  decide +kernel
noncomputable def c5030 : VerifiedNonhalting4 := ⟨c5030M,
  GhostNGram.check_neverHalts c5030M c5030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5030t_closed)⟩
noncomputable def c5031M : Machine 4 := unpackMachine4 17730251297
noncomputable def c5031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdc304ccd0f370cc00c300c03300c1
noncomputable def c5031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0cccf3f3ccf3230c8332ccc8033
noncomputable def c5031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5031tl c5031tr
noncomputable def c5031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5031t⟩
theorem c5031tl_closed : every (GhostNGram.checkLocal c5031M c5031S 1) c5031tl.values = true := by
  decide +kernel
theorem c5031tr_closed : every (GhostNGram.checkLocal c5031M c5031S 1) c5031tr.values = true := by
  decide +kernel
theorem c5031t_closed : every (GhostNGram.checkLocal c5031M c5031S 1) c5031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5031tl c5031tr (by decide +kernel) c5031tl_closed c5031tr_closed
noncomputable def c5031 : VerifiedNonhalting4 := ⟨c5031M,
  GhostNGram.check_neverHalts c5031M c5031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5031t_closed)⟩
noncomputable def c5032M : Machine 4 := unpackMachine4 19010251297
noncomputable def c5032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf300fc33200ccc3303040cd00c000c03303cd
noncomputable def c5032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5032t⟩
theorem c5032t_closed : every (GhostNGram.checkLocal c5032M c5032S 1) c5032t.values = true := by
  decide +kernel
noncomputable def c5032 : VerifiedNonhalting4 := ⟨c5032M,
  GhostNGram.check_neverHalts c5032M c5032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5032t_closed)⟩
noncomputable def c5033M : Machine 4 := unpackMachine4 1119051457
noncomputable def c5033tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c5033tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc304cc13f04f010ff33fc30040c1
noncomputable def c5033tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c5033tll c5033tlr
noncomputable def c5033trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x38332ccc8f320f373cd03370cd3334fcd
noncomputable def c5033trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf0330c3b30e00ccc33
noncomputable def c5033tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c5033trl c5033trr
noncomputable def c5033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c5033tl c5033tr
noncomputable def c5033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c5033t⟩
theorem c5033tll_closed : every (GhostNGram.checkLocal c5033M c5033S 1) c5033tll.values = true := by
  decide +kernel
theorem c5033tlr_closed : every (GhostNGram.checkLocal c5033M c5033S 1) c5033tlr.values = true := by
  decide +kernel
theorem c5033tl_closed : every (GhostNGram.checkLocal c5033M c5033S 1) c5033tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c5033tll c5033tlr (by decide +kernel) c5033tll_closed c5033tlr_closed
theorem c5033trl_closed : every (GhostNGram.checkLocal c5033M c5033S 1) c5033trl.values = true := by
  decide +kernel
theorem c5033trr_closed : every (GhostNGram.checkLocal c5033M c5033S 1) c5033trr.values = true := by
  decide +kernel
theorem c5033tr_closed : every (GhostNGram.checkLocal c5033M c5033S 1) c5033tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c5033trl c5033trr (by decide +kernel) c5033trl_closed c5033trr_closed
theorem c5033t_closed : every (GhostNGram.checkLocal c5033M c5033S 1) c5033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c5033tl c5033tr (by decide +kernel) c5033tl_closed c5033tr_closed
noncomputable def c5033 : VerifiedNonhalting4 := ⟨c5033M,
  GhostNGram.check_neverHalts c5033M c5033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5033t_closed)⟩
noncomputable def c5034M : Machine 4 := unpackMachine4 1151051457
noncomputable def c5034tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fcc0f333c03f30f000c3030ccc33f0
noncomputable def c5034tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc133043c1cf040c1cff0c013c070c1
noncomputable def c5034tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c5034tll c5034tlr
noncomputable def c5034trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e0ccb3323ccb3cd3c34ccd0f34fcd
noncomputable def c5034trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcf0f30cfb33e03cccf3
noncomputable def c5034tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c5034trl c5034trr
noncomputable def c5034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c5034tl c5034tr
noncomputable def c5034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c5034t⟩
theorem c5034tll_closed : every (GhostNGram.checkLocal c5034M c5034S 1) c5034tll.values = true := by
  decide +kernel
theorem c5034tlr_closed : every (GhostNGram.checkLocal c5034M c5034S 1) c5034tlr.values = true := by
  decide +kernel
theorem c5034tl_closed : every (GhostNGram.checkLocal c5034M c5034S 1) c5034tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c5034tll c5034tlr (by decide +kernel) c5034tll_closed c5034tlr_closed
theorem c5034trl_closed : every (GhostNGram.checkLocal c5034M c5034S 1) c5034trl.values = true := by
  decide +kernel
theorem c5034trr_closed : every (GhostNGram.checkLocal c5034M c5034S 1) c5034trr.values = true := by
  decide +kernel
theorem c5034tr_closed : every (GhostNGram.checkLocal c5034M c5034S 1) c5034tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c5034trl c5034trr (by decide +kernel) c5034trl_closed c5034trr_closed
theorem c5034t_closed : every (GhostNGram.checkLocal c5034M c5034S 1) c5034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c5034tl c5034tr (by decide +kernel) c5034tl_closed c5034tr_closed
noncomputable def c5034 : VerifiedNonhalting4 := ⟨c5034M,
  GhostNGram.check_neverHalts c5034M c5034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5034t_closed)⟩
noncomputable def c5035M : Machine 4 := unpackMachine4 1093451477
noncomputable def c5035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf373c13334cc103070c10f043fc03f30fc0fc0030c0c00f0c0f33fc
noncomputable def c5035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3f0cccce3f38cf30c38f3230383323f34c32cccb30e
noncomputable def c5035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c5035tl c5035tr
noncomputable def c5035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c5035t⟩
theorem c5035tl_closed : every (GhostNGram.checkLocal c5035M c5035S 1) c5035tl.values = true := by
  decide +kernel
theorem c5035tr_closed : every (GhostNGram.checkLocal c5035M c5035S 1) c5035tr.values = true := by
  decide +kernel
theorem c5035t_closed : every (GhostNGram.checkLocal c5035M c5035S 1) c5035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c5035tl c5035tr (by decide +kernel) c5035tl_closed c5035tr_closed
noncomputable def c5035 : VerifiedNonhalting4 := ⟨c5035M,
  GhostNGram.check_neverHalts c5035M c5035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5035t_closed)⟩
noncomputable def c5036M : Machine 4 := unpackMachine4 1096651477
noncomputable def c5036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03070c133370fc00c303c03f3001
noncomputable def c5036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3303bc3333cf3323f34c320cc8f32
noncomputable def c5036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c5036tl c5036tr
noncomputable def c5036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5036t⟩
theorem c5036tl_closed : every (GhostNGram.checkLocal c5036M c5036S 1) c5036tl.values = true := by
  decide +kernel
theorem c5036tr_closed : every (GhostNGram.checkLocal c5036M c5036S 1) c5036tr.values = true := by
  decide +kernel
theorem c5036t_closed : every (GhostNGram.checkLocal c5036M c5036S 1) c5036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c5036tl c5036tr (by decide +kernel) c5036tl_closed c5036tr_closed
noncomputable def c5036 : VerifiedNonhalting4 := ⟨c5036M,
  GhostNGram.check_neverHalts c5036M c5036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5036t_closed)⟩
noncomputable def c5037M : Machine 4 := unpackMachine4 1099851477
noncomputable def c5037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f370c103370cd03f30fc00c003cc0f00c1
noncomputable def c5037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccc0e30cfc330ccb3323f3703230c8f32
noncomputable def c5037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c5037tl c5037tr
noncomputable def c5037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5037t⟩
theorem c5037tl_closed : every (GhostNGram.checkLocal c5037M c5037S 1) c5037tl.values = true := by
  decide +kernel
theorem c5037tr_closed : every (GhostNGram.checkLocal c5037M c5037S 1) c5037tr.values = true := by
  decide +kernel
theorem c5037t_closed : every (GhostNGram.checkLocal c5037M c5037S 1) c5037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c5037tl c5037tr (by decide +kernel) c5037tl_closed c5037tr_closed
noncomputable def c5037 : VerifiedNonhalting4 := ⟨c5037M,
  GhostNGram.check_neverHalts c5037M c5037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5037t_closed)⟩
noncomputable def c5038M : Machine 4 := unpackMachine4 1109451477
noncomputable def c5038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03070c133340fc00c003cc0f30fc
noncomputable def c5038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3303bc3333cf3323f34c320cc8f32
noncomputable def c5038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c5038tl c5038tr
noncomputable def c5038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5038t⟩
theorem c5038tl_closed : every (GhostNGram.checkLocal c5038M c5038S 1) c5038tl.values = true := by
  decide +kernel
theorem c5038tr_closed : every (GhostNGram.checkLocal c5038M c5038S 1) c5038tr.values = true := by
  decide +kernel
theorem c5038t_closed : every (GhostNGram.checkLocal c5038M c5038S 1) c5038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c5038tl c5038tr (by decide +kernel) c5038tl_closed c5038tr_closed
noncomputable def c5038 : VerifiedNonhalting4 := ⟨c5038M,
  GhostNGram.check_neverHalts c5038M c5038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5038t_closed)⟩
noncomputable def c5039M : Machine 4 := unpackMachine4 1112651477
noncomputable def c5039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc332303800d00c00fc03043cd
noncomputable def c5039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5039t⟩
theorem c5039t_closed : every (GhostNGram.checkLocal c5039M c5039S 1) c5039t.values = true := by
  decide +kernel
noncomputable def c5039 : VerifiedNonhalting4 := ⟨c5039M,
  GhostNGram.check_neverHalts c5039M c5039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5039t_closed)⟩
noncomputable def c5040M : Machine 4 := unpackMachine4 1115851477
noncomputable def c5040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cd3f34ccd03370cd0f370fc030703c00c003c03f30c1
noncomputable def c5040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33038c33f0ccf320038332c0c8c32cccb00e
noncomputable def c5040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5040tl c5040tr
noncomputable def c5040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5040t⟩
theorem c5040tl_closed : every (GhostNGram.checkLocal c5040M c5040S 1) c5040tl.values = true := by
  decide +kernel
theorem c5040tr_closed : every (GhostNGram.checkLocal c5040M c5040S 1) c5040tr.values = true := by
  decide +kernel
theorem c5040t_closed : every (GhostNGram.checkLocal c5040M c5040S 1) c5040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5040tl c5040tr (by decide +kernel) c5040tl_closed c5040tr_closed
noncomputable def c5040 : VerifiedNonhalting4 := ⟨c5040M,
  GhostNGram.check_neverHalts c5040M c5040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5040t_closed)⟩
noncomputable def c5041M : Machine 4 := unpackMachine4 1125451477
noncomputable def c5041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03070c133340fc00c3c30c0f30fc
noncomputable def c5041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330fbc3333cf3323f34c320cc8f32
noncomputable def c5041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c5041tl c5041tr
noncomputable def c5041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5041t⟩
theorem c5041tl_closed : every (GhostNGram.checkLocal c5041M c5041S 1) c5041tl.values = true := by
  decide +kernel
theorem c5041tr_closed : every (GhostNGram.checkLocal c5041M c5041S 1) c5041tr.values = true := by
  decide +kernel
theorem c5041t_closed : every (GhostNGram.checkLocal c5041M c5041S 1) c5041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c5041tl c5041tr (by decide +kernel) c5041tl_closed c5041tr_closed
noncomputable def c5041 : VerifiedNonhalting4 := ⟨c5041M,
  GhostNGram.check_neverHalts c5041M c5041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5041t_closed)⟩
noncomputable def c5042M : Machine 4 := unpackMachine4 1128651477
noncomputable def c5042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc33230f80c100c00fcf0043cd
noncomputable def c5042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5042t⟩
theorem c5042t_closed : every (GhostNGram.checkLocal c5042M c5042S 1) c5042t.values = true := by
  decide +kernel
noncomputable def c5042 : VerifiedNonhalting4 := ⟨c5042M,
  GhostNGram.check_neverHalts c5042M c5042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5042t_closed)⟩
noncomputable def c5043M : Machine 4 := unpackMachine4 1131851477
noncomputable def c5043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f34ccdf3343cdc3f00c100c303c03f30c1
noncomputable def c5043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc3ef0cccf3ccc8f3230cbc320ccbf32
noncomputable def c5043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c5043tl c5043tr
noncomputable def c5043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5043t⟩
theorem c5043tl_closed : every (GhostNGram.checkLocal c5043M c5043S 1) c5043tl.values = true := by
  decide +kernel
theorem c5043tr_closed : every (GhostNGram.checkLocal c5043M c5043S 1) c5043tr.values = true := by
  decide +kernel
theorem c5043t_closed : every (GhostNGram.checkLocal c5043M c5043S 1) c5043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c5043tl c5043tr (by decide +kernel) c5043tl_closed c5043tr_closed
noncomputable def c5043 : VerifiedNonhalting4 := ⟨c5043M,
  GhostNGram.check_neverHalts c5043M c5043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5043t_closed)⟩
noncomputable def c5044M : Machine 4 := unpackMachine4 1135051477
noncomputable def c5044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdc304ccd0f370fc00c303c03f00c1
noncomputable def c5044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3230c8332ccc8c3e
noncomputable def c5044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5044tl c5044tr
noncomputable def c5044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5044t⟩
theorem c5044tl_closed : every (GhostNGram.checkLocal c5044M c5044S 1) c5044tl.values = true := by
  decide +kernel
theorem c5044tr_closed : every (GhostNGram.checkLocal c5044M c5044S 1) c5044tr.values = true := by
  decide +kernel
theorem c5044t_closed : every (GhostNGram.checkLocal c5044M c5044S 1) c5044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5044tl c5044tr (by decide +kernel) c5044tl_closed c5044tr_closed
noncomputable def c5044 : VerifiedNonhalting4 := ⟨c5044M,
  GhostNGram.check_neverHalts c5044M c5044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5044t_closed)⟩
noncomputable def c5045M : Machine 4 := unpackMachine4 1141451477
noncomputable def c5045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc8c3e030403003f03cd
noncomputable def c5045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5045t⟩
theorem c5045t_closed : every (GhostNGram.checkLocal c5045M c5045S 1) c5045t.values = true := by
  decide +kernel
noncomputable def c5045 : VerifiedNonhalting4 := ⟨c5045M,
  GhostNGram.check_neverHalts c5045M c5045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5045t_closed)⟩
noncomputable def c5046M : Machine 4 := unpackMachine4 1144651477
noncomputable def c5046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370c103370cd03f30fc00c003cc0f00c1
noncomputable def c5046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc3ef0cccf30ccb332cf34fcd30c8f32
noncomputable def c5046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c5046tl c5046tr
noncomputable def c5046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5046t⟩
theorem c5046tl_closed : every (GhostNGram.checkLocal c5046M c5046S 1) c5046tl.values = true := by
  decide +kernel
theorem c5046tr_closed : every (GhostNGram.checkLocal c5046M c5046S 1) c5046tr.values = true := by
  decide +kernel
theorem c5046t_closed : every (GhostNGram.checkLocal c5046M c5046S 1) c5046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c5046tl c5046tr (by decide +kernel) c5046tl_closed c5046tr_closed
noncomputable def c5046 : VerifiedNonhalting4 := ⟨c5046M,
  GhostNGram.check_neverHalts c5046M c5046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5046t_closed)⟩
noncomputable def c5047M : Machine 4 := unpackMachine4 3650251497
noncomputable def c5047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd33340c1c3040cd03f30fc00c003cc0f3001
noncomputable def c5047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3303cc33f0cccf30ccb332cf34fcd30c8f32
noncomputable def c5047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c5047tl c5047tr
noncomputable def c5047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5047t⟩
theorem c5047tl_closed : every (GhostNGram.checkLocal c5047M c5047S 1) c5047tl.values = true := by
  decide +kernel
theorem c5047tr_closed : every (GhostNGram.checkLocal c5047M c5047S 1) c5047tr.values = true := by
  decide +kernel
theorem c5047t_closed : every (GhostNGram.checkLocal c5047M c5047S 1) c5047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c5047tl c5047tr (by decide +kernel) c5047tl_closed c5047tr_closed
noncomputable def c5047 : VerifiedNonhalting4 := ⟨c5047M,
  GhostNGram.check_neverHalts c5047M c5047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5047t_closed)⟩
noncomputable def c5048M : Machine 4 := unpackMachine4 4930251497
noncomputable def c5048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc3040cdc3370fc00c003c03f00c1
noncomputable def c5048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30cccf3f3cf3323f370320cc8f32
noncomputable def c5048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c5048tl c5048tr
noncomputable def c5048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5048t⟩
theorem c5048tl_closed : every (GhostNGram.checkLocal c5048M c5048S 1) c5048tl.values = true := by
  decide +kernel
theorem c5048tr_closed : every (GhostNGram.checkLocal c5048M c5048S 1) c5048tr.values = true := by
  decide +kernel
theorem c5048t_closed : every (GhostNGram.checkLocal c5048M c5048S 1) c5048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c5048tl c5048tr (by decide +kernel) c5048tl_closed c5048tr_closed
noncomputable def c5048 : VerifiedNonhalting4 := ⟨c5048M,
  GhostNGram.check_neverHalts c5048M c5048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5048t_closed)⟩
noncomputable def c5049M : Machine 4 := unpackMachine4 17730251497
noncomputable def c5049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343cd03370cd33370fc030703c00c003c03f30c1
noncomputable def c5049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ccc3f30cfc3333cf3323ccbc323f37fcd0ccbf32
noncomputable def c5049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c5049tl c5049tr
noncomputable def c5049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5049t⟩
theorem c5049tl_closed : every (GhostNGram.checkLocal c5049M c5049S 1) c5049tl.values = true := by
  decide +kernel
theorem c5049tr_closed : every (GhostNGram.checkLocal c5049M c5049S 1) c5049tr.values = true := by
  decide +kernel
theorem c5049t_closed : every (GhostNGram.checkLocal c5049M c5049S 1) c5049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c5049tl c5049tr (by decide +kernel) c5049tl_closed c5049tr_closed
noncomputable def c5049 : VerifiedNonhalting4 := ⟨c5049M,
  GhostNGram.check_neverHalts c5049M c5049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5049t_closed)⟩
noncomputable def c5050M : Machine 4 := unpackMachine4 3650251577
noncomputable def c5050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcd0cc83cdcf34fcd03070c100c00fcc3f300d
noncomputable def c5050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccf3f3ccccfcfc8ff23ccbf320fcbff2
noncomputable def c5050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c5050tl c5050tr
noncomputable def c5050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5050t⟩
theorem c5050tl_closed : every (GhostNGram.checkLocal c5050M c5050S 1) c5050tl.values = true := by
  decide +kernel
theorem c5050tr_closed : every (GhostNGram.checkLocal c5050M c5050S 1) c5050tr.values = true := by
  decide +kernel
theorem c5050t_closed : every (GhostNGram.checkLocal c5050M c5050S 1) c5050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c5050tl c5050tr (by decide +kernel) c5050tl_closed c5050tr_closed
noncomputable def c5050 : VerifiedNonhalting4 := ⟨c5050M,
  GhostNGram.check_neverHalts c5050M c5050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5050t_closed)⟩
noncomputable def c5051M : Machine 4 := unpackMachine4 6210251577
noncomputable def c5051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccb3cd3f37fcd03070c100c00fcc3f03cd
noncomputable def c5051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccf3f3cf00f3fcbff2fcc83f2cfc8033
noncomputable def c5051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c5051tl c5051tr
noncomputable def c5051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5051t⟩
theorem c5051tl_closed : every (GhostNGram.checkLocal c5051M c5051S 1) c5051tl.values = true := by
  decide +kernel
theorem c5051tr_closed : every (GhostNGram.checkLocal c5051M c5051S 1) c5051tr.values = true := by
  decide +kernel
theorem c5051t_closed : every (GhostNGram.checkLocal c5051M c5051S 1) c5051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c5051tl c5051tr (by decide +kernel) c5051tl_closed c5051tr_closed
noncomputable def c5051 : VerifiedNonhalting4 := ⟨c5051M,
  GhostNGram.check_neverHalts c5051M c5051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5051t_closed)⟩
noncomputable def c5052M : Machine 4 := unpackMachine4 1093467257
noncomputable def c5052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccf30cc800e03380cd0f3400100c000c0304032
noncomputable def c5052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5052t⟩
theorem c5052t_closed : every (GhostNGram.checkLocal c5052M c5052S 1) c5052t.values = true := by
  decide +kernel
noncomputable def c5052 : VerifiedNonhalting4 := ⟨c5052M,
  GhostNGram.check_neverHalts c5052M c5052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5052t_closed)⟩
noncomputable def c5053M : Machine 4 := unpackMachine4 1093467277
noncomputable def c5053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333cc33200380ce03343cd00c000c0304032
noncomputable def c5053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5053t⟩
theorem c5053t_closed : every (GhostNGram.checkLocal c5053M c5053S 1) c5053t.values = true := by
  decide +kernel
noncomputable def c5053 : VerifiedNonhalting4 := ⟨c5053M,
  GhostNGram.check_neverHalts c5053M c5053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5053t_closed)⟩
noncomputable def c5054M : Machine 4 := unpackMachine4 1093467297
noncomputable def c5054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0ce00cc3cd00c000c0304332
noncomputable def c5054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5054t⟩
theorem c5054t_closed : every (GhostNGram.checkLocal c5054M c5054S 1) c5054t.values = true := by
  decide +kernel
noncomputable def c5054 : VerifiedNonhalting4 := ⟨c5054M,
  GhostNGram.check_neverHalts c5054M c5054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5054t_closed)⟩
noncomputable def c5055M : Machine 4 := unpackMachine4 1093467457
noncomputable def c5055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cc800e03380c100c003c30043cd
noncomputable def c5055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5055t⟩
theorem c5055t_closed : every (GhostNGram.checkLocal c5055M c5055S 1) c5055t.values = true := by
  decide +kernel
noncomputable def c5055 : VerifiedNonhalting4 := ⟨c5055M,
  GhostNGram.check_neverHalts c5055M c5055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5055t_closed)⟩
noncomputable def c5056M : Machine 4 := unpackMachine4 1093467477
noncomputable def c5056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320f373cd3f370c100c003c0304ccd
noncomputable def c5056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cc0ceccc8f32c03b0ce
noncomputable def c5056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5056tl c5056tr
noncomputable def c5056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5056t⟩
theorem c5056tl_closed : every (GhostNGram.checkLocal c5056M c5056S 1) c5056tl.values = true := by
  decide +kernel
theorem c5056tr_closed : every (GhostNGram.checkLocal c5056M c5056S 1) c5056tr.values = true := by
  decide +kernel
theorem c5056t_closed : every (GhostNGram.checkLocal c5056M c5056S 1) c5056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5056tl c5056tr (by decide +kernel) c5056tl_closed c5056tr_closed
noncomputable def c5056 : VerifiedNonhalting4 := ⟨c5056M,
  GhostNGram.check_neverHalts c5056M c5056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5056t_closed)⟩
noncomputable def c5057M : Machine 4 := unpackMachine4 1093467497
noncomputable def c5057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc00e0338c3303343cd00c003c0304332
noncomputable def c5057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5057t⟩
theorem c5057t_closed : every (GhostNGram.checkLocal c5057M c5057S 1) c5057t.values = true := by
  decide +kernel
noncomputable def c5057 : VerifiedNonhalting4 := ⟨c5057M,
  GhostNGram.check_neverHalts c5057M c5057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5057t_closed)⟩
noncomputable def c5058M : Machine 4 := unpackMachine4 1096667217
noncomputable def c5058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccf30cc800e03380cd0f340c100c00010034032
noncomputable def c5058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5058t⟩
theorem c5058t_closed : every (GhostNGram.checkLocal c5058M c5058S 1) c5058t.values = true := by
  decide +kernel
noncomputable def c5058 : VerifiedNonhalting4 := ⟨c5058M,
  GhostNGram.check_neverHalts c5058M c5058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5058t_closed)⟩
noncomputable def c5059M : Machine 4 := unpackMachine4 1099867217
noncomputable def c5059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc00e0338c330f3403200c00c10334332
noncomputable def c5059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5059t⟩
theorem c5059t_closed : every (GhostNGram.checkLocal c5059M c5059S 1) c5059t.values = true := by
  decide +kernel
noncomputable def c5059 : VerifiedNonhalting4 := ⟨c5059M,
  GhostNGram.check_neverHalts c5059M c5059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5059t_closed)⟩
noncomputable def c5060M : Machine 4 := unpackMachine4 2383067217
noncomputable def c5060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0338cf30f340300304332
noncomputable def c5060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5060t⟩
theorem c5060t_closed : every (GhostNGram.checkLocal c5060M c5060S 1) c5060t.values = true := by
  decide +kernel
noncomputable def c5060 : VerifiedNonhalting4 := ⟨c5060M,
  GhostNGram.check_neverHalts c5060M c5060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5060t_closed)⟩
noncomputable def c5061M : Machine 4 := unpackMachine4 15183067217
noncomputable def c5061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf300fc00e033803303343cd00c0c300304332
noncomputable def c5061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5061t⟩
theorem c5061t_closed : every (GhostNGram.checkLocal c5061M c5061S 1) c5061t.values = true := by
  decide +kernel
noncomputable def c5061 : VerifiedNonhalting4 := ⟨c5061M,
  GhostNGram.check_neverHalts c5061M c5061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5061t_closed)⟩
noncomputable def c5062M : Machine 4 := unpackMachine4 1125467257
noncomputable def c5062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf340cdc334ccdc0040c100c0c3030330c1
noncomputable def c5062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cc0fec3fbc333cc803e30c8332cccb03e
noncomputable def c5062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5062tl c5062tr
noncomputable def c5062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5062t⟩
theorem c5062tl_closed : every (GhostNGram.checkLocal c5062M c5062S 1) c5062tl.values = true := by
  decide +kernel
theorem c5062tr_closed : every (GhostNGram.checkLocal c5062M c5062S 1) c5062tr.values = true := by
  decide +kernel
theorem c5062t_closed : every (GhostNGram.checkLocal c5062M c5062S 1) c5062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5062tl c5062tr (by decide +kernel) c5062tl_closed c5062tr_closed
noncomputable def c5062 : VerifiedNonhalting4 := ⟨c5062M,
  GhostNGram.check_neverHalts c5062M c5062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5062t_closed)⟩
noncomputable def c5063M : Machine 4 := unpackMachine4 1125467277
noncomputable def c5063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f370cd0f373cd03070c100c0c3030300cd
noncomputable def c5063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c3f8c3333cc03e0ccb3323cc80fe
noncomputable def c5063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c5063tl c5063tr
noncomputable def c5063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5063t⟩
theorem c5063tl_closed : every (GhostNGram.checkLocal c5063M c5063S 1) c5063tl.values = true := by
  decide +kernel
theorem c5063tr_closed : every (GhostNGram.checkLocal c5063M c5063S 1) c5063tr.values = true := by
  decide +kernel
theorem c5063t_closed : every (GhostNGram.checkLocal c5063M c5063S 1) c5063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c5063tl c5063tr (by decide +kernel) c5063tl_closed c5063tr_closed
noncomputable def c5063 : VerifiedNonhalting4 := ⟨c5063M,
  GhostNGram.check_neverHalts c5063M c5063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5063t_closed)⟩
noncomputable def c5064M : Machine 4 := unpackMachine4 1125467297
noncomputable def c5064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303333cc3320cf80fe0304cc100c0cf030303cd
noncomputable def c5064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5064t⟩
theorem c5064t_closed : every (GhostNGram.checkLocal c5064M c5064S 1) c5064t.values = true := by
  decide +kernel
noncomputable def c5064 : VerifiedNonhalting4 := ⟨c5064M,
  GhostNGram.check_neverHalts c5064M c5064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5064t_closed)⟩
noncomputable def c5065M : Machine 4 := unpackMachine4 1125467357
noncomputable def c5065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3333cc03e00c833203f800d0334c0c00c0c3003043cd
noncomputable def c5065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5065t⟩
theorem c5065t_closed : every (GhostNGram.checkLocal c5065M c5065S 1) c5065t.values = true := by
  decide +kernel
noncomputable def c5065 : VerifiedNonhalting4 := ⟨c5065M,
  GhostNGram.check_neverHalts c5065M c5065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5065t_closed)⟩
noncomputable def c5066M : Machine 4 := unpackMachine4 1125467457
noncomputable def c5066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f370c103370cd30f3c0100c0c30f0c00c1
noncomputable def c5066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccc3e03fb0fe3cc803e3f34332cccb03e
noncomputable def c5066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c5066tl c5066tr
noncomputable def c5066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5066t⟩
theorem c5066tl_closed : every (GhostNGram.checkLocal c5066M c5066S 1) c5066tl.values = true := by
  decide +kernel
theorem c5066tr_closed : every (GhostNGram.checkLocal c5066M c5066S 1) c5066tr.values = true := by
  decide +kernel
theorem c5066t_closed : every (GhostNGram.checkLocal c5066M c5066S 1) c5066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c5066tl c5066tr (by decide +kernel) c5066tl_closed c5066tr_closed
noncomputable def c5066 : VerifiedNonhalting4 := ⟨c5066M,
  GhostNGram.check_neverHalts c5066M c5066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5066t_closed)⟩
noncomputable def c5067M : Machine 4 := unpackMachine4 1125467477
noncomputable def c5067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34fcd3337ccd0f370c10334c3c00c0c3003070cd
noncomputable def c5067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf303fb0fef0cff3200fb332f0c83323ccb03e
noncomputable def c5067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c5067tl c5067tr
noncomputable def c5067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5067t⟩
theorem c5067tl_closed : every (GhostNGram.checkLocal c5067M c5067S 1) c5067tl.values = true := by
  decide +kernel
theorem c5067tr_closed : every (GhostNGram.checkLocal c5067M c5067S 1) c5067tr.values = true := by
  decide +kernel
theorem c5067t_closed : every (GhostNGram.checkLocal c5067M c5067S 1) c5067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c5067tl c5067tr (by decide +kernel) c5067tl_closed c5067tr_closed
noncomputable def c5067 : VerifiedNonhalting4 := ⟨c5067M,
  GhostNGram.check_neverHalts c5067M c5067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5067t_closed)⟩
noncomputable def c5068M : Machine 4 := unpackMachine4 1125467497
noncomputable def c5068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf370cd33343cd03070c100c0c3030f00cd
noncomputable def c5068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf0fef0cccf300fb03e0ccb3323cc80fe
noncomputable def c5068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5068tl c5068tr
noncomputable def c5068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5068t⟩
theorem c5068tl_closed : every (GhostNGram.checkLocal c5068M c5068S 1) c5068tl.values = true := by
  decide +kernel
theorem c5068tr_closed : every (GhostNGram.checkLocal c5068M c5068S 1) c5068tr.values = true := by
  decide +kernel
theorem c5068t_closed : every (GhostNGram.checkLocal c5068M c5068S 1) c5068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5068tl c5068tr (by decide +kernel) c5068tl_closed c5068tr_closed
noncomputable def c5068 : VerifiedNonhalting4 := ⟨c5068M,
  GhostNGram.check_neverHalts c5068M c5068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5068t_closed)⟩
noncomputable def c5069M : Machine 4 := unpackMachine4 1128667217
noncomputable def c5069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f370cd0f373cdc304c0d00c0c0103040cd
noncomputable def c5069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf0fe30cccf300fb03e0ccb3323cc80fe
noncomputable def c5069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c5069tl c5069tr
noncomputable def c5069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5069t⟩
theorem c5069tl_closed : every (GhostNGram.checkLocal c5069M c5069S 1) c5069tl.values = true := by
  decide +kernel
theorem c5069tr_closed : every (GhostNGram.checkLocal c5069M c5069S 1) c5069tr.values = true := by
  decide +kernel
theorem c5069t_closed : every (GhostNGram.checkLocal c5069M c5069S 1) c5069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c5069tl c5069tr (by decide +kernel) c5069tl_closed c5069tr_closed
noncomputable def c5069 : VerifiedNonhalting4 := ⟨c5069M,
  GhostNGram.check_neverHalts c5069M c5069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5069t_closed)⟩
noncomputable def c5070M : Machine 4 := unpackMachine4 1131867217
noncomputable def c5070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cb3cd3f37fcd3337ccd00c00c1c3043cd
noncomputable def c5070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf0fef0cccf3c0f8c3eccc8f32fcc80fe
noncomputable def c5070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5070tl c5070tr
noncomputable def c5070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5070t⟩
theorem c5070tl_closed : every (GhostNGram.checkLocal c5070M c5070S 1) c5070tl.values = true := by
  decide +kernel
theorem c5070tr_closed : every (GhostNGram.checkLocal c5070M c5070S 1) c5070tr.values = true := by
  decide +kernel
theorem c5070t_closed : every (GhostNGram.checkLocal c5070M c5070S 1) c5070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5070tl c5070tr (by decide +kernel) c5070tl_closed c5070tr_closed
noncomputable def c5070 : VerifiedNonhalting4 := ⟨c5070M,
  GhostNGram.check_neverHalts c5070M c5070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5070t_closed)⟩
noncomputable def c5071M : Machine 4 := unpackMachine4 2415067217
noncomputable def c5071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c33e03f8cf333043cd00c30300304332
noncomputable def c5071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5071t⟩
theorem c5071t_closed : every (GhostNGram.checkLocal c5071M c5071S 1) c5071t.values = true := by
  decide +kernel
noncomputable def c5071 : VerifiedNonhalting4 := ⟨c5071M,
  GhostNGram.check_neverHalts c5071M c5071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5071t_closed)⟩
noncomputable def c5072M : Machine 4 := unpackMachine4 15215067217
noncomputable def c5072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccd0f373cdc3040cd00c3c3003070cd
noncomputable def c5072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc3333cfcf3c0f80feccc8f3200fb0fe
noncomputable def c5072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5072tl c5072tr
noncomputable def c5072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5072t⟩
theorem c5072tl_closed : every (GhostNGram.checkLocal c5072M c5072S 1) c5072tl.values = true := by
  decide +kernel
theorem c5072tr_closed : every (GhostNGram.checkLocal c5072M c5072S 1) c5072tr.values = true := by
  decide +kernel
theorem c5072t_closed : every (GhostNGram.checkLocal c5072M c5072S 1) c5072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5072tl c5072tr (by decide +kernel) c5072tl_closed c5072tr_closed
noncomputable def c5072 : VerifiedNonhalting4 := ⟨c5072M,
  GhostNGram.check_neverHalts c5072M c5072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5072t_closed)⟩
noncomputable def c5073M : Machine 4 := unpackMachine4 2370275277
noncomputable def c5073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c33230cccf303343cd00c000c0304032
noncomputable def c5073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5073t⟩
theorem c5073t_closed : every (GhostNGram.checkLocal c5073M c5073S 1) c5073t.values = true := by
  decide +kernel
noncomputable def c5073 : VerifiedNonhalting4 := ⟨c5073M,
  GhostNGram.check_neverHalts c5073M c5073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5073t_closed)⟩
noncomputable def c5074M : Machine 4 := unpackMachine4 2370275437
noncomputable def c5074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c33233cc00f03040cd00c0c3000f03cd
noncomputable def c5074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5074t⟩
theorem c5074t_closed : every (GhostNGram.checkLocal c5074M c5074S 1) c5074t.values = true := by
  decide +kernel
noncomputable def c5074 : VerifiedNonhalting4 := ⟨c5074M,
  GhostNGram.check_neverHalts c5074M c5074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5074t_closed)⟩
noncomputable def c5075M : Machine 4 := unpackMachine4 2370275477
noncomputable def c5075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320f373cd3f370c100c003c0304ccd
noncomputable def c5075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00f033ccf3ccc8f32f0cfcf3
noncomputable def c5075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5075tl c5075tr
noncomputable def c5075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5075t⟩
theorem c5075tl_closed : every (GhostNGram.checkLocal c5075M c5075S 1) c5075tl.values = true := by
  decide +kernel
theorem c5075tr_closed : every (GhostNGram.checkLocal c5075M c5075S 1) c5075tr.values = true := by
  decide +kernel
theorem c5075t_closed : every (GhostNGram.checkLocal c5075M c5075S 1) c5075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5075tl c5075tr (by decide +kernel) c5075tl_closed c5075tr_closed
noncomputable def c5075 : VerifiedNonhalting4 := ⟨c5075M,
  GhostNGram.check_neverHalts c5075M c5075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5075t_closed)⟩
noncomputable def c5076M : Machine 4 := unpackMachine4 2370275497
noncomputable def c5076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3333cc00f03343cd00c003c0304332
noncomputable def c5076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5076t⟩
theorem c5076t_closed : every (GhostNGram.checkLocal c5076M c5076S 1) c5076t.values = true := by
  decide +kernel
noncomputable def c5076 : VerifiedNonhalting4 := ⟨c5076M,
  GhostNGram.check_neverHalts c5076M c5076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5076t_closed)⟩
noncomputable def c5077M : Machine 4 := unpackMachine4 4933475217
noncomputable def c5077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0038cf30f340300304332
noncomputable def c5077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5077t⟩
theorem c5077t_closed : every (GhostNGram.checkLocal c5077M c5077S 1) c5077t.values = true := by
  decide +kernel
noncomputable def c5077 : VerifiedNonhalting4 := ⟨c5077M,
  GhostNGram.check_neverHalts c5077M c5077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5077t_closed)⟩
noncomputable def c5078M : Machine 4 := unpackMachine4 4949475217
noncomputable def c5078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0038cf30f340300304332
noncomputable def c5078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5078t⟩
theorem c5078t_closed : every (GhostNGram.checkLocal c5078M c5078S 1) c5078t.values = true := by
  decide +kernel
noncomputable def c5078 : VerifiedNonhalting4 := ⟨c5078M,
  GhostNGram.check_neverHalts c5078M c5078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5078t_closed)⟩
noncomputable def c5079M : Machine 4 := unpackMachine4 4965475217
noncomputable def c5079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00f8c3333cc3cd00c80c100c0c300334332
noncomputable def c5079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5079t⟩
theorem c5079t_closed : every (GhostNGram.checkLocal c5079M c5079S 1) c5079t.values = true := by
  decide +kernel
noncomputable def c5079 : VerifiedNonhalting4 := ⟨c5079M,
  GhostNGram.check_neverHalts c5079M c5079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5079t_closed)⟩
noncomputable def c5080M : Machine 4 := unpackMachine4 4981475217
noncomputable def c5080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33cc0fe0ff8ff30cc83c10f343f000c00f0030403e
noncomputable def c5080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c5080t⟩
theorem c5080t_closed : every (GhostNGram.checkLocal c5080M c5080S 1) c5080t.values = true := by
  decide +kernel
noncomputable def c5080 : VerifiedNonhalting4 := ⟨c5080M,
  GhostNGram.check_neverHalts c5080M c5080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5080t_closed)⟩
noncomputable def c5081M : Machine 4 := unpackMachine4 15170275257
noncomputable def c5081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf340cdc334ccdc0040c100c0c3030330c1
noncomputable def c5081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffcf300ff03f3ccbc3330c8332ccc8cf3
noncomputable def c5081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5081tl c5081tr
noncomputable def c5081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5081t⟩
theorem c5081tl_closed : every (GhostNGram.checkLocal c5081M c5081S 1) c5081tl.values = true := by
  decide +kernel
theorem c5081tr_closed : every (GhostNGram.checkLocal c5081M c5081S 1) c5081tr.values = true := by
  decide +kernel
theorem c5081t_closed : every (GhostNGram.checkLocal c5081M c5081S 1) c5081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5081tl c5081tr (by decide +kernel) c5081tl_closed c5081tr_closed
noncomputable def c5081 : VerifiedNonhalting4 := ⟨c5081M,
  GhostNGram.check_neverHalts c5081M c5081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5081t_closed)⟩
noncomputable def c5082M : Machine 4 := unpackMachine4 15170275277
noncomputable def c5082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f370cd0f373cd03070c100c0c3030300cd
noncomputable def c5082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff3cc03f03fcc330ccb3323cc8cf3
noncomputable def c5082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c5082tl c5082tr
noncomputable def c5082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5082t⟩
theorem c5082tl_closed : every (GhostNGram.checkLocal c5082M c5082S 1) c5082tl.values = true := by
  decide +kernel
theorem c5082tr_closed : every (GhostNGram.checkLocal c5082M c5082S 1) c5082tr.values = true := by
  decide +kernel
theorem c5082t_closed : every (GhostNGram.checkLocal c5082M c5082S 1) c5082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c5082tl c5082tr (by decide +kernel) c5082tl_closed c5082tr_closed
noncomputable def c5082 : VerifiedNonhalting4 := ⟨c5082M,
  GhostNGram.check_neverHalts c5082M c5082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5082t_closed)⟩
noncomputable def c5083M : Machine 4 := unpackMachine4 15170275477
noncomputable def c5083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34fcd3337ccd0f370c10334c3c00c0c3003070cd
noncomputable def c5083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff3cc03fc0fff32f0cf332f0c83323cc8cf3
noncomputable def c5083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c5083tl c5083tr
noncomputable def c5083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5083t⟩
theorem c5083tl_closed : every (GhostNGram.checkLocal c5083M c5083S 1) c5083tl.values = true := by
  decide +kernel
theorem c5083tr_closed : every (GhostNGram.checkLocal c5083M c5083S 1) c5083tr.values = true := by
  decide +kernel
theorem c5083t_closed : every (GhostNGram.checkLocal c5083M c5083S 1) c5083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c5083tl c5083tr (by decide +kernel) c5083tl_closed c5083tr_closed
noncomputable def c5083 : VerifiedNonhalting4 := ⟨c5083M,
  GhostNGram.check_neverHalts c5083M c5083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5083t_closed)⟩
noncomputable def c5084M : Machine 4 := unpackMachine4 16469475217
noncomputable def c5084tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30370c13304fc13004f0100c303030c00c1
noncomputable def c5084tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf323f34332ccc83cd03370cd33373cd
noncomputable def c5084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c5084tll c5084tlr
noncomputable def c5084trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c3cccf3f3cf033c03830ecc3b333
noncomputable def c5084trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc33fffcc03fc0ff33f
noncomputable def c5084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c5084trl c5084trr
noncomputable def c5084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c5084tl c5084tr
noncomputable def c5084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c5084t⟩
theorem c5084tll_closed : every (GhostNGram.checkLocal c5084M c5084S 1) c5084tll.values = true := by
  decide +kernel
theorem c5084tlr_closed : every (GhostNGram.checkLocal c5084M c5084S 1) c5084tlr.values = true := by
  decide +kernel
theorem c5084tl_closed : every (GhostNGram.checkLocal c5084M c5084S 1) c5084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c5084tll c5084tlr (by decide +kernel) c5084tll_closed c5084tlr_closed
theorem c5084trl_closed : every (GhostNGram.checkLocal c5084M c5084S 1) c5084trl.values = true := by
  decide +kernel
theorem c5084trr_closed : every (GhostNGram.checkLocal c5084M c5084S 1) c5084trr.values = true := by
  decide +kernel
theorem c5084tr_closed : every (GhostNGram.checkLocal c5084M c5084S 1) c5084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c5084trl c5084trr (by decide +kernel) c5084trl_closed c5084trr_closed
theorem c5084t_closed : every (GhostNGram.checkLocal c5084M c5084S 1) c5084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c5084tl c5084tr (by decide +kernel) c5084tl_closed c5084tr_closed
noncomputable def c5084 : VerifiedNonhalting4 := ⟨c5084M,
  GhostNGram.check_neverHalts c5084M c5084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5084t_closed)⟩
noncomputable def c5085M : Machine 4 := unpackMachine4 16501475217
noncomputable def c5085tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c040c1c304cf000c00f0c3c0c01
noncomputable def c5085tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320f373cd3f34f0dcf04fc13034ccd
noncomputable def c5085tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c5085tll c5085tlr
noncomputable def c5085trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0cf333c3cc33e3cc803ec0fb33e
noncomputable def c5085trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff03fcfccff3ffcf33f
noncomputable def c5085tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c5085trl c5085trr
noncomputable def c5085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c5085tl c5085tr
noncomputable def c5085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c5085t⟩
theorem c5085tll_closed : every (GhostNGram.checkLocal c5085M c5085S 1) c5085tll.values = true := by
  decide +kernel
theorem c5085tlr_closed : every (GhostNGram.checkLocal c5085M c5085S 1) c5085tlr.values = true := by
  decide +kernel
theorem c5085tl_closed : every (GhostNGram.checkLocal c5085M c5085S 1) c5085tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c5085tll c5085tlr (by decide +kernel) c5085tll_closed c5085tlr_closed
theorem c5085trl_closed : every (GhostNGram.checkLocal c5085M c5085S 1) c5085trl.values = true := by
  decide +kernel
theorem c5085trr_closed : every (GhostNGram.checkLocal c5085M c5085S 1) c5085trr.values = true := by
  decide +kernel
theorem c5085tr_closed : every (GhostNGram.checkLocal c5085M c5085S 1) c5085tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c5085trl c5085trr (by decide +kernel) c5085trl_closed c5085trr_closed
theorem c5085t_closed : every (GhostNGram.checkLocal c5085M c5085S 1) c5085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c5085tl c5085tr (by decide +kernel) c5085tl_closed c5085tr_closed
noncomputable def c5085 : VerifiedNonhalting4 := ⟨c5085M,
  GhostNGram.check_neverHalts c5085M c5085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5085t_closed)⟩
noncomputable def c5086M : Machine 4 := unpackMachine4 17765475217
noncomputable def c5086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320f373cd3f370c100c3c300304ccd
noncomputable def c5086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff3cf03f03ffc33ccc8f3230f8cf3
noncomputable def c5086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5086tl c5086tr
noncomputable def c5086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5086t⟩
theorem c5086tl_closed : every (GhostNGram.checkLocal c5086M c5086S 1) c5086tl.values = true := by
  decide +kernel
theorem c5086tr_closed : every (GhostNGram.checkLocal c5086M c5086S 1) c5086tr.values = true := by
  decide +kernel
theorem c5086t_closed : every (GhostNGram.checkLocal c5086M c5086S 1) c5086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5086tl c5086tr (by decide +kernel) c5086tl_closed c5086tr_closed
noncomputable def c5086 : VerifiedNonhalting4 := ⟨c5086M,
  GhostNGram.check_neverHalts c5086M c5086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5086t_closed)⟩
noncomputable def c5087M : Machine 4 := unpackMachine4 1090331237
noncomputable def c5087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cff3233cf332fff43323ccb3fdc3043fdf330030c030ccc0304ffd
noncomputable def c5087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5087t⟩
theorem c5087t_closed : every (GhostNGram.checkLocal c5087M c5087S 1) c5087t.values = true := by
  decide +kernel
noncomputable def c5087 : VerifiedNonhalting4 := ⟨c5087M,
  GhostNGram.check_neverHalts c5087M c5087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5087t_closed)⟩
noncomputable def c5088M : Machine 4 := unpackMachine4 1093531277
noncomputable def c5088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf00e33ccf320ccb332fcc8ffd0ff73fd03040303333cccc307ffd
noncomputable def c5088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5088t⟩
theorem c5088t_closed : every (GhostNGram.checkLocal c5088M c5088S 1) c5088t.values = true := by
  decide +kernel
noncomputable def c5088 : VerifiedNonhalting4 := ⟨c5088M,
  GhostNGram.check_neverHalts c5088M c5088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5088t_closed)⟩
noncomputable def c5089M : Machine 4 := unpackMachine4 1096731277
noncomputable def c5089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70c103f70fdf33000100c0c0c33300c1
noncomputable def c5089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cff32c038c330ccb332fff4032c0c8f32
noncomputable def c5089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5089tl c5089tr
noncomputable def c5089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5089t⟩
theorem c5089tl_closed : every (GhostNGram.checkLocal c5089M c5089S 1) c5089tl.values = true := by
  decide +kernel
theorem c5089tr_closed : every (GhostNGram.checkLocal c5089M c5089S 1) c5089tr.values = true := by
  decide +kernel
theorem c5089t_closed : every (GhostNGram.checkLocal c5089M c5089S 1) c5089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5089tl c5089tr (by decide +kernel) c5089tl_closed c5089tr_closed
noncomputable def c5089 : VerifiedNonhalting4 := ⟨c5089M,
  GhostNGram.check_neverHalts c5089M c5089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5089t_closed)⟩
noncomputable def c5090M : Machine 4 := unpackMachine4 1099931277
noncomputable def c5090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3300c100c0c0c33330c1
noncomputable def c5090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf00e30cccf3ccc8f3200cb0320ccbf32
noncomputable def c5090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5090tl c5090tr
noncomputable def c5090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5090t⟩
theorem c5090tl_closed : every (GhostNGram.checkLocal c5090M c5090S 1) c5090tl.values = true := by
  decide +kernel
theorem c5090tr_closed : every (GhostNGram.checkLocal c5090M c5090S 1) c5090tr.values = true := by
  decide +kernel
theorem c5090t_closed : every (GhostNGram.checkLocal c5090M c5090S 1) c5090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5090tl c5090tr (by decide +kernel) c5090tl_closed c5090tr_closed
noncomputable def c5090 : VerifiedNonhalting4 := ⟨c5090M,
  GhostNGram.check_neverHalts c5090M c5090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5090t_closed)⟩
noncomputable def c5091M : Machine 4 := unpackMachine4 1103131277
noncomputable def c5091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff40c100c0cccf3330c1
noncomputable def c5091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc03333cff320ccb3323ccb00e
noncomputable def c5091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5091tl c5091tr
noncomputable def c5091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5091t⟩
theorem c5091tl_closed : every (GhostNGram.checkLocal c5091M c5091S 1) c5091tl.values = true := by
  decide +kernel
theorem c5091tr_closed : every (GhostNGram.checkLocal c5091M c5091S 1) c5091tr.values = true := by
  decide +kernel
theorem c5091t_closed : every (GhostNGram.checkLocal c5091M c5091S 1) c5091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5091tl c5091tr (by decide +kernel) c5091tl_closed c5091tr_closed
noncomputable def c5091 : VerifiedNonhalting4 := ⟨c5091M,
  GhostNGram.check_neverHalts c5091M c5091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5091t_closed)⟩
noncomputable def c5092M : Machine 4 := unpackMachine4 1109531277
noncomputable def c5092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd03070c1c3f7c0c3333c3000c0c303033ccc
noncomputable def c5092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fccb00e30cc332cccbffdcff4ffdc0c8f32
noncomputable def c5092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5092tl c5092tr
noncomputable def c5092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5092t⟩
theorem c5092tl_closed : every (GhostNGram.checkLocal c5092M c5092S 1) c5092tl.values = true := by
  decide +kernel
theorem c5092tr_closed : every (GhostNGram.checkLocal c5092M c5092S 1) c5092tr.values = true := by
  decide +kernel
theorem c5092t_closed : every (GhostNGram.checkLocal c5092M c5092S 1) c5092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5092tl c5092tr (by decide +kernel) c5092tl_closed c5092tr_closed
noncomputable def c5092 : VerifiedNonhalting4 := ⟨c5092M,
  GhostNGram.check_neverHalts c5092M c5092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5092t_closed)⟩
noncomputable def c5093M : Machine 4 := unpackMachine4 1112731277
noncomputable def c5093tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3007ccc00070013033c0c00c0c30f0c0ccc
noncomputable def c5093tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0f40fdc3f703d03070c100f4c3d
noncomputable def c5093tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c5093tll c5093tlr
noncomputable def c5093trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8c32f0c8332fff40320ff73fd3ff7032
noncomputable def c5093trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccc0efcc800ec03bc0e
noncomputable def c5093tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c5093trl c5093trr
noncomputable def c5093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5093tl c5093tr
noncomputable def c5093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5093t⟩
theorem c5093tll_closed : every (GhostNGram.checkLocal c5093M c5093S 1) c5093tll.values = true := by
  decide +kernel
theorem c5093tlr_closed : every (GhostNGram.checkLocal c5093M c5093S 1) c5093tlr.values = true := by
  decide +kernel
theorem c5093tl_closed : every (GhostNGram.checkLocal c5093M c5093S 1) c5093tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c5093tll c5093tlr (by decide +kernel) c5093tll_closed c5093tlr_closed
theorem c5093trl_closed : every (GhostNGram.checkLocal c5093M c5093S 1) c5093trl.values = true := by
  decide +kernel
theorem c5093trr_closed : every (GhostNGram.checkLocal c5093M c5093S 1) c5093trr.values = true := by
  decide +kernel
theorem c5093tr_closed : every (GhostNGram.checkLocal c5093M c5093S 1) c5093tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c5093trl c5093trr (by decide +kernel) c5093trl_closed c5093trr_closed
theorem c5093t_closed : every (GhostNGram.checkLocal c5093M c5093S 1) c5093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5093tl c5093tr (by decide +kernel) c5093tl_closed c5093tr_closed
noncomputable def c5093 : VerifiedNonhalting4 := ⟨c5093M,
  GhostNGram.check_neverHalts c5093M c5093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5093t_closed)⟩
noncomputable def c5094M : Machine 4 := unpackMachine4 1115931277
noncomputable def c5094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7ccc0307c0c00c0c0c33330c1
noncomputable def c5094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccc33fccb00ef0cc332ccc8c32fff7032f0c8f32
noncomputable def c5094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5094tl c5094tr
noncomputable def c5094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5094t⟩
theorem c5094tl_closed : every (GhostNGram.checkLocal c5094M c5094S 1) c5094tl.values = true := by
  decide +kernel
theorem c5094tr_closed : every (GhostNGram.checkLocal c5094M c5094S 1) c5094tr.values = true := by
  decide +kernel
theorem c5094t_closed : every (GhostNGram.checkLocal c5094M c5094S 1) c5094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5094tl c5094tr (by decide +kernel) c5094tl_closed c5094tr_closed
noncomputable def c5094 : VerifiedNonhalting4 := ⟨c5094M,
  GhostNGram.check_neverHalts c5094M c5094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5094t_closed)⟩
noncomputable def c5095M : Machine 4 := unpackMachine4 1119131277
noncomputable def c5095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03f70fd33f7ccc0307c0c00c0c0c33330c1
noncomputable def c5095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3c038c33f0cf3323ccb0323ff7ffd0ccbf32
noncomputable def c5095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c5095tl c5095tr
noncomputable def c5095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5095t⟩
theorem c5095tl_closed : every (GhostNGram.checkLocal c5095M c5095S 1) c5095tl.values = true := by
  decide +kernel
theorem c5095tr_closed : every (GhostNGram.checkLocal c5095M c5095S 1) c5095tr.values = true := by
  decide +kernel
theorem c5095t_closed : every (GhostNGram.checkLocal c5095M c5095S 1) c5095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c5095tl c5095tr (by decide +kernel) c5095tl_closed c5095tr_closed
noncomputable def c5095 : VerifiedNonhalting4 := ⟨c5095M,
  GhostNGram.check_neverHalts c5095M c5095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5095t_closed)⟩
noncomputable def c5096M : Machine 4 := unpackMachine4 1125531277
noncomputable def c5096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70c103f70fd3333ccc00c0c3030300c1
noncomputable def c5096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03e30cccf3ccc8f32fff70320ccbf32
noncomputable def c5096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5096tl c5096tr
noncomputable def c5096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5096t⟩
theorem c5096tl_closed : every (GhostNGram.checkLocal c5096M c5096S 1) c5096tl.values = true := by
  decide +kernel
theorem c5096tr_closed : every (GhostNGram.checkLocal c5096M c5096S 1) c5096tr.values = true := by
  decide +kernel
theorem c5096t_closed : every (GhostNGram.checkLocal c5096M c5096S 1) c5096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5096tl c5096tr (by decide +kernel) c5096tl_closed c5096tr_closed
noncomputable def c5096 : VerifiedNonhalting4 := ⟨c5096M,
  GhostNGram.check_neverHalts c5096M c5096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5096t_closed)⟩
noncomputable def c5097M : Machine 4 := unpackMachine4 1128731277
noncomputable def c5097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3043fdcff4c0100c0cccf3300c1
noncomputable def c5097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf03e33cff320ccb3323cc803e
noncomputable def c5097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5097tl c5097tr
noncomputable def c5097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5097t⟩
theorem c5097tl_closed : every (GhostNGram.checkLocal c5097M c5097S 1) c5097tl.values = true := by
  decide +kernel
theorem c5097tr_closed : every (GhostNGram.checkLocal c5097M c5097S 1) c5097tr.values = true := by
  decide +kernel
theorem c5097t_closed : every (GhostNGram.checkLocal c5097M c5097S 1) c5097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5097tl c5097tr (by decide +kernel) c5097tl_closed c5097tr_closed
noncomputable def c5097 : VerifiedNonhalting4 := ⟨c5097M,
  GhostNGram.check_neverHalts c5097M c5097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5097t_closed)⟩
noncomputable def c5098M : Machine 4 := unpackMachine4 1131931277
noncomputable def c5098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7ccc0307c0c00c0c0c33330c1
noncomputable def c5098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3c0f8c33f0cf3323cc8c32fff70320ccbf32
noncomputable def c5098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5098tl c5098tr
noncomputable def c5098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5098t⟩
theorem c5098tl_closed : every (GhostNGram.checkLocal c5098M c5098S 1) c5098tl.values = true := by
  decide +kernel
theorem c5098tr_closed : every (GhostNGram.checkLocal c5098M c5098S 1) c5098tr.values = true := by
  decide +kernel
theorem c5098t_closed : every (GhostNGram.checkLocal c5098M c5098S 1) c5098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5098tl c5098tr (by decide +kernel) c5098tl_closed c5098tr_closed
noncomputable def c5098 : VerifiedNonhalting4 := ⟨c5098M,
  GhostNGram.check_neverHalts c5098M c5098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5098t_closed)⟩
noncomputable def c5099M : Machine 4 := unpackMachine4 1135131277
noncomputable def c5099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff40fdc3f43fdf3300c100c0c0c33330c1
noncomputable def c5099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03e30cccf3ccc8f32fff70320ccbf32
noncomputable def c5099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5099tl c5099tr
noncomputable def c5099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5099t⟩
theorem c5099tl_closed : every (GhostNGram.checkLocal c5099M c5099S 1) c5099tl.values = true := by
  decide +kernel
theorem c5099tr_closed : every (GhostNGram.checkLocal c5099M c5099S 1) c5099tr.values = true := by
  decide +kernel
theorem c5099t_closed : every (GhostNGram.checkLocal c5099M c5099S 1) c5099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5099tl c5099tr (by decide +kernel) c5099tl_closed c5099tr_closed
noncomputable def c5099 : VerifiedNonhalting4 := ⟨c5099M,
  GhostNGram.check_neverHalts c5099M c5099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5099t_closed)⟩
noncomputable def c5100M : Machine 4 := unpackMachine4 1141531277
noncomputable def c5100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc332c0f80c100c0cf033303fd
noncomputable def c5100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5100t⟩
theorem c5100t_closed : every (GhostNGram.checkLocal c5100M c5100S 1) c5100t.values = true := by
  decide +kernel
noncomputable def c5100 : VerifiedNonhalting4 := ⟨c5100M,
  GhostNGram.check_neverHalts c5100M c5100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5100t_closed)⟩
noncomputable def c5101M : Machine 4 := unpackMachine4 1144731277
noncomputable def c5101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf03e0cfb33e33043fd00c0ccc0304332
noncomputable def c5101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c5101t⟩
theorem c5101t_closed : every (GhostNGram.checkLocal c5101M c5101S 1) c5101t.values = true := by
  decide +kernel
noncomputable def c5101 : VerifiedNonhalting4 := ⟨c5101M,
  GhostNGram.check_neverHalts c5101M c5101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5101t_closed)⟩
noncomputable def c5102M : Machine 4 := unpackMachine4 1151131277
noncomputable def c5102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccb03e030403033303fd
noncomputable def c5102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5102t⟩
theorem c5102t_closed : every (GhostNGram.checkLocal c5102M c5102S 1) c5102t.values = true := by
  decide +kernel
noncomputable def c5102 : VerifiedNonhalting4 := ⟨c5102M,
  GhostNGram.check_neverHalts c5102M c5102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5102t_closed)⟩
noncomputable def c5103M : Machine 4 := unpackMachine4 2370331297
noncomputable def c5103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccf3f3ccf320ccb332fcc8ffd0ff73fd03040303333cccc307ffd
noncomputable def c5103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5103t⟩
theorem c5103t_closed : every (GhostNGram.checkLocal c5103M c5103S 1) c5103t.values = true := by
  decide +kernel
noncomputable def c5103 : VerifiedNonhalting4 := ⟨c5103M,
  GhostNGram.check_neverHalts c5103M c5103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5103t_closed)⟩
noncomputable def c5104M : Machine 4 := unpackMachine4 6210331297
noncomputable def c5104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff40c100c0cccf3330c1
noncomputable def c5104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccf3f3cff320ccb3323cc8033
noncomputable def c5104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5104tl c5104tr
noncomputable def c5104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5104t⟩
theorem c5104tl_closed : every (GhostNGram.checkLocal c5104M c5104S 1) c5104tl.values = true := by
  decide +kernel
theorem c5104tr_closed : every (GhostNGram.checkLocal c5104M c5104S 1) c5104tr.values = true := by
  decide +kernel
theorem c5104t_closed : every (GhostNGram.checkLocal c5104M c5104S 1) c5104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5104tl c5104tr (by decide +kernel) c5104tl_closed c5104tr_closed
noncomputable def c5104 : VerifiedNonhalting4 := ⟨c5104M,
  GhostNGram.check_neverHalts c5104M c5104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5104t_closed)⟩
noncomputable def c5105M : Machine 4 := unpackMachine4 21570331297
noncomputable def c5105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc33233cc0c100c0cf033303fd
noncomputable def c5105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5105t⟩
theorem c5105t_closed : every (GhostNGram.checkLocal c5105M c5105S 1) c5105t.values = true := by
  decide +kernel
noncomputable def c5105 : VerifiedNonhalting4 := ⟨c5105M,
  GhostNGram.check_neverHalts c5105M c5105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5105t_closed)⟩
noncomputable def c5106M : Machine 4 := unpackMachine4 25410331297
noncomputable def c5106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303f0cc8cf3030403033303fd
noncomputable def c5106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5106t⟩
theorem c5106t_closed : every (GhostNGram.checkLocal c5106M c5106S 1) c5106t.values = true := by
  decide +kernel
noncomputable def c5106 : VerifiedNonhalting4 := ⟨c5106M,
  GhostNGram.check_neverHalts c5106M c5106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5106t_closed)⟩
noncomputable def c5107M : Machine 4 := unpackMachine4 4930331397
noncomputable def c5107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0cb3fdc3f43fd3ff40c1c304ccc00c0c0cf3300fd
noncomputable def c5107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330f3c3cc0f003f00f0c3cc3333cc0f2ccc8f32c3cbcf3
noncomputable def c5107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5107tl c5107tr
noncomputable def c5107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c5107t⟩
theorem c5107tl_closed : every (GhostNGram.checkLocal c5107M c5107S 1) c5107tl.values = true := by
  decide +kernel
theorem c5107tr_closed : every (GhostNGram.checkLocal c5107M c5107S 1) c5107tr.values = true := by
  decide +kernel
theorem c5107t_closed : every (GhostNGram.checkLocal c5107M c5107S 1) c5107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5107tl c5107tr (by decide +kernel) c5107tl_closed c5107tr_closed
noncomputable def c5107 : VerifiedNonhalting4 := ⟨c5107M,
  GhostNGram.check_neverHalts c5107M c5107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5107t_closed)⟩
noncomputable def c5108M : Machine 4 := unpackMachine4 17730331397
noncomputable def c5108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f30ffc3ff0cc33233c8cf30ff4cfdf3f4ccc00c3c0c0307c32
noncomputable def c5108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5108t⟩
theorem c5108t_closed : every (GhostNGram.checkLocal c5108M c5108S 1) c5108t.values = true := by
  decide +kernel
noncomputable def c5108 : VerifiedNonhalting4 := ⟨c5108M,
  GhostNGram.check_neverHalts c5108M c5108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5108t_closed)⟩
noncomputable def c5109M : Machine 4 := unpackMachine4 1099931457
noncomputable def c5109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03f70c1f0f70fdf004cfcf3f0c3c00c3c30f0f00c1
noncomputable def c5109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cfc0efcc8c0e30cc332cccbffdcff4ffdc0c8f32
noncomputable def c5109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5109tl c5109tr
noncomputable def c5109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5109t⟩
theorem c5109tl_closed : every (GhostNGram.checkLocal c5109M c5109S 1) c5109tl.values = true := by
  decide +kernel
theorem c5109tr_closed : every (GhostNGram.checkLocal c5109M c5109S 1) c5109tr.values = true := by
  decide +kernel
theorem c5109t_closed : every (GhostNGram.checkLocal c5109M c5109S 1) c5109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5109tl c5109tr (by decide +kernel) c5109tl_closed c5109tr_closed
noncomputable def c5109 : VerifiedNonhalting4 := ⟨c5109M,
  GhostNGram.check_neverHalts c5109M c5109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5109t_closed)⟩
noncomputable def c5110M : Machine 4 := unpackMachine4 1131931457
noncomputable def c5110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cfc3ef0cc3320ff7c3230f8cfd0307c3d33f0030f0c3c3cf007cfd
noncomputable def c5110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5110t⟩
theorem c5110t_closed : every (GhostNGram.checkLocal c5110M c5110S 1) c5110t.values = true := by
  decide +kernel
noncomputable def c5110 : VerifiedNonhalting4 := ⟨c5110M,
  GhostNGram.check_neverHalts c5110M c5110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5110t_closed)⟩
noncomputable def c5111M : Machine 4 := unpackMachine4 1093531477
noncomputable def c5111tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f33fcf0f30fc33f03f0cfc00f000c3030c3c303c
noncomputable def c5111tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f73c13f07fc13307cc1fff00c1c3043c1
noncomputable def c5111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c5111tll c5111tlr
noncomputable def c5111trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03830e3ccbf32303bc320ccbffdcff4ffd30cb332
noncomputable def c5111trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf3f338fce3c3bf0e333bfce
noncomputable def c5111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c5111trl c5111trr
noncomputable def c5111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5111tl c5111tr
noncomputable def c5111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5111t⟩
theorem c5111tll_closed : every (GhostNGram.checkLocal c5111M c5111S 1) c5111tll.values = true := by
  decide +kernel
theorem c5111tlr_closed : every (GhostNGram.checkLocal c5111M c5111S 1) c5111tlr.values = true := by
  decide +kernel
theorem c5111tl_closed : every (GhostNGram.checkLocal c5111M c5111S 1) c5111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c5111tll c5111tlr (by decide +kernel) c5111tll_closed c5111tlr_closed
theorem c5111trl_closed : every (GhostNGram.checkLocal c5111M c5111S 1) c5111trl.values = true := by
  decide +kernel
theorem c5111trr_closed : every (GhostNGram.checkLocal c5111M c5111S 1) c5111trr.values = true := by
  decide +kernel
theorem c5111tr_closed : every (GhostNGram.checkLocal c5111M c5111S 1) c5111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c5111trl c5111trr (by decide +kernel) c5111trl_closed c5111trr_closed
theorem c5111t_closed : every (GhostNGram.checkLocal c5111M c5111S 1) c5111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5111tl c5111tr (by decide +kernel) c5111tl_closed c5111tr_closed
noncomputable def c5111 : VerifiedNonhalting4 := ⟨c5111M,
  GhostNGram.check_neverHalts c5111M c5111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5111t_closed)⟩
noncomputable def c5112M : Machine 4 := unpackMachine4 1096731477
noncomputable def c5112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf30cc8c32f0cbc0ef3f40c133f4cfc00c3c3cc0043fd
noncomputable def c5112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5112t⟩
theorem c5112t_closed : every (GhostNGram.checkLocal c5112M c5112S 1) c5112t.values = true := by
  decide +kernel
noncomputable def c5112 : VerifiedNonhalting4 := ⟨c5112M,
  GhostNGram.check_neverHalts c5112M c5112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5112t_closed)⟩
noncomputable def c5113M : Machine 4 := unpackMachine4 1099931477
noncomputable def c5113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cfc0307c3c00c0c3c33f30c1
noncomputable def c5113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f038c33f0cf3323ccbc32fff70320ccbf32
noncomputable def c5113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5113tl c5113tr
noncomputable def c5113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5113t⟩
theorem c5113tl_closed : every (GhostNGram.checkLocal c5113M c5113S 1) c5113tl.values = true := by
  decide +kernel
theorem c5113tr_closed : every (GhostNGram.checkLocal c5113M c5113S 1) c5113tr.values = true := by
  decide +kernel
theorem c5113t_closed : every (GhostNGram.checkLocal c5113M c5113S 1) c5113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5113tl c5113tr (by decide +kernel) c5113tl_closed c5113tr_closed
noncomputable def c5113 : VerifiedNonhalting4 := ⟨c5113M,
  GhostNGram.check_neverHalts c5113M c5113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5113t_closed)⟩
noncomputable def c5114M : Machine 4 := unpackMachine4 1109531477
noncomputable def c5114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc3320ff7c32f0380c133f7c3c00c0c3c33f3cfd
noncomputable def c5114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5114t⟩
theorem c5114t_closed : every (GhostNGram.checkLocal c5114M c5114S 1) c5114t.values = true := by
  decide +kernel
noncomputable def c5114 : VerifiedNonhalting4 := ⟨c5114M,
  GhostNGram.check_neverHalts c5114M c5114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5114t_closed)⟩
noncomputable def c5115M : Machine 4 := unpackMachine4 1112731477
noncomputable def c5115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3f03bc33f0cbcfd0ff4332f0f40c130f7c3c00c3c3033f0cfd
noncomputable def c5115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5115t⟩
theorem c5115t_closed : every (GhostNGram.checkLocal c5115M c5115S 1) c5115t.values = true := by
  decide +kernel
noncomputable def c5115 : VerifiedNonhalting4 := ⟨c5115M,
  GhostNGram.check_neverHalts c5115M c5115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5115t_closed)⟩
noncomputable def c5116M : Machine 4 := unpackMachine4 1115931477
noncomputable def c5116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03f4cfdf3f4cfc00c0c3cf0f00c1
noncomputable def c5116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0ccc0ef0c8332003bc0e
noncomputable def c5116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5116tl c5116tr
noncomputable def c5116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5116t⟩
theorem c5116tl_closed : every (GhostNGram.checkLocal c5116M c5116S 1) c5116tl.values = true := by
  decide +kernel
theorem c5116tr_closed : every (GhostNGram.checkLocal c5116M c5116S 1) c5116tr.values = true := by
  decide +kernel
theorem c5116t_closed : every (GhostNGram.checkLocal c5116M c5116S 1) c5116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5116tl c5116tr (by decide +kernel) c5116tl_closed c5116tr_closed
noncomputable def c5116 : VerifiedNonhalting4 := ⟨c5116M,
  GhostNGram.check_neverHalts c5116M c5116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5116t_closed)⟩
noncomputable def c5117M : Machine 4 := unpackMachine4 1125531477
noncomputable def c5117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc3320ff7c32f0f80c133f7c3c00c3c3033f3cfd
noncomputable def c5117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5117t⟩
theorem c5117t_closed : every (GhostNGram.checkLocal c5117M c5117S 1) c5117t.values = true := by
  decide +kernel
noncomputable def c5117 : VerifiedNonhalting4 := ⟨c5117M,
  GhostNGram.check_neverHalts c5117M c5117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5117t_closed)⟩
noncomputable def c5118M : Machine 4 := unpackMachine4 1128731477
noncomputable def c5118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cc8c3ef0f80c100c0cfcf0043fd
noncomputable def c5118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5118t⟩
theorem c5118t_closed : every (GhostNGram.checkLocal c5118M c5118S 1) c5118t.values = true := by
  decide +kernel
noncomputable def c5118 : VerifiedNonhalting4 := ⟨c5118M,
  GhostNGram.check_neverHalts c5118M c5118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5118t_closed)⟩
noncomputable def c5119M : Machine 4 := unpackMachine4 1131931477
noncomputable def c5119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf3f0c8332f0f8cfdf3f4cfc00c3c3c03043fd
noncomputable def c5119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5119t⟩
theorem c5119t_closed : every (GhostNGram.checkLocal c5119M c5119S 1) c5119t.values = true := by
  decide +kernel
noncomputable def c5119 : VerifiedNonhalting4 := ⟨c5119M,
  GhostNGram.check_neverHalts c5119M c5119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5119t_closed)⟩
noncomputable def c5120M : Machine 4 := unpackMachine4 1135131477
noncomputable def c5120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf3f0c8332f0f8cfdf3f4cfc00c3c3c03043fd
noncomputable def c5120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5120t⟩
theorem c5120t_closed : every (GhostNGram.checkLocal c5120M c5120S 1) c5120t.values = true := by
  decide +kernel
noncomputable def c5120 : VerifiedNonhalting4 := ⟨c5120M,
  GhostNGram.check_neverHalts c5120M c5120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5120t_closed)⟩
noncomputable def c5121M : Machine 4 := unpackMachine4 1141531477
noncomputable def c5121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccbc3e030403033f03fd
noncomputable def c5121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5121t⟩
theorem c5121t_closed : every (GhostNGram.checkLocal c5121M c5121S 1) c5121t.values = true := by
  decide +kernel
noncomputable def c5121 : VerifiedNonhalting4 := ⟨c5121M,
  GhostNGram.check_neverHalts c5121M c5121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5121t_closed)⟩
noncomputable def c5122M : Machine 4 := unpackMachine4 1144731477
noncomputable def c5122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf3f0c8332f0f8cfdf3f4cfc00c3c3c03043fd
noncomputable def c5122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5122t⟩
theorem c5122t_closed : every (GhostNGram.checkLocal c5122M c5122S 1) c5122t.values = true := by
  decide +kernel
noncomputable def c5122 : VerifiedNonhalting4 := ⟨c5122M,
  GhostNGram.check_neverHalts c5122M c5122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5122t_closed)⟩
noncomputable def c5123M : Machine 4 := unpackMachine4 4930331497
noncomputable def c5123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03f70fd33f7cfc0307c3c00c0c3c33f30c1
noncomputable def c5123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfc0f30cfc3333cf3323ccb0323ff7ffd0ccbf32
noncomputable def c5123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c5123tl c5123tr
noncomputable def c5123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5123t⟩
theorem c5123tl_closed : every (GhostNGram.checkLocal c5123M c5123S 1) c5123tl.values = true := by
  decide +kernel
theorem c5123tr_closed : every (GhostNGram.checkLocal c5123M c5123S 1) c5123tr.values = true := by
  decide +kernel
theorem c5123t_closed : every (GhostNGram.checkLocal c5123M c5123S 1) c5123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c5123tl c5123tr (by decide +kernel) c5123tl_closed c5123tr_closed
noncomputable def c5123 : VerifiedNonhalting4 := ⟨c5123M,
  GhostNGram.check_neverHalts c5123M c5123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5123t_closed)⟩
noncomputable def c5124M : Machine 4 := unpackMachine4 12610331497
noncomputable def c5124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf3003cc0f0ff433200c0cfc0304033
noncomputable def c5124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5124t⟩
theorem c5124t_closed : every (GhostNGram.checkLocal c5124M c5124S 1) c5124t.values = true := by
  decide +kernel
noncomputable def c5124 : VerifiedNonhalting4 := ⟨c5124M,
  GhostNGram.check_neverHalts c5124M c5124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5124t_closed)⟩
noncomputable def c5125M : Machine 4 := unpackMachine4 17730331497
noncomputable def c5125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3ff0c8332f0cccfdf3f4cfc00c3c3c03043fd
noncomputable def c5125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5125t⟩
theorem c5125t_closed : every (GhostNGram.checkLocal c5125M c5125S 1) c5125t.values = true := by
  decide +kernel
noncomputable def c5125 : VerifiedNonhalting4 := ⟨c5125M,
  GhostNGram.check_neverHalts c5125M c5125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5125t_closed)⟩
noncomputable def c5126M : Machine 4 := unpackMachine4 25410331497
noncomputable def c5126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff3fcfc3ff3fccf30ff4332030403033f0ffc0f043f3
noncomputable def c5126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c5126t⟩
theorem c5126t_closed : every (GhostNGram.checkLocal c5126M c5126S 1) c5126t.values = true := by
  decide +kernel
noncomputable def c5126 : VerifiedNonhalting4 := ⟨c5126M,
  GhostNGram.check_neverHalts c5126M c5126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5126t_closed)⟩
noncomputable def c5127M : Machine 4 := unpackMachine4 1099931577
noncomputable def c5127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3333cc0ce0cc800e0f380fd0ff4cfc00c0c3c0304032
noncomputable def c5127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5127t⟩
theorem c5127t_closed : every (GhostNGram.checkLocal c5127M c5127S 1) c5127t.values = true := by
  decide +kernel
noncomputable def c5127 : VerifiedNonhalting4 := ⟨c5127M,
  GhostNGram.check_neverHalts c5127M c5127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5127t_closed)⟩
noncomputable def c5128M : Machine 4 := unpackMachine4 1131931577
noncomputable def c5128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30ffbc3333f8332f0fbcfe0ff4cfdf3f4cfc00c3c3c0307c32
noncomputable def c5128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5128t⟩
theorem c5128t_closed : every (GhostNGram.checkLocal c5128M c5128S 1) c5128t.values = true := by
  decide +kernel
noncomputable def c5128 : VerifiedNonhalting4 := ⟨c5128M,
  GhostNGram.check_neverHalts c5128M c5128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5128t_closed)⟩
noncomputable def c5129M : Machine 4 := unpackMachine4 1099939217
noncomputable def c5129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdc3f4cfdf3f4c3df0f40c100c3c01c3040fd
noncomputable def c5129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccc0ef038c33ccc8f32fff70320ccbf32
noncomputable def c5129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5129tl c5129tr
noncomputable def c5129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5129t⟩
theorem c5129tl_closed : every (GhostNGram.checkLocal c5129M c5129S 1) c5129tl.values = true := by
  decide +kernel
theorem c5129tr_closed : every (GhostNGram.checkLocal c5129M c5129S 1) c5129tr.values = true := by
  decide +kernel
theorem c5129t_closed : every (GhostNGram.checkLocal c5129M c5129S 1) c5129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5129tl c5129tr (by decide +kernel) c5129tl_closed c5129tr_closed
noncomputable def c5129 : VerifiedNonhalting4 := ⟨c5129M,
  GhostNGram.check_neverHalts c5129M c5129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5129t_closed)⟩
noncomputable def c5130M : Machine 4 := unpackMachine4 1109539277
noncomputable def c5130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03f4c3df0f70fd0307c0cf00700c00c000c30330c1
noncomputable def c5130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3f03bf323038c33cccb0320ccbffdcff4ffd00c8f32
noncomputable def c5130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5130tl c5130tr
noncomputable def c5130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5130t⟩
theorem c5130tl_closed : every (GhostNGram.checkLocal c5130M c5130S 1) c5130tl.values = true := by
  decide +kernel
theorem c5130tr_closed : every (GhostNGram.checkLocal c5130M c5130S 1) c5130tr.values = true := by
  decide +kernel
theorem c5130t_closed : every (GhostNGram.checkLocal c5130M c5130S 1) c5130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5130tl c5130tr (by decide +kernel) c5130tl_closed c5130tr_closed
noncomputable def c5130 : VerifiedNonhalting4 := ⟨c5130M,
  GhostNGram.check_neverHalts c5130M c5130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5130t_closed)⟩
noncomputable def c5131M : Machine 4 := unpackMachine4 1109539477
noncomputable def c5131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c1f0f7c3c00c003c30f3c01
noncomputable def c5131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfc0ef0cc3320ff4c32f0c8c0e
noncomputable def c5131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5131tl c5131tr
noncomputable def c5131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5131t⟩
theorem c5131tl_closed : every (GhostNGram.checkLocal c5131M c5131S 1) c5131tl.values = true := by
  decide +kernel
theorem c5131tr_closed : every (GhostNGram.checkLocal c5131M c5131S 1) c5131tr.values = true := by
  decide +kernel
theorem c5131t_closed : every (GhostNGram.checkLocal c5131M c5131S 1) c5131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5131tl c5131tr (by decide +kernel) c5131tl_closed c5131tr_closed
noncomputable def c5131 : VerifiedNonhalting4 := ⟨c5131M,
  GhostNGram.check_neverHalts c5131M c5131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5131t_closed)⟩
noncomputable def c5132M : Machine 4 := unpackMachine4 1109539577
noncomputable def c5132tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff304f03d00307f0c103307f001ff004303c000c003300f0f3f301
noncomputable def c5132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f30f3ccfc0e3cc3800ce00ff403323ccf430fd0f3f4f00e
noncomputable def c5132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c5132tl c5132tr
noncomputable def c5132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c5132t⟩
theorem c5132tl_closed : every (GhostNGram.checkLocal c5132M c5132S 2) c5132tl.values = true := by
  decide +kernel
theorem c5132tr_closed : every (GhostNGram.checkLocal c5132M c5132S 2) c5132tr.values = true := by
  decide +kernel
theorem c5132t_closed : every (GhostNGram.checkLocal c5132M c5132S 2) c5132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c5132tl c5132tr (by decide +kernel) c5132tl_closed c5132tr_closed
noncomputable def c5132 : VerifiedNonhalting4 := ⟨c5132M,
  GhostNGram.check_neverHalts c5132M c5132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5132t_closed)⟩
noncomputable def c5133M : Machine 4 := unpackMachine4 1131939217
noncomputable def c5133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333ccc3ef0c8332f0f8cfdf3f40c100c3c01f0f43fd
noncomputable def c5133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5133t⟩
theorem c5133t_closed : every (GhostNGram.checkLocal c5133M c5133S 1) c5133t.values = true := by
  decide +kernel
noncomputable def c5133 : VerifiedNonhalting4 := ⟨c5133M,
  GhostNGram.check_neverHalts c5133M c5133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5133t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
