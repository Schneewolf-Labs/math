import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c1631M : Machine 4 := unpackMachine4 1996853577
noncomputable def c1631tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15cf807aba8fa99785e700002807aba8fabfabc2ea15cfeaf0ba8fabe01eaea00006af0180fabf0bc2ea3ea3800018000000000600aa38000180fa9800006015cfc2f0ba8
noncomputable def c1631tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1550bc2fc0b9542f0bf0caaa01e9373ea600039e8571c000e7a0aaaeaf04dccaababc1370aaac2f04dcfa983d5e7015c70f579c0caab0bc1370aaa807a4dc
noncomputable def c1631tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1496626330048) c1631tlll c1631tllr
noncomputable def c1631tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb9cde17ca9ce73785f2a4002de17ca957d4000f4779f50003d1d0173785f2a40005e0328100003d5e0573956af0bf00155abc2fc0b956af0bf00000000ca040550003d1d
noncomputable def c1631tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcab90bcfee4aae6af3fb92ab801cfee72ae0073fb92ab90bcfee79f542f3fb157d5abcfec79f50073fb1e7d4000fec55f50073fb157d50bcfec79f56af3fb1
noncomputable def c1631tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1508875714481) c1631tlrl c1631tlrr
noncomputable def c1631tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3544760388592) c1631tll c1631tlr
noncomputable def c1631trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2eaf050efabe000d53beaf800050ecab83d5e1f4002800050e000b0bc14395f50f5787de7d43d5e1f4aae5e1787d57d5785e1f79f55e1787dcab9785e1f4aae0f5787d
noncomputable def c1631trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1730bc1578b9cc2f055e01543d27958b950f49e56ce543d279580555e09e562e55782795beaf8f5754efabf785d5395cfde1754e573e3d5d53b3955e09e56
noncomputable def c1631trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1498809382222) c1631trll c1631trlr
noncomputable def c1631trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcab9abc1c9caae007a7272ab90bc1c9f2ae42f07272ab9abc1c9d5f5000038357d4000183f39ceaf055e0173abc1578b9ceaf055e01540000e0f9f5000060f
noncomputable def c1631trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x57d401e997f9f5007a65fe7d50bc197d5f56af065fe7d5abc197cb950f57ac3ce543d5eb0f3955e17ac30155785eb0cb955e17ac301543d5eb0d5f542f065f
noncomputable def c1631trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482682107687) c1631trrl c1631trrr
noncomputable def c1631tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546773652830) c1631trl c1631trr
noncomputable def c1631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482793754553) c1631tl c1631tr
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1e87abde17d5e10bc00018000), (unpackWindows 14 3 5 0x15cffd5fcab8557339c97390173cfa95f5672a2e5402a80028000), c1631t⟩
theorem c1631tlll_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631tlll.values = true := by
  decide +kernel
theorem c1631tllr_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631tllr.values = true := by
  decide +kernel
theorem c1631tll_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1496626330048) c1631tlll c1631tllr (by decide +kernel) c1631tlll_closed c1631tllr_closed
theorem c1631tlrl_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631tlrl.values = true := by
  decide +kernel
theorem c1631tlrr_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631tlrr.values = true := by
  decide +kernel
theorem c1631tlr_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1508875714481) c1631tlrl c1631tlrr (by decide +kernel) c1631tlrl_closed c1631tlrr_closed
theorem c1631tl_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3544760388592) c1631tll c1631tlr (by decide +kernel) c1631tll_closed c1631tlr_closed
theorem c1631trll_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631trll.values = true := by
  decide +kernel
theorem c1631trlr_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631trlr.values = true := by
  decide +kernel
theorem c1631trl_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1498809382222) c1631trll c1631trlr (by decide +kernel) c1631trll_closed c1631trlr_closed
theorem c1631trrl_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631trrl.values = true := by
  decide +kernel
theorem c1631trrr_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631trrr.values = true := by
  decide +kernel
theorem c1631trr_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482682107687) c1631trrl c1631trrr (by decide +kernel) c1631trrl_closed c1631trrr_closed
theorem c1631tr_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546773652830) c1631trl c1631trr (by decide +kernel) c1631trl_closed c1631trr_closed
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482793754553) c1631tl c1631tr (by decide +kernel) c1631tl_closed c1631tr_closed
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 3276853577
noncomputable def c1632tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x56983c55d140550003c1d6454000f07400055c3281baa601e1350000000328100003c55c56ead62aeeb0d32201e2aa0aad62aeeb000018ab860000000001802a8e00006022a38000180000a01e2aa0aa980784d4
noncomputable def c1632tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15750f159bbbab401e189c0550f159bb64540000e0eeabe2ae57601540000e0caad007862755d43c27538002e2ae50e01543c27538002800050e01555776fa557555ddbe9d3220001438aabe2ae576
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1487669311713) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x781e2b8ab80018000), (unpackWindows 11 3 5 0x17568aad5d572aafa6455a62aea645402a80028000), c1632t⟩
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tl.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tr.values = true := by
  decide +kernel
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1487669311713) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 5836853577
noncomputable def c1633tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc33001db6c000280769a82ab001db6c2aac0076db0000169b8602aa8800048c00000000600aa38000180c30e00006030c8800048c
noncomputable def c1633tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x56183b6eb840550edbae155543b6eb859550edbae10154000ec755860003b1d0000000ca040004dc328100003b4dc559860003b1d
noncomputable def c1633tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732426626252) c1633tll c1633tlr
noncomputable def c1633trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc32a01d95b80550ec9c462aaa01d95baaaa807656e655400271195860009c46000a0001438002da6e50e555400271199860009c46
noncomputable def c1633trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x158600038db01543b4e2ed55500038db6554000e36f0cc000062756180000e0d9860000383aab0000189caac0076627
noncomputable def c1633tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014659) c1633trl c1633trr
noncomputable def c1633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1753972849377) c1633tl c1633tr
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x761da769b80018000), (unpackWindows 13 3 5 0x6198aab055630cad5552aaacc3158632aa555402a80028000), c1633t⟩
theorem c1633tll_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tll.values = true := by
  decide +kernel
theorem c1633tlr_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tlr.values = true := by
  decide +kernel
theorem c1633tl_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732426626252) c1633tll c1633tlr (by decide +kernel) c1633tll_closed c1633tlr_closed
theorem c1633trl_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633trl.values = true := by
  decide +kernel
theorem c1633trr_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633trr.values = true := by
  decide +kernel
theorem c1633tr_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014659) c1633trl c1633trr (by decide +kernel) c1633trl_closed c1633trr_closed
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1753972849377) c1633tl c1633tr (by decide +kernel) c1633tl_closed c1633tr_closed
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 12236853577
noncomputable def c1634tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cd03337333c003c40cf10ccc33330000c3303000cc3303c
noncomputable def c1634tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c3cc0f3333cf000f33338c0330c038330e30338cc33
noncomputable def c1634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1634tl c1634tr
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1634t⟩
theorem c1634tl_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tl.values = true := by
  decide +kernel
theorem c1634tr_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tr.values = true := by
  decide +kernel
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1634tl c1634tr (by decide +kernel) c1634tl_closed c1634tr_closed
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 14796853577
noncomputable def c1635tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aa601e1352ea9800048c000a01e2aa2ea980034c4d79a000060000062ae18000000000600aa38000180569a00006015a6800048c
noncomputable def c1635tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaad007caf82dd438f2ba15750e3cae8bdd438f2ba2f75007cae8015401f2ba0b75007cae855d401f2ba00550e3cae8
noncomputable def c1635tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1487803529440) c1635tlll c1635tllr
noncomputable def c1635tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb7b8f95ba9016e3e56ea4aab8f95ba9baae3e56ea40550003c1d0000000ca0400055c328100003c55c540028f95ba9
noncomputable def c1635tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaad0003e352def1e56ea557bc795ba9bdef1e56ea4aabc795ba9bdee3e56ea4002c795ba9016f1e56ea6eabc795ba9
noncomputable def c1635tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1476277132201) c1635tlrl c1635tlrr
noncomputable def c1635tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207535774456) c1635tll c1635tlr
noncomputable def c1635trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2e2ae50e55d43e56fa6f750f95be9000a00014380550f95be956bc000f8d4aad0071e35bab401c78d4b750f95be9
noncomputable def c1635trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b807c55655d401a753af750069d4e01543c2753af750009d4ebab40027cd8b750009d4e55d40027538b750069d4e
noncomputable def c1635trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733634142006) c1635trll c1635trlr
noncomputable def c1635trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5500003832dee38f155957b8e3c556bdee38f155af7b807c556baae01f1558b7b807c55655ee01f155805b8e3c556
noncomputable def c1635trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7500719f355d4000e7cef7500039f32dd401c67cc0550f159bb56bc0001a9eead00036a72ab401e1a9cb7500039f3
noncomputable def c1635trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207535265447) c1635trrl c1635trrr
noncomputable def c1635tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733231957334) c1635trl c1635trr
noncomputable def c1635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207535279669) c1635tl c1635tr
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1c7801f003c0f1500e38ab80018000), (unpackWindows 15 3 5 0xad7aead155abdeeabdcb7bdd572aae02def752aea2dd402a80028000), c1635t⟩
theorem c1635tlll_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tlll.values = true := by
  decide +kernel
theorem c1635tllr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tllr.values = true := by
  decide +kernel
theorem c1635tll_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1487803529440) c1635tlll c1635tllr (by decide +kernel) c1635tlll_closed c1635tllr_closed
theorem c1635tlrl_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tlrl.values = true := by
  decide +kernel
theorem c1635tlrr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tlrr.values = true := by
  decide +kernel
theorem c1635tlr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1476277132201) c1635tlrl c1635tlrr (by decide +kernel) c1635tlrl_closed c1635tlrr_closed
theorem c1635tl_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207535774456) c1635tll c1635tlr (by decide +kernel) c1635tll_closed c1635tlr_closed
theorem c1635trll_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635trll.values = true := by
  decide +kernel
theorem c1635trlr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635trlr.values = true := by
  decide +kernel
theorem c1635trl_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733634142006) c1635trll c1635trlr (by decide +kernel) c1635trll_closed c1635trlr_closed
theorem c1635trrl_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635trrl.values = true := by
  decide +kernel
theorem c1635trrr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635trrr.values = true := by
  decide +kernel
theorem c1635trr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207535265447) c1635trrl c1635trrr (by decide +kernel) c1635trrl_closed c1635trrr_closed
theorem c1635tr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733231957334) c1635trl c1635trr (by decide +kernel) c1635trl_closed c1635trr_closed
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207535279669) c1635tl c1635tr (by decide +kernel) c1635tl_closed c1635tr_closed
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 22476853577
noncomputable def c1636tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4c0cd003c4c0f1033c73330cc0f00330000c330300ccc3333c
noncomputable def c1636tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00ff033f300ccc0f3333cf330e3033b300e33334300e0cc38ccce
noncomputable def c1636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1636tl c1636tr
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1636t⟩
theorem c1636tl_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636tl.values = true := by
  decide +kernel
theorem c1636tr_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636tr.values = true := by
  decide +kernel
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1636tl c1636tr (by decide +kernel) c1636tl_closed c1636tr_closed
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 25036853577
noncomputable def c1637tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cdcccf000f1033c43330000c3303000cc3303c
noncomputable def c1637tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033f303ccccf3c00fcccce0c038330e30338c033
noncomputable def c1637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1637tl c1637tr
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1637t⟩
theorem c1637tl_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tl.values = true := by
  decide +kernel
theorem c1637tr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tr.values = true := by
  decide +kernel
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1637tl c1637tr (by decide +kernel) c1637tl_closed c1637tr_closed
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 3276853597
noncomputable def c1638tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f3c3cfcc0cf03fc0330ccc0c3000c3030f0c0f30
noncomputable def c1638tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc0370f133c7cf133f0ffcccf0f3cfcf00f1
noncomputable def c1638tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1638tll c1638tlr
noncomputable def c1638trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3b033303bc0e3c3bccd0f370cdcc340cd33373cd
noncomputable def c1638trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f0cf333fccff3cf3f303cf0f333cc0cf
noncomputable def c1638tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1638trl c1638trr
noncomputable def c1638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1638tl c1638tr
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1638t⟩
theorem c1638tll_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638tll.values = true := by
  decide +kernel
theorem c1638tlr_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638tlr.values = true := by
  decide +kernel
theorem c1638tl_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1638tll c1638tlr (by decide +kernel) c1638tll_closed c1638tlr_closed
theorem c1638trl_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638trl.values = true := by
  decide +kernel
theorem c1638trr_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638trr.values = true := by
  decide +kernel
theorem c1638tr_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1638trl c1638trr (by decide +kernel) c1638trl_closed c1638trr_closed
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1638tl c1638tr (by decide +kernel) c1638tl_closed c1638tr_closed
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 4556853597
noncomputable def c1639tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc3c3300ccc3333000cc30330000c03030cc0c0c330
noncomputable def c1639tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33cf0cf0333ccccf3033c0c0f3303c00cf0c33c
noncomputable def c1639tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258864) c1639tlll c1639tllr
noncomputable def c1639tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf1f33c43cf1cf3c70cf1003c700f1033c4ccf1
noncomputable def c1639tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccdc3334cccdf3337c0cd0033700cd303340ccd
noncomputable def c1639tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1639tlrl c1639tlrr
noncomputable def c1639tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c1639tll c1639tlr
noncomputable def c1639trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30e00c3b030e30c3b000e3f337fccd00038300e
noncomputable def c1639trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f3003cf00f3303cc0033ccc38f30efcc38c033
noncomputable def c1639trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1639trll c1639trlr
noncomputable def c1639trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cf3f3cffcf30033c3cf3c33ccccf3f33cf3cf3
noncomputable def c1639trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccf0f33f3ccf3f33ccccff033c0ccfc333fcccf
noncomputable def c1639trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49359) c1639trrl c1639trrr
noncomputable def c1639tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1639trl c1639trr
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1639t⟩
theorem c1639tlll_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tlll.values = true := by
  decide +kernel
theorem c1639tllr_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tllr.values = true := by
  decide +kernel
theorem c1639tll_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258864) c1639tlll c1639tllr (by decide +kernel) c1639tlll_closed c1639tllr_closed
theorem c1639tlrl_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tlrl.values = true := by
  decide +kernel
theorem c1639tlrr_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tlrr.values = true := by
  decide +kernel
theorem c1639tlr_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1639tlrl c1639tlrr (by decide +kernel) c1639tlrl_closed c1639tlrr_closed
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c1639tll c1639tlr (by decide +kernel) c1639tll_closed c1639tlr_closed
theorem c1639trll_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639trll.values = true := by
  decide +kernel
theorem c1639trlr_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639trlr.values = true := by
  decide +kernel
theorem c1639trl_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1639trll c1639trlr (by decide +kernel) c1639trll_closed c1639trlr_closed
theorem c1639trrl_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639trrl.values = true := by
  decide +kernel
theorem c1639trrr_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639trrr.values = true := by
  decide +kernel
theorem c1639trr_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49359) c1639trrl c1639trrr (by decide +kernel) c1639trrl_closed c1639trrr_closed
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1639trl c1639trr (by decide +kernel) c1639trl_closed c1639trr_closed
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 16076853597
noncomputable def c1640tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f3c3c3fc003cc0f0f30fcc033000c0c30ccc0cf0
noncomputable def c1640tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034f0d33c7cf13034ffc03c7f3cccf0f3c33f30f1
noncomputable def c1640tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1640tll c1640tlr
noncomputable def c1640trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3b033303bc0e3c383cdcf34ccd03370cdf334fcd
noncomputable def c1640trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff0ff33ffcfff3cf3f303cf0f333cc0ff
noncomputable def c1640tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1640trl c1640trr
noncomputable def c1640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1640tl c1640tr
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1640t⟩
theorem c1640tll_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tll.values = true := by
  decide +kernel
theorem c1640tlr_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tlr.values = true := by
  decide +kernel
theorem c1640tl_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1640tll c1640tlr (by decide +kernel) c1640tll_closed c1640tlr_closed
theorem c1640trl_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640trl.values = true := by
  decide +kernel
theorem c1640trr_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640trr.values = true := by
  decide +kernel
theorem c1640tr_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1640trl c1640trr (by decide +kernel) c1640trl_closed c1640trr_closed
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1640tl c1640tr (by decide +kernel) c1640tl_closed c1640tr_closed
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 17356853597
noncomputable def c1641tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30337333c003c40cf10ccc33330000c3303000cc3303c
noncomputable def c1641tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333fcc0f3333ccc0ff0cc3b330e33334300ecc038c033
noncomputable def c1641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1641tl c1641tr
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1641t⟩
theorem c1641tl_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tl.values = true := by
  decide +kernel
theorem c1641tr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tr.values = true := by
  decide +kernel
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1641tl c1641tr (by decide +kernel) c1641tl_closed c1641tr_closed
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 717021237
noncomputable def c1642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f308c0ec3370f10334cc2fcc73313cc700c00c0c300cc40f1
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1642t⟩
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  decide +kernel
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 717021257
noncomputable def c1643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73313cc7f31c03003100c303030c0331
noncomputable def c1643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcc2303bc0ec334c0233c7cf10334cc2
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1643t⟩
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tl.values = true := by
  decide +kernel
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tr.values = true := by
  decide +kernel
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 717021277
noncomputable def c1644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfcc2303800203370cd33080f13cc7f310cc403030c300cccc70f1
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1644t⟩
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  decide +kernel
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 717021297
noncomputable def c1645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0e00cccc203370cdf3080f13cc7f310cc403030c300cccc70f1
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1645t⟩
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  decide +kernel
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 717021357
noncomputable def c1646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4331ccc4f31c030c3100c303030c3c31
noncomputable def c1646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcc2303bc0ec337c0233c7cf10334cc2
noncomputable def c1646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1646tl c1646tr
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1646t⟩
theorem c1646tl_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tl.values = true := by
  decide +kernel
theorem c1646tr_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tr.values = true := by
  decide +kernel
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1646tl c1646tr (by decide +kernel) c1646tl_closed c1646tr_closed
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 717021377
noncomputable def c1647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f31fcc40f1c03033100c303030c3331
noncomputable def c1647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcc2303bc0e300bc02f3c40cdc334cc2
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1647t⟩
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tl.values = true := by
  decide +kernel
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tr.values = true := by
  decide +kernel
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 717021437
noncomputable def c1648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f308c0ec3370f10334cc2fcc73313cc703c00c0c300cc40f1
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1648t⟩
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  decide +kernel
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 717021457
noncomputable def c1649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73313cc7f31c0f0c3100c303030c0331
noncomputable def c1649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcc2303bc0ec337c0233c7cf10334cc2
noncomputable def c1649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1649tl c1649tr
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1649t⟩
theorem c1649tl_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649tl.values = true := by
  decide +kernel
theorem c1649tr_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649tr.values = true := by
  decide +kernel
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1649tl c1649tr (by decide +kernel) c1649tl_closed c1649tr_closed
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 717021477
noncomputable def c1650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f31fcc40f1c0f033100c303030c3331
noncomputable def c1650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f308c0ef038c02f3c40cdc334cc2
noncomputable def c1650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1650tl c1650tr
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1650t⟩
theorem c1650tl_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tl.values = true := by
  decide +kernel
theorem c1650tr_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tr.values = true := by
  decide +kernel
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1650tl c1650tr (by decide +kernel) c1650tl_closed c1650tr_closed
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 717021557
noncomputable def c1651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c30c0f3331
noncomputable def c1651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0ef038cc2f3c40cdc337cc2
noncomputable def c1651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1651tl c1651tr
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1651t⟩
theorem c1651tl_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tl.values = true := by
  decide +kernel
theorem c1651tr_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tr.values = true := by
  decide +kernel
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1651tl c1651tr (by decide +kernel) c1651tl_closed c1651tr_closed
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 717021577
noncomputable def c1652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f308c0ec3370f10334cc2fcc73313cc703c00c0c300cc40f1
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1652t⟩
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  decide +kernel
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 717181217
noncomputable def c1653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73313cc7f3130c7c3100c0c30c0c4331
noncomputable def c1653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033330bcc23038c02c0340cdc337c02
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1653t⟩
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tl.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tr.values = true := by
  decide +kernel
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 717341217
noncomputable def c1654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0e00cfcc2c334cc2c03b0f1fcc40f1ccc403030c03313cc40cd
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1654t⟩
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  decide +kernel
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 1997501217
noncomputable def c1655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f303b03333080cdc337cc203c4f31fcc433100c0c30ccc70f1
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1655t⟩
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  decide +kernel
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 3277501217
noncomputable def c1656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c3000c7331
noncomputable def c1656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc0ec0cccc203370cd300bcc2
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1656t⟩
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656tl.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656tr.values = true := by
  decide +kernel
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 4557501217
noncomputable def c1657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7f3103c733100c0c300cc4f31
noncomputable def c1657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c033c0cfcc2c3340023308c0e
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1657t⟩
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tl.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tr.values = true := by
  decide +kernel
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 5837501217
noncomputable def c1658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c033c0cfcc2c334cc2303b0f1fcc40f1ccc403030c03313cc40cd
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1658t⟩
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  decide +kernel
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 9677501217
noncomputable def c1659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc7c3100c0c3030c4331
noncomputable def c1659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc0ec0cccc203370cdf00bcc2
noncomputable def c1659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1659tl c1659tr
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1659t⟩
theorem c1659tl_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tl.values = true := by
  decide +kernel
theorem c1659tr_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tr.values = true := by
  decide +kernel
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1659tl c1659tr (by decide +kernel) c1659tl_closed c1659tr_closed
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 10957501217
noncomputable def c1660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7f3103c733100c0c300cc4f31
noncomputable def c1660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc0ec0cccc2c334c02f00bcc2
noncomputable def c1660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1660tl c1660tr
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1660t⟩
theorem c1660tl_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tl.values = true := by
  decide +kernel
theorem c1660tr_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tr.values = true := by
  decide +kernel
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1660tl c1660tr (by decide +kernel) c1660tl_closed c1660tr_closed
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 12237501217
noncomputable def c1661tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3c333f0fc3c3ff30cc3c33cf0fccc3fc30cccc3f030000c33030cf0c33f30
noncomputable def c1661tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcccd3f334c0cd0cc343f0d3c3343f31003c40031cffc3fff00ccc40c0d
noncomputable def c1661tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1661tll c1661tlr
noncomputable def c1661trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0333c0cc300e3cf08ffc20f0383c023c308ffcd3cf34cfcd0c008fcc2
noncomputable def c1661trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3cff3f3fc0cff0c3fcf0ff333cff33f003cf3333f0ccc33333ccfcc0f
noncomputable def c1661tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c1661trl c1661trr
noncomputable def c1661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1661tl c1661tr
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c1661t⟩
theorem c1661tll_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661tll.values = true := by
  decide +kernel
theorem c1661tlr_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661tlr.values = true := by
  decide +kernel
theorem c1661tl_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1661tll c1661tlr (by decide +kernel) c1661tll_closed c1661tlr_closed
theorem c1661trl_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661trl.values = true := by
  decide +kernel
theorem c1661trr_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661trr.values = true := by
  decide +kernel
theorem c1661tr_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c1661trl c1661trr (by decide +kernel) c1661trl_closed c1661trr_closed
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1661tl c1661tr (by decide +kernel) c1661tl_closed c1661tr_closed
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 14797501217
noncomputable def c1662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f303b03333080cdc337cc203c4f31fcc433100c0c30ccc70f1
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1662t⟩
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  decide +kernel
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 16077501217
noncomputable def c1663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c3030c7331
noncomputable def c1663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0ec0cccc203370cdf00bcc2
noncomputable def c1663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1663tl c1663tr
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1663t⟩
theorem c1663tl_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tl.values = true := by
  decide +kernel
theorem c1663tr_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tr.values = true := by
  decide +kernel
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1663tl c1663tr (by decide +kernel) c1663tl_closed c1663tr_closed
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 17357501217
noncomputable def c1664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc0ec0cccc2c334c02f30b0f1fcc40f1ccc403030c03313cc40cd
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1664t⟩
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  decide +kernel
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 22477501217
noncomputable def c1665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1fcc40f1c3c733100c0c300cc4f31
noncomputable def c1665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc0ec0cfcc203370cd3308c0e
noncomputable def c1665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1665tl c1665tr
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1665t⟩
theorem c1665tl_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665tl.values = true := by
  decide +kernel
theorem c1665tr_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665tr.values = true := by
  decide +kernel
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1665tl c1665tr (by decide +kernel) c1665tl_closed c1665tr_closed
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 23757501217
noncomputable def c1666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f303b03333080cdc337cc203c4f31fcc433100c0c30ccc70f1
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1666t⟩
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  decide +kernel
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 717821257
noncomputable def c1667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfcc2303b0cdc3c40cd3308f310cc7331cc3003030c030c3c300f1
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1667t⟩
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  decide +kernel
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 717821277
noncomputable def c1668tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33400f1033c43331ccc300331cccc4030ccccc3300c00cc000300c0c330300ccc0330c
noncomputable def c1668tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333ccc033303cc300e0f308fcc20cc380cc20c308f0c2003080ccd33334c00230308ccc2
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1668t⟩
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668tl.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668tr.values = true := by
  decide +kernel
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 717821297
noncomputable def c1669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313c30331ccc430c00c0c30303330c
noncomputable def c1669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3303b03303cccc2c3c40cdc337cc2
noncomputable def c1669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1669tl c1669tr
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1669t⟩
theorem c1669tl_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tl.values = true := by
  decide +kernel
theorem c1669tr_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tr.values = true := by
  decide +kernel
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1669tl c1669tr (by decide +kernel) c1669tl_closed c1669tr_closed
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 717821337
noncomputable def c1670tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc30f0cf03300c303030c3fc0f3033c0c3000c3030f0c000c
noncomputable def c1670tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c7cf103c4f31fcc70f10cc4c31f0c40313330fccc0c7331
noncomputable def c1670tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1670tll c1670tlr
noncomputable def c1670trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf34c02f3370cd33343cdfc3730d3c37c0dc034c0d0c340cd
noncomputable def c1670trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0ccf0efc3b3333038fc2ff08cc23c0bf02f30bc0e
noncomputable def c1670tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1670trl c1670trr
noncomputable def c1670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1670tl c1670tr
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1670t⟩
theorem c1670tll_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tll.values = true := by
  decide +kernel
theorem c1670tlr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tlr.values = true := by
  decide +kernel
theorem c1670tl_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1670tll c1670tlr (by decide +kernel) c1670tll_closed c1670tlr_closed
theorem c1670trl_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670trl.values = true := by
  decide +kernel
theorem c1670trr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670trr.values = true := by
  decide +kernel
theorem c1670tr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1670trl c1670trr (by decide +kernel) c1670trl_closed c1670trr_closed
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1670tl c1670tr (by decide +kernel) c1670tl_closed c1670tr_closed
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 717821377
noncomputable def c1671tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf03fc3c3000c303030c0f30
noncomputable def c1671tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f33f0c333330c3033c0c0c30f0c
noncomputable def c1671tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c1671tlll c1671tllr
noncomputable def c1671tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc34c0df03400d33c7cf1c0340f13cc7f310cc703130c7c31ccc70f1
noncomputable def c1671tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1671tll c1671tlr
noncomputable def c1671trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f370cd3c37f0d0334ccd
noncomputable def c1671trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f08cc2f308f02c008c02f00bf02
noncomputable def c1671trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1671trll c1671trlr
noncomputable def c1671trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf0f30fcf333c0cc33303cff0ecc38f0ef03800ec038c0e0c38033
noncomputable def c1671tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1671trl c1671trr
noncomputable def c1671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1671tl c1671tr
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1671t⟩
theorem c1671tlll_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tlll.values = true := by
  decide +kernel
theorem c1671tllr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tllr.values = true := by
  decide +kernel
theorem c1671tll_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c1671tlll c1671tllr (by decide +kernel) c1671tlll_closed c1671tllr_closed
theorem c1671tlr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tlr.values = true := by
  decide +kernel
theorem c1671tl_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1671tll c1671tlr (by decide +kernel) c1671tll_closed c1671tlr_closed
theorem c1671trll_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671trll.values = true := by
  decide +kernel
theorem c1671trlr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671trlr.values = true := by
  decide +kernel
theorem c1671trl_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1671trll c1671trlr (by decide +kernel) c1671trll_closed c1671trlr_closed
theorem c1671trr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671trr.values = true := by
  decide +kernel
theorem c1671tr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1671trl c1671trr (by decide +kernel) c1671trl_closed c1671trr_closed
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1671tl c1671tr (by decide +kernel) c1671tl_closed c1671tr_closed
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 717821457
noncomputable def c1672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4331ccc4f31ccf0f3c00c0c300cf3f3c
noncomputable def c1672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcc2303bc0e03370cdc3c4cf1f3c4cc2
noncomputable def c1672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1672tl c1672tr
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1672t⟩
theorem c1672tl_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tl.values = true := by
  decide +kernel
theorem c1672tr_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tr.values = true := by
  decide +kernel
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1672tl c1672tr (by decide +kernel) c1672tl_closed c1672tr_closed
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 717821497
noncomputable def c1673tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ef39ce7a00fb807a9b003efa66a6c000280747e42bee0001230000699479400000000602e9380001802a8e00006000004f54794
noncomputable def c1673tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa01eb2a5f748003d1d0154000f474afb807a62500013d30a04000699028103ee3d4e7a00fbb3539e80000000ca04000334c815
noncomputable def c1673tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67623139816) c1673tll c1673tlr
noncomputable def c1673trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xba9ea8c8007b353d5d000a0001438002ce7aa32001f39cf574007ea73d5d000139e98f40006a7a63d015e3d335740078f53d5d
noncomputable def c1673trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7ea7abd3001e3d32f4c007b34cbd3001f39eaf4c0550000383000acd3290805c8003a6a7dd20000e0c0578003bd3
noncomputable def c1673tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 687131202) c1673trl c1673trr
noncomputable def c1673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 781821501) c1673tl c1673tr
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xd4f539eb4cd007a66a63d4f539ce7366983d300018000), (unpackWindows 7 3 5 0x57dc057800f0154fba40028000), c1673t⟩
theorem c1673tll_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tll.values = true := by
  decide +kernel
theorem c1673tlr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tlr.values = true := by
  decide +kernel
theorem c1673tl_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67623139816) c1673tll c1673tlr (by decide +kernel) c1673tll_closed c1673tlr_closed
theorem c1673trl_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673trl.values = true := by
  decide +kernel
theorem c1673trr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673trr.values = true := by
  decide +kernel
theorem c1673tr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 687131202) c1673trl c1673trr (by decide +kernel) c1673trl_closed c1673trr_closed
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 781821501) c1673tl c1673tr (by decide +kernel) c1673tl_closed c1673tr_closed
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 717821557
noncomputable def c1674tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf0cfcccf3c3c0cf0f3cc0f0ff000f0f3000c0c3033c0c3c
noncomputable def c1674tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf100370f1fcc40f133c4331ccc4c3100c7031f0c4f31
noncomputable def c1674tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1674tll c1674tlr
noncomputable def c1674trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300bc020f34ccdf3373cd0334f0dfc3430d3037c0dcc370cd
noncomputable def c1674trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3cfcf0333c3bf0ecccffc2303bcc2fc08cc23f0bc0e
noncomputable def c1674tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1674trl c1674trr
noncomputable def c1674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1674tl c1674tr
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1674t⟩
theorem c1674tll_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tll.values = true := by
  decide +kernel
theorem c1674tlr_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tlr.values = true := by
  decide +kernel
theorem c1674tl_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1674tll c1674tlr (by decide +kernel) c1674tll_closed c1674tlr_closed
theorem c1674trl_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674trl.values = true := by
  decide +kernel
theorem c1674trr_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674trr.values = true := by
  decide +kernel
theorem c1674tr_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1674trl c1674trr (by decide +kernel) c1674trl_closed c1674trr_closed
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1674tl c1674tr (by decide +kernel) c1674tl_closed c1674tr_closed
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 718141237
noncomputable def c1675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1fcc40f1c3c4331ccc4c3000c30303030f31
noncomputable def c1675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f33c3bf0ec0cfc0e0c3bcc2c334cc2303b30e
noncomputable def c1675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1675tl c1675tr
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1675t⟩
theorem c1675tl_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tl.values = true := by
  decide +kernel
theorem c1675tr_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tr.values = true := by
  decide +kernel
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1675tl c1675tr (by decide +kernel) c1675tl_closed c1675tr_closed
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 718141257
noncomputable def c1676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334c0203c70f10334331ccc4c0c00c0c30c0c4f31
noncomputable def c1676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccf0e00cf033303830ef30800ec03b30e
noncomputable def c1676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1676tl c1676tr
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1676t⟩
theorem c1676tl_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tl.values = true := by
  decide +kernel
theorem c1676tr_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tr.values = true := by
  decide +kernel
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1676tl c1676tr (by decide +kernel) c1676tl_closed c1676tr_closed
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 718141277
noncomputable def c1677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc008c02c3c40cdc3373313cc4c0c00c0c300cc40f1
noncomputable def c1677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccf0e00cf033303830ef30800ec03b30e
noncomputable def c1677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1677tl c1677tr
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1677t⟩
theorem c1677tl_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tl.values = true := by
  decide +kernel
theorem c1677tr_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tr.values = true := by
  decide +kernel
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1677tl c1677tr (by decide +kernel) c1677tl_closed c1677tr_closed
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 718141297
noncomputable def c1678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3cc40f1c3c433100c0c303033331
noncomputable def c1678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33c3b03303cc30e330bcc2303b30e
noncomputable def c1678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1678tl c1678tr
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1678t⟩
theorem c1678tl_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678tl.values = true := by
  decide +kernel
theorem c1678tr_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678tr.values = true := by
  decide +kernel
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1678tl c1678tr (by decide +kernel) c1678tl_closed c1678tr_closed
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 718141337
noncomputable def c1679tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc4ccc3f3330c303030c3c3000c33c0ff0f0c0030c0c0c303cc300c
noncomputable def c1679tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30d3037c0d0034cf1f3c700d03c4f31fcc433130c7c31ccc70f1
noncomputable def c1679tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1679tll c1679tlr
noncomputable def c1679trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0bcc23f0bf02f008f02330b3cdf3343cdc334f0dfc340cd3334c02
noncomputable def c1679trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3c3cc3f3cccf0330ccc0f3fc3b30e3c3bc0ec038c0e0c38033
noncomputable def c1679tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1679trl c1679trr
noncomputable def c1679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1679tl c1679tr
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1679t⟩
theorem c1679tll_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tll.values = true := by
  decide +kernel
theorem c1679tlr_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tlr.values = true := by
  decide +kernel
theorem c1679tl_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1679tll c1679tlr (by decide +kernel) c1679tll_closed c1679tlr_closed
theorem c1679trl_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679trl.values = true := by
  decide +kernel
theorem c1679trr_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679trr.values = true := by
  decide +kernel
theorem c1679tr_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1679trl c1679trr (by decide +kernel) c1679trl_closed c1679trr_closed
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1679tl c1679tr (by decide +kernel) c1679tl_closed c1679tr_closed
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 718141457
noncomputable def c1680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdfcc40f1c3c4331ccc4c3c00c0c30f0c4f31
noncomputable def c1680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccf0efc3b033f03830e330bcc2303b30e
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1680t⟩
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tl.values = true := by
  decide +kernel
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tr.values = true := by
  decide +kernel
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 718141477
noncomputable def c1681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cd0cc733100c0c3030f0f31
noncomputable def c1681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33c3b03303cc30e330bcc2303b30e
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1681t⟩
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tl.values = true := by
  decide +kernel
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tr.values = true := by
  decide +kernel
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 718141497
noncomputable def c1682tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaeb807a8b0aa6ba66a2c0aeb800048caa6a01ea2c2e9a807a8b02a8e0000602a9a800048c00000000602a938000180ba4e0000602e9a800048c
noncomputable def c1682tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaebe99a4c4aa6ba8e9310aeb807a4c4aa6ba669312e9ae99a4c42bafa8ea2c2a9a807a4c42bafa66a2c2a9aea3a8b0ba6ba8ea2c2e9a807a4c4
noncomputable def c1682tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3202679941296) c1682tlll c1682tllr
noncomputable def c1682tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2e9ae99a6252bafa669896e9a807a6252bae01e9896a9ae99a62575d2000f4740550003d1d2bafa8e931000000032814d52000f476a9a807a625
noncomputable def c1682tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1354c74cd5575d31d33555d748f4cd554d52cd33555d74b34cd55000ba66b2e4002ea3acb9ba6ba8e9894aebea3a625000a01eb2a53548f4cd55
noncomputable def c1682tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927802689061) c1682tlrl c1682tlrr
noncomputable def c1682tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3202680595652) c1682tll c1682tlr
noncomputable def c1682trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x573351d5d015d1d47574057334cd5d015d1d335740570f51d5d4d531d47555d74c751d5575d23d47555354b351d5575d2cd475540570f4cd5d
noncomputable def c1682trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5cc75196a4d520000e0c05cc74c96a01723d465a805cb35196a0172000e5a805c8f4c96a000a01c9d98002e992766000ba8c9d9805cb34c96a
noncomputable def c1682trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1682trll c1682trlr
noncomputable def c1682trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d748003aeb4d523d32bac0573351bcb015d1d46f2d3548003aeb015ccd32f2c057474cbcb01540000e0c0570003bcb015c3d32f2c0570f51bcb
noncomputable def c1682trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x75d31d46bad354b351aeb75d2cd46bad354c751aeb75d31d32bad3548f51aeb4d52cd32badd74b34caeb4d531d32badd748f51aeb
noncomputable def c1682trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2024153598699) c1682trrl c1682trrr
noncomputable def c1682tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2024137556867) c1682trl c1682trr
noncomputable def c1682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328368917845) c1682tl c1682tr
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1a8eb4cd007a8ea2cd447a8c74c66983d300018000), (unpackWindows 9 3 5 0x15d7ba6b54d405700aa75d29aa40028000), c1682t⟩
theorem c1682tlll_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682tlll.values = true := by
  decide +kernel
theorem c1682tllr_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682tllr.values = true := by
  decide +kernel
theorem c1682tll_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3202679941296) c1682tlll c1682tllr (by decide +kernel) c1682tlll_closed c1682tllr_closed
theorem c1682tlrl_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682tlrl.values = true := by
  decide +kernel
theorem c1682tlrr_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682tlrr.values = true := by
  decide +kernel
theorem c1682tlr_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927802689061) c1682tlrl c1682tlrr (by decide +kernel) c1682tlrl_closed c1682tlrr_closed
theorem c1682tl_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3202680595652) c1682tll c1682tlr (by decide +kernel) c1682tll_closed c1682tlr_closed
theorem c1682trll_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682trll.values = true := by
  decide +kernel
theorem c1682trlr_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682trlr.values = true := by
  decide +kernel
theorem c1682trl_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1682trll c1682trlr (by decide +kernel) c1682trll_closed c1682trlr_closed
theorem c1682trrl_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682trrl.values = true := by
  decide +kernel
theorem c1682trrr_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682trrr.values = true := by
  decide +kernel
theorem c1682trr_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2024153598699) c1682trrl c1682trrr (by decide +kernel) c1682trrl_closed c1682trrr_closed
theorem c1682tr_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2024137556867) c1682trl c1682trr (by decide +kernel) c1682trl_closed c1682trr_closed
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328368917845) c1682tl c1682tr (by decide +kernel) c1682tl_closed c1682tr_closed
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 1998301217
noncomputable def c1683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc70f1fcc40f10fc4331ccc40f000c0c30c3c0f31
noncomputable def c1683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30fc0cf00fcc3cc0e3338cc203370cdf30bcce
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1683t⟩
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tl.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tr.values = true := by
  decide +kernel
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 3278301217
noncomputable def c1684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c30fcc3cc0e330bcc2c0cc0cd03c70f1ccc403030c03313cc70cd
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1684t⟩
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  decide +kernel
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 10958301217
noncomputable def c1685tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c033f00c3c330f00f3c33c30cccc33030000c030300f0c33f30
noncomputable def c1685tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf34c3cd00334c0cd333340f310fcc403310ffc33ff00ccc400f1
noncomputable def c1685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c1685tll c1685tlr
noncomputable def c1685trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0380c0e3cf083fc23ff083cc23f30830c233f340c023c30833c2
noncomputable def c1685trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f0fc3ccf3300c3c330f00cccc333000ccc033330cc0f33
noncomputable def c1685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c1685trl c1685trr
noncomputable def c1685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1685tl c1685tr
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1685t⟩
theorem c1685tll_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tll.values = true := by
  decide +kernel
theorem c1685tlr_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tlr.values = true := by
  decide +kernel
theorem c1685tl_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c1685tll c1685tlr (by decide +kernel) c1685tll_closed c1685tlr_closed
theorem c1685trl_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685trl.values = true := by
  decide +kernel
theorem c1685trr_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685trr.values = true := by
  decide +kernel
theorem c1685tr_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c1685trl c1685trr (by decide +kernel) c1685trl_closed c1685trr_closed
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1685tl c1685tr (by decide +kernel) c1685tl_closed c1685tr_closed
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 16078301217
noncomputable def c1686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1ccc4f3100c0c300cc7f31
noncomputable def c1686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3f303bc0ec334cc2f30b033
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1686t⟩
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tl.values = true := by
  decide +kernel
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tr.values = true := by
  decide +kernel
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 718621237
noncomputable def c1687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc7c0c00c303030c0331
noncomputable def c1687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f3c8c0ef03b0cd33c7cf10334cf2
noncomputable def c1687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1687tl c1687tr
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1687t⟩
theorem c1687tl_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tl.values = true := by
  decide +kernel
theorem c1687tr_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tr.values = true := by
  decide +kernel
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1687tl c1687tr (by decide +kernel) c1687tl_closed c1687tr_closed
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 718621257
noncomputable def c1688tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a80739d8016a39ce76005ace769c0016b69da702afa80039d82e6a000143005ada169c00000000060145380001802b12000060005a8e769c0
noncomputable def c1688tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4e76815000169da0540004ed028100010b420573550076815cd540000a040000003281016b69ce76005ac2d39d8016b3b4e7600005a10281
noncomputable def c1688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24375671256) c1688tll c1688tlr
noncomputable def c1688trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2c2d3b55000b3b4ed540028e73b55000b39ced54002da73b552e6a39da0f405cced0b550158000f494b9a8ed07a9000a01eb2c73578073b55
noncomputable def c1688trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x158000120c002ce76ac2000b69dab0805c8003aea000b3b42b0b3578076ac2aa8a0000e08002800060e000b0b42b080028e76ac2
noncomputable def c1688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 765552741) c1688trl c1688trr
noncomputable def c1688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2929838799645) c1688tl c1688tr
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x169da73b0e76b42c01da769c2d3b4e739cc73980739da10b400018000), (unpackWindows 8 3 5 0x1725cd735780accd5555140028000), c1688t⟩
theorem c1688tll_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tll.values = true := by
  decide +kernel
theorem c1688tlr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tlr.values = true := by
  decide +kernel
theorem c1688tl_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24375671256) c1688tll c1688tlr (by decide +kernel) c1688tll_closed c1688tlr_closed
theorem c1688trl_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688trl.values = true := by
  decide +kernel
theorem c1688trr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688trr.values = true := by
  decide +kernel
theorem c1688tr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 765552741) c1688trl c1688trr (by decide +kernel) c1688trl_closed c1688trr_closed
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2929838799645) c1688tl c1688tr (by decide +kernel) c1688tl_closed c1688tr_closed
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 718621277
noncomputable def c1689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfcf2303b03203370cd33c80f13cc7f310cc403030c3c0cccc70f1
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1689t⟩
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  decide +kernel
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 718621297
noncomputable def c1690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f3c8c0ec3370f10334cf2fcc73313cc7c0c00c0c300cc40f1
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1690t⟩
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  decide +kernel
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
